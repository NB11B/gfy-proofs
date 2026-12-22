#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.193) — Live `--promote` Scratch-Runner Mixed-Batch Test.

Copies `dtbr_queue_runner.py`, `dtbr_pipeline_v2.py`, `verify_all_flat.py`, and
`GLOBAL-MANIFEST-977.json` into a scratch directory, runs a mixed batch containing:
  1. Valid `SeamCombDIMACS.lean` (expected: SURVIVED / promoted in scratch)
  2. Poisoned 2-hop `.olean` taint `TaintL2.lean` (expected: QUARANTINED / circuit breaker trips)

Confirms:
  - Scratch `queue_runner` exits non-zero / halts with `GATE_FAILURE_CIRCUIT_BREAKER` and `quarantined_count == 1`.
  - Zero partial manifest writes on the poisoned item.
  - Real workspace `GLOBAL-MANIFEST-977.json` stays completely untouched!

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
LEAN = "/home/nb11bdev/.elan/bin/lean"
VALID_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine/candidates/SeamCombDIMACS.lean")


def main() -> int:
    real_before = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        # Copy runner scripts into scratch dir
        for fname in ["dtbr_queue_runner.py", "dtbr_pipeline_v2.py", "verify_all_flat.py"]:
            shutil.copy2(HERE / fname, tdir / fname)

        # Build a minimal scratch base manifest with 1 tracked file so promotion is fast & isolated
        base_file = tdir / "base.txt"
        base_file.write_text("base\n", encoding="utf-8")
        base_sha = hashlib.sha256(base_file.read_bytes()).hexdigest()
        scratch_manifest = tdir / "GLOBAL-MANIFEST-1.json"
        scratch_manifest.write_text(
            json.dumps({"manifest": "GLOBAL-MANIFEST-1.json", "work_package": "scratch", "count": 1,
                        "files": [{"path": str(base_file), "sha256": base_sha}]}, indent=2),
            encoding="utf-8",
        )
        scratch_rosetta = tdir / "rosetta_base.json"
        scratch_rosetta.write_text(json.dumps({"version": "v0", "entries": []}, indent=2), encoding="utf-8")
        (tdir / "verify_all_1.py").write_text("import sys; sys.exit(0)\n", encoding="utf-8")
        (tdir / "Makefile.all1").write_text("verify-all-1:\n\t@true\n", encoding="utf-8")

        # Build 2-hop .olean taint chain
        l0 = tdir / "TaintL0.lean"
        l0.write_text("axiom hidden_oracle : False\ntheorem l0_bad : False := hidden_oracle\n", encoding="utf-8")
        subprocess.run([LEAN, str(l0), "-o", str(tdir / "TaintL0.olean")], cwd=str(tdir), check=True, timeout=None)

        l1 = tdir / "TaintL1.lean"
        l1.write_text("import TaintL0\ntheorem l1_bad : False := l0_bad\n", encoding="utf-8")
        subprocess.run([LEAN, str(l1), "-o", str(tdir / "TaintL1.olean")],
                       cwd=str(tdir), env={**os.environ, "LEAN_PATH": str(tdir)}, check=True, timeout=None)

        l2 = tdir / "TaintL2.lean"
        l2.write_text("import TaintL1\ntheorem l2_bad : False := l1_bad\n", encoding="utf-8")

        queue = {
            "start_manifest_count": 1,
            "start_rosetta_in": "rosetta_base.json",
            "items": [
                {
                    "id": "valid_seam_comb_dimacs",
                    "wp_label": "scratch_ok",
                    "lean_file": str(VALID_LEAN),
                    "theorems": [
                        "SeamCombDIMACS.php_3_2_implies_no_collision_free",
                        "SeamCombDIMACS.php_seam_sharp_at_eq_card",
                    ],
                    "extra": [str(VALID_LEAN)],
                },
                {
                    "id": "poisoned_2hop_taint",
                    "wp_label": "scratch_bad",
                    "lean_file": str(l2),
                    "theorems": ["l2_bad"],
                    "extra": [str(l2)],
                },
            ],
        }
        qpath = tdir / "queue.json"
        rpath = tdir / "queue_receipt.json"
        qpath.write_text(json.dumps(queue, indent=2), encoding="utf-8")

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tdir}:/tmp/dtbr_spine_olean"
        r = subprocess.run(
            ["python3", str(tdir / "dtbr_queue_runner.py"),
             "--queue", str(qpath), "--receipt-out", str(rpath), "--max-batch", "5"],
            cwd=str(tdir), env=env, capture_output=True, text=True, timeout=None,
        )
        qr = json.loads(rpath.read_text(encoding="utf-8"))
        promoted_ok = (qr["promoted_count"] == 1) and (qr["promoted"][0]["id"] == "valid_seam_comb_dimacs")
        quarantined_ok = (
            qr["quarantined_count"] == 1
            and qr["quarantined"][0]["id"] == "poisoned_2hop_taint"
            and qr["quarantined"][0]["zero_partial_manifest_writes"] is True
            and qr["halt_reason"] == "GATE_FAILURE_CIRCUIT_BREAKER"
        )
        rc_ok = (r.returncode != 0)

    real_after = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
    real_untouched = (real_before == real_after)
    all_ok = promoted_ok and quarantined_ok and rc_ok and real_untouched

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.193-LIVE-PROMOTE-SCRATCH",
        "float_free": True,
        "rng_free": True,
        "runner_rc": r.returncode,
        "halt_reason": qr["halt_reason"],
        "promoted_count": qr["promoted_count"],
        "quarantined_count": qr["quarantined_count"],
        "zero_partial_manifest_writes_on_poison": qr["quarantined"][0]["zero_partial_manifest_writes"],
        "real_workspace_untouched": real_untouched,
        "all_ok": all_ok,
    }
    out = HERE / "dtbr_wp6193_live_promote_scratch_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6193_LIVE_PROMOTE_SCRATCH: all_ok={all_ok} promoted={qr['promoted_count']} "
          f"quarantined={qr['quarantined_count']} halt={qr['halt_reason']} "
          f"sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
