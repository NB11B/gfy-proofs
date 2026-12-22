#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.192) — Mixed-Batch 2-Hop `.olean` Taint Circuit-Breaker Test.

Builds a real 2-hop `.olean` taint chain (`TaintL0 -> TaintL1 -> TaintL2`) in a scratch dir,
pairs it with valid `SeamCombDIMACS.lean` through `dtbr_cprime_autopilot.check_axioms`, and
confirms:
  1. Valid candidate survives (`axioms_ok=True`).
  2. 2-hop tainted candidate is quarantined (`axioms_ok=False`, caught by `#print axioms`).
  3. Zero partial manifest writes occur.

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import dtbr_cprime_autopilot as ap  # noqa: E402

LEAN = "/home/nb11bdev/.elan/bin/lean"
VALID_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine/candidates/SeamCombDIMACS.lean")


def main() -> int:
    manifests_before = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        # Hop 0: hidden custom axiom
        l0 = tdir / "TaintL0.lean"
        l0.write_text("axiom hidden_oracle : False\ntheorem l0_bad : False := hidden_oracle\n", encoding="utf-8")
        r0 = subprocess.run([LEAN, str(l0), "-o", str(tdir / "TaintL0.olean")],
                            cwd=str(tdir), capture_output=True, text=True, timeout=None)
        assert r0.returncode == 0, f"TaintL0 failed:\n{r0.stderr}"

        # Hop 1: clean-looking re-export
        l1 = tdir / "TaintL1.lean"
        l1.write_text("import TaintL0\ntheorem l1_bad : False := l0_bad\n", encoding="utf-8")
        r1 = subprocess.run([LEAN, str(l1), "-o", str(tdir / "TaintL1.olean")],
                            cwd=str(tdir), env={**os.environ, "LEAN_PATH": str(tdir)},
                            capture_output=True, text=True, timeout=None)
        assert r1.returncode == 0, f"TaintL1 failed:\n{r1.stderr}"

        # Hop 2: consumer
        l2 = tdir / "TaintL2.lean"
        l2.write_text("import TaintL1\ntheorem l2_bad : False := l1_bad\n", encoding="utf-8")

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tdir}:/tmp/dtbr_spine_olean"

        valid_res = ap.check_axioms(
            VALID_LEAN,
            ["SeamCombDIMACS.php_3_2_implies_no_collision_free", "SeamCombDIMACS.php_seam_sharp_at_eq_card"],
            env,
        )
        taint_res = ap.check_axioms(l2, ["l2_bad"], env)

    manifests_after = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
    zero_partial = (manifests_before == manifests_after)
    valid_ok = valid_res["ok"]
    taint_rej = not taint_res["ok"]
    all_ok = valid_ok and taint_rej and zero_partial

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.192-MIXED-2HOP-TAINT",
        "float_free": True,
        "rng_free": True,
        "valid_survived": valid_ok,
        "taint_2hop_quarantined": taint_rej,
        "zero_partial_manifest_writes": zero_partial,
        "all_ok": all_ok,
        "results": [
            {"id": "SeamCombDIMACS", "axioms_ok": valid_res["ok"], "lean_rc": valid_res["rc"]},
            {"id": "TaintL2_2hop", "axioms_ok": taint_res["ok"], "lean_rc": taint_res["rc"]},
        ],
    }
    out = HERE / "dtbr_wp6192_mixed_2hop_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"  SeamCombDIMACS : ok={valid_ok} rc={valid_res['rc']}")
    print(f"  TaintL2_2hop   : ok={taint_res['ok']} rc={taint_res['rc']} quarantined={taint_rej}")
    print(f"WP6192_MIXED_2HOP: all_ok={all_ok} zero_partial={zero_partial} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
