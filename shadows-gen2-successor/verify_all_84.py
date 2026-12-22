#!/usr/bin/env python3
"""Work Package 9.4: Global regression gate over all 84 locked artifacts.

Stages (zero-mutation on locked files):
  1. Global SHA-256 Lock Check (84/84 files in GLOBAL-MANIFEST-84.json).
  2. Prior 66-file Gate (python3 verify_all_66.py).
  3. WP 7.7 Live Replay (proofevolve_corpus_scale_harness.py, 24 theorems).
  4. WP 8.6 Receipt Check (intrinsic_splice_native_receipts.json).
  5. WP 8.7 Receipt Check (intrinsic_splice_native_margin_receipts.json).
  6. WP 8.8 Receipt Check (intrinsic_splice_native_det_receipts.json).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-84.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 84 or data.get("count") != 84:
        return (False, f"expected 84 entries, found {len(entries)}")
    bad = []
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
        elif sha256_file(p) != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad))
    return (True, "84/84 SHA-256 verified")


def stage_prior_66() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_66.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_66.py rc={res.returncode} (66/66 + 54-file + WP 7.4-7.6)")


def stage_wp77_live() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "proofevolve_corpus_scale_harness.py")], capture_output=True, text=True)
    rec = json.loads((HERE / "proofevolve_corpus_scale_receipts.json").read_text(encoding="utf-8"))
    ok = (
        res.returncode == 0
        and rec.get("all_ok") is True
        and rec.get("arm_a_admitted") == 14
        and rec.get("arm_b_admitted") == 20
        and rec["diamond_valid"]["closed"] is True
        and rec["diamond_valid"]["closed_nodes"] == 4
        and rec["distractors"]["dist_l_closed"] is False
        and rec["distractors"]["dist_r_closed"] is False
    )
    return (ok, f"rc={res.returncode}; Arm A 14/10 split, Arm B 20/24, V_diam_j=4/4, dist=0 false")


def stage_wp86_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_receipts.json").read_text(encoding="utf-8"))
    rows = d.get("rows", [])
    rep = next((r for r in rows if r["arm"] == "repeat_pattern"), None)
    fails = sum(1 for r in rows if not r["parity"])
    ok = (
        len(rows) == 7
        and all(r["kv_trim_ok"] and r["omega_ok"] for r in rows)
        and rep is not None
        and rep["parity"] is True
        and fails == 6
    )
    return (ok, f"7/7 kv_trim_ok & omega_ok; repeat_pattern={rep['dtbr_tps'] if rep else 'n/a'} t/s PASS; {fails}/7 ungated catch")


def stage_wp87_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_margin_receipts.json").read_text(encoding="utf-8"))
    diags = d.get("diagnostics", [])
    rows = d.get("gated_rows", [])
    f1 = next((r for r in rows if r["arm"] == "forced_mismatch_len1"), None)
    f8 = next((r for r in rows if r["arm"] == "forced_mismatch_len8"), None)
    ok = (
        d.get("all_ok") is True
        and len(rows) == 7
        and all(r["parity"] and r["kv_trim_ok"] and r["omega_ok"] for r in rows)
        and all(x["fa_off_fixed"] is False for x in diags)
        and f1 is not None and f1["accepted_draft"] == 0
        and f8 is not None and f8["accepted_draft"] == 0
    )
    return (ok, f"7/7 parity/kv/omega PASS; forced 0-accept clean; fa_off_fixed=False (7/7)")


def stage_wp88_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_det_receipts.json").read_text(encoding="utf-8"))
    modes = {m["mode"]: m for m in d.get("modes", [])}
    cuda_modes = [modes["cuda_default"], modes["force_mmq"], modes["force_cublas"]]
    divs_ref = [r["first_div_step"] for r in cuda_modes[0]["rows"]]
    ok = (
        len(modes) == 4
        and all(r["width1_fallbacks"] == 0 for m in modes.values() for r in m["rows"])
        and all(m["parity_pass_count"] == 0 for m in cuda_modes)
        and all([r["first_div_step"] for r in m["rows"]] == divs_ref for m in cuda_modes)
        and modes["cpu_ref_64"]["parity_pass_count"] == 5
    )
    return (ok, f"4 modes; width1_fallbacks=0; CUDA 0/7 identical divs {divs_ref}; CPU 5/7")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", stage_global_sha()),
        ("Prior 66-file gate", stage_prior_66()),
        ("WP 7.7 live replay", stage_wp77_live()),
        ("WP 8.6 receipt check", stage_wp86_receipt()),
        ("WP 8.7 receipt check", stage_wp87_receipt()),
        ("WP 8.8 receipt check", stage_wp88_receipt()),
    ]
    all_ok = all(ok for _, (ok, _) in stages)
    print("GLOBAL REGRESSION GATE — 84 Locked Artifacts (WP 9.4)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    for name, (ok, detail) in stages:
        print(f"| {name} | {'PASS' if ok else 'FAIL'} | {detail} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
