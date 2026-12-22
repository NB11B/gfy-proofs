#!/usr/bin/env python3
"""Work Package 9.24: Cumulative global regression gate over all 300 locked artifacts.

Crosses the 300-file SHA-256-verified milestone!
Locks:
  - 292 prior files from GLOBAL-MANIFEST-292.json
  - 3 WP 9.23 runner files
  - 3 WP 6.30 artifacts (ternary_iter_bound.lean + harness + receipt)
  - 2 WP 6.31 artifacts (Order-7 stratified ladder harness + receipt)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-300.json"
WP630_RECEIPT = HERE / "dtbr_wp630_target_ablation_receipts.json"
WP631_RECEIPT = HERE / "dtbr_wp631_order7_stratified_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 300 or data.get("count") != 300:
        return (False, f"expected 300 entries, found {len(entries)}")
    bad = []
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
            continue
        if sha256_file(p) != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad))
    return (True, "300/300 SHA-256 verified")


def stage_prior_292() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_292.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_292.py rc={res.returncode}")


def stage_wp630_receipt() -> tuple[bool, str]:
    rec = json.loads(WP630_RECEIPT.read_text(encoding="utf-8"))
    lean_ok = rec.get("lean_verification", {}).get("all_ok") is True
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.30"
        and rec.get("all_ok") is True
        and rec.get("reproduces_wp629_arm_thirds") is True
        and rec.get("max_b2_was_budget_artifact") is True
        and lean_ok
    )
    return (ok, f"all_ok={rec.get('all_ok')}, budget_artifact={rec.get('max_b2_was_budget_artifact')}, lean_ok={lean_ok}")


def stage_wp631_receipt() -> tuple[bool, str]:
    rec = json.loads(WP631_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.31"
        and rec.get("all_ok") is True
        and rec.get("final_classes") == 7418
        and rec.get("global_max_base2_exp") == 729
        and rec.get("global_max_base3_exp") == 2187
    )
    return (
        ok,
        f"all_ok={rec.get('all_ok')}, classes={rec.get('final_classes')}, "
        f"pre_pruned={rec.get('total_pre_pruned')}/{rec.get('total_raw')}, "
        f"max_b2={rec.get('global_max_base2_exp')}, max_b3={rec.get('global_max_base3_exp')}",
    )


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 292-file gate", *stage_prior_292()),
        ("WP 6.30 receipt check", *stage_wp630_receipt()),
        ("WP 6.31 receipt check", *stage_wp631_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 300 Locked Artifacts (WP 9.24)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    all_ok = True
    for name, ok, detail in stages:
        if not ok:
            all_ok = False
        print(f"| {name} | {'PASS' if ok else 'FAIL'} | {detail} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
