#!/usr/bin/env python3
"""Work Package 9.22: Cumulative global regression gate over all 285 locked artifacts.

Locks:
  - 278 prior files from GLOBAL-MANIFEST-278.json
  - 3 WP 9.21 runner files
  - 4 WP 6.27 artifacts (dyadic_bound_and_ternary_break.lean + harness + receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-285.json"
WP627_RECEIPT = HERE / "dtbr_wp627_break_3ceiling_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 285 or data.get("count") != 285:
        return (False, f"expected 285 entries, found {len(entries)}")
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
    return (True, "285/285 SHA-256 verified")


def stage_prior_278() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_278.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_278.py rc={res.returncode}")


def stage_wp627_receipt() -> tuple[bool, str]:
    rec = json.loads(WP627_RECEIPT.read_text(encoding="utf-8"))
    lean_ok = rec.get("lean_verification", {}).get("all_ok") is True
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.27"
        and rec.get("all_ok") is True
        and rec.get("max_base3_exp_reached") == 5
        and rec.get("broke_3_power_1_ceiling") is True
        and lean_ok
    )
    return (ok, f"all_ok={rec.get('all_ok')}, max_b3={rec.get('max_base3_exp_reached')}, lean_ok={lean_ok}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 278-file gate", *stage_prior_278()),
        ("WP 6.27 receipt check", *stage_wp627_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 285 Locked Artifacts (WP 9.22)")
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
