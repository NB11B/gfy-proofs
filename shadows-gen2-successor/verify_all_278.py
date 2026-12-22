#!/usr/bin/env python3
"""Work Package 9.21: Cumulative global regression gate over all 278 locked artifacts.

Locks:
  - 270 prior files from GLOBAL-MANIFEST-270.json
  - 3 WP 9.20 runner files
  - 4 WP 6.25 artifacts (order5_rewrite_laws.lean + harness + receipt + spec)
  - 1 WP 6.26 growth-law diagnostic receipt

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-278.json"
WP625_RECEIPT = HERE / "dtbr_wp625_order5_rules_receipts.json"
WP626_RECEIPT = HERE / "dtbr_wp626_growth_law_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 278 or data.get("count") != 278:
        return (False, f"expected 278 entries, found {len(entries)}")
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
    return (True, "278/278 SHA-256 verified")


def stage_prior_270() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_270.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_270.py rc={res.returncode}")


def stage_wp625_receipt() -> tuple[bool, str]:
    rec = json.loads(WP625_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.25"
        and rec.get("all_ok") is True
        and rec.get("total_pre_pruned") == 2115
        and rec.get("final_classes") == 1904
    )
    return (ok, f"all_ok={rec.get('all_ok')}, pre_pruned={rec.get('total_pre_pruned')}, classes={rec.get('final_classes')}")


def stage_wp626_receipt() -> tuple[bool, str]:
    rec = json.loads(WP626_RECEIPT.read_text(encoding="utf-8"))
    po = rec.get("per_order", [])
    max_b2s = [r["max_base2_exp"] for r in po]
    max_b3s = [r["max_base3_exp"] for r in po]
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.26"
        and max_b2s == [2, 3, 9, 12, 15]
        and max_b3s == [1, 1, 1, 1, 1]
    )
    return (ok, f"max_b2={max_b2s}, max_b3={max_b3s}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 270-file gate", *stage_prior_270()),
        ("WP 6.25 receipt check", *stage_wp625_receipt()),
        ("WP 6.26 receipt check", *stage_wp626_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 278 Locked Artifacts (WP 9.21)")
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
