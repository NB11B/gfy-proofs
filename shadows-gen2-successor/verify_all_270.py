#!/usr/bin/env python3
"""Work Package 9.20: Cumulative global regression gate over all 270 locked artifacts.

Locks:
  - 264 prior files from GLOBAL-MANIFEST-264.json
  - 3 WP 9.19 runner files
  - 3 WP 6.24 artifacts (harness + receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-270.json"
WP624_RECEIPT = HERE / "dtbr_wp624_recursive_rewriter_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 270 or data.get("count") != 270:
        return (False, f"expected 270 entries, found {len(entries)}")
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
    return (True, "270/270 SHA-256 verified")


def stage_prior_264() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_264.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_264.py rc={res.returncode}")


def stage_wp624_receipt() -> tuple[bool, str]:
    rec = json.loads(WP624_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.24"
        and rec.get("all_ok") is True
        and rec.get("total_pre_pruned") == 1393
        and rec.get("final_classes") == 1888
    )
    return (ok, f"all_ok={rec.get('all_ok')}, pre_pruned={rec.get('total_pre_pruned')}, classes={rec.get('final_classes')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 264-file gate", *stage_prior_264()),
        ("WP 6.24 receipt check", *stage_wp624_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 270 Locked Artifacts (WP 9.20)")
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
