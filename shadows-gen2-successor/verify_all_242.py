#!/usr/bin/env python3
"""Work Package 9.16: Cumulative global regression gate over all 242 locked artifacts.

Locks:
  - 234 prior files from GLOBAL-MANIFEST-234.json
  - 3 WP 9.15 runner files
  - 5 WP 6.18 artifacts (3 + 2 dtbr_order_n_v1 .lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-242.json"
WP618_RECEIPT = HERE / "dtbr_wp618_order_n_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 242 or data.get("count") != 242:
        return (False, f"expected 242 entries, found {len(entries)}")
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
    return (True, "242/242 SHA-256 verified")


def stage_prior_234() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_234.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_234.py rc={res.returncode}")


def stage_wp618_receipt() -> tuple[bool, str]:
    rec = json.loads(WP618_RECEIPT.read_text(encoding="utf-8"))
    levels = rec.get("order_n_ladder", {}).get("levels", [])
    cum3 = levels[-1]["cumulative_distinct_classes"] if levels else -1
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.18"
        and rec.get("all_ok") is True
        and rec.get("order_n_ladder", {}).get("order_monotonic") is True
        and cum3 == 271
    )
    return (ok, f"all_ok={rec.get('all_ok')}, order_monotonic={rec.get('order_n_ladder', {}).get('order_monotonic')}, cumulative_classes={cum3}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 234-file gate", *stage_prior_234()),
        ("WP 6.18 receipt check", *stage_wp618_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 242 Locked Artifacts (WP 9.16)")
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
