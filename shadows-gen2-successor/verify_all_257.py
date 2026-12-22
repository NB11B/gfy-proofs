#!/usr/bin/env python3
"""Work Package 9.18: Cumulative global regression gate over all 257 locked artifacts.

Locks:
  - 248 prior files from GLOBAL-MANIFEST-248.json
  - 3 WP 9.17 runner files
  - 3 WP 6.20 artifacts (order4_identities.lean + receipt + spec)
  - 3 WP 6.21 artifacts (harness + receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-257.json"
WP620_RECEIPT = HERE / "dtbr_wp620_order4_lean_receipts.json"
WP621_RECEIPT = HERE / "dtbr_wp621_order5_sweep_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 257 or data.get("count") != 257:
        return (False, f"expected 257 entries, found {len(entries)}")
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
    return (True, "257/257 SHA-256 verified")


def stage_prior_248() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_248.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_248.py rc={res.returncode}")


def stage_wp620_receipt() -> tuple[bool, str]:
    rec = json.loads(WP620_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.20"
        and rec.get("all_ok") is True
        and len(rec.get("theorems", {})) == 4
    )
    return (ok, f"all_ok={rec.get('all_ok')}, theorems={len(rec.get('theorems', {}))}")


def stage_wp621_receipt() -> tuple[bool, str]:
    rec = json.loads(WP621_RECEIPT.read_text(encoding="utf-8"))
    levels = rec.get("levels", [])
    lv5 = levels[4] if len(levels) >= 5 else {}
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.21"
        and rec.get("all_ok") is True
        and rec.get("order_monotonic") is True
        and lv5.get("cumulative_distinct_classes") == 1769
        and lv5.get("rewrite_compression_ratio") == "955/1304"
        and rec.get("ratio_trend_4_to_5") == "CONTINUED_EXPANSION"
    )
    return (ok, f"all_ok={rec.get('all_ok')}, cum5={lv5.get('cumulative_distinct_classes')}, ratio={lv5.get('rewrite_compression_ratio')}, trend={rec.get('ratio_trend_4_to_5')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 248-file gate", *stage_prior_248()),
        ("WP 6.20 receipt check", *stage_wp620_receipt()),
        ("WP 6.21 receipt check", *stage_wp621_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 257 Locked Artifacts (WP 9.18)")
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
