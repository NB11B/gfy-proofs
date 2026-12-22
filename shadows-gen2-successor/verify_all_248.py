#!/usr/bin/env python3
"""Work Package 9.17: Cumulative global regression gate over all 248 locked artifacts.

Locks:
  - 242 prior files from GLOBAL-MANIFEST-242.json
  - 3 WP 9.16 runner files
  - 3 WP 6.19 artifacts (harness + receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-248.json"
WP619_RECEIPT = HERE / "dtbr_wp619_order4_sweep_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 248 or data.get("count") != 248:
        return (False, f"expected 248 entries, found {len(entries)}")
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
    return (True, "248/248 SHA-256 verified")


def stage_prior_242() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_242.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_242.py rc={res.returncode}")


def stage_wp619_receipt() -> tuple[bool, str]:
    rec = json.loads(WP619_RECEIPT.read_text(encoding="utf-8"))
    levels = rec.get("levels", [])
    lv4 = levels[3] if len(levels) >= 4 else {}
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.19"
        and rec.get("all_ok") is True
        and rec.get("order_monotonic") is True
        and rec.get("matches_wp618_prefix") is True
        and lv4.get("cumulative_distinct_classes") == 722
        and lv4.get("rewrite_compression_ratio") == "2309/2760"
    )
    return (ok, f"all_ok={rec.get('all_ok')}, cum4={lv4.get('cumulative_distinct_classes')}, ratio={lv4.get('rewrite_compression_ratio')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 242-file gate", *stage_prior_242()),
        ("WP 6.19 receipt check", *stage_wp619_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 248 Locked Artifacts (WP 9.17)")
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
