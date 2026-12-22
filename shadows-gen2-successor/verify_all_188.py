#!/usr/bin/env python3
"""Work Package 9.10: Cumulative global regression gate over all 188 locked artifacts.

Locks:
  - 181 prior files from GLOBAL-MANIFEST-181.json
  - 3 WP 9.9 runner files
  - 4 WP 6.10 artifacts (3 + ShadowsSpace001Unified.lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-188.json"
WP610_RECEIPT = HERE / "dtbr_wp610_unified_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 188 or data.get("count") != 188:
        return (False, f"expected 188 entries, found {len(entries)}")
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
    return (True, "188/188 SHA-256 verified")


def stage_prior_181() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_181.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_181.py rc={res.returncode}")


def stage_wp610_receipt() -> tuple[bool, str]:
    rec = json.loads(WP610_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.10"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("theorems", {})) == 8
    )
    return (ok, f"all_ok={rec.get('all_ok')}, theorems={len(rec.get('theorems', {}))}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 181-file gate", *stage_prior_181()),
        ("WP 6.10 receipt check", *stage_wp610_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 188 Locked Artifacts (WP 9.10)")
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
