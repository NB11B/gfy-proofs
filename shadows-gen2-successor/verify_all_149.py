#!/usr/bin/env python3
"""Work Package 9.7: Cumulative global regression gate over all 149 locked artifacts.

Locks:
  - 128 prior files from GLOBAL-MANIFEST-128.json
  - 3 WP 9.6 runner files
  - 9 WP 6.5 artifacts (3 + 6 corpus_v3 .lean)
  - 9 WP 6.6 artifacts (3 + 6 corpus_v4 .lean)

WP 8.11 remains paused and outside this lock. Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-149.json"
WP65_RECEIPT = HERE / "dtbr_wp65_ladder_taint_receipts.json"
WP66_RECEIPT = HERE / "dtbr_wp66_crossmod_diamond_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 149 or data.get("count") != 149:
        return (False, f"expected 149 entries, found {len(entries)}")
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
    return (True, "149/149 SHA-256 verified")


def stage_prior_128() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_128.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_128.py rc={res.returncode}")


def stage_wp65_receipt() -> tuple[bool, str]:
    rec = json.loads(WP65_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.5"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("ladders", [])) == 3
    )
    return (ok, f"all_ok={rec.get('all_ok')}, ladders={len(rec.get('ladders', []))}")


def stage_wp66_receipt() -> tuple[bool, str]:
    rec = json.loads(WP66_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.6"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("diamonds", [])) == 2
    )
    return (ok, f"all_ok={rec.get('all_ok')}, diamonds={len(rec.get('diamonds', []))}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 128-file gate", *stage_prior_128()),
        ("WP 6.5 receipt check", *stage_wp65_receipt()),
        ("WP 6.6 receipt check", *stage_wp66_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 149 Locked Artifacts (WP 9.7)")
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
