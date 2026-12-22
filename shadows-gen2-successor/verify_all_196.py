#!/usr/bin/env python3
"""Work Package 9.11: Cumulative global regression gate over all 196 locked artifacts.

Locks:
  - 188 prior files from GLOBAL-MANIFEST-188.json
  - 3 WP 9.10 runner files
  - 5 WP 6.11 artifacts (3 + 2 dtbr_cross_domain_v1 .lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-196.json"
WP611_RECEIPT = HERE / "dtbr_wp611_cross_domain_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 196 or data.get("count") != 196:
        return (False, f"expected 196 entries, found {len(entries)}")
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
    return (True, "196/196 SHA-256 verified")


def stage_prior_188() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_188.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_188.py rc={res.returncode}")


def stage_wp611_receipt() -> tuple[bool, str]:
    rec = json.loads(WP611_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.11"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("four_lane_sweep_count") == 12
    )
    return (ok, f"all_ok={rec.get('all_ok')}, sweep={rec.get('four_lane_sweep_count')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 188-file gate", *stage_prior_188()),
        ("WP 6.11 receipt check", *stage_wp611_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 196 Locked Artifacts (WP 9.11)")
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
