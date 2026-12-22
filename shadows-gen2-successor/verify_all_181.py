#!/usr/bin/env python3
"""Work Package 9.9: Cumulative global regression gate over all 181 locked artifacts.

Locks:
  - 171 prior files from GLOBAL-MANIFEST-171.json
  - 3 WP 9.8 runner files
  - 7 WP 6.9 artifacts (3 + 4 real_gap_v2 .lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-181.json"
WP69_RECEIPT = HERE / "dtbr_wp69_coupling_bridge_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 181 or data.get("count") != 181:
        return (False, f"expected 181 entries, found {len(entries)}")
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
    return (True, "181/181 SHA-256 verified")


def stage_prior_171() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_171.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_171.py rc={res.returncode}")


def stage_wp69_receipt() -> tuple[bool, str]:
    rec = json.loads(WP69_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.9"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("coupling_bridge", {}).get("all_ok") is True
        and rec.get("order2_falsifications", {}).get("all_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, coupling={rec.get('coupling_bridge', {}).get('all_ok')}, falsify={rec.get('order2_falsifications', {}).get('all_ok')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 171-file gate", *stage_prior_171()),
        ("WP 6.9 receipt check", *stage_wp69_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 181 Locked Artifacts (WP 9.9)")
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
