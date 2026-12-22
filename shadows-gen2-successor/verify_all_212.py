#!/usr/bin/env python3
"""Work Package 9.13: Cumulative global regression gate over all 212 locked artifacts.

Locks:
  - 204 prior files from GLOBAL-MANIFEST-204.json
  - 3 WP 9.12 runner files
  - 5 WP 6.13 artifacts (3 + 2 dtbr_cross_domain_v3 .lean)

Closes out the SHADOWS-SPACE-001 DTBR discovery + cross-domain transfer phase.
Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-212.json"
WP613_RECEIPT = HERE / "dtbr_wp613_odometer_mod_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 212 or data.get("count") != 212:
        return (False, f"expected 212 entries, found {len(entries)}")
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
    return (True, "212/212 SHA-256 verified")


def stage_prior_204() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_204.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_204.py rc={res.returncode}")


def stage_wp613_receipt() -> tuple[bool, str]:
    rec = json.loads(WP613_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.13"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("exhaustive_sweep_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, sweep_rows={rec.get('exhaustive_sweep_rows')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 204-file gate", *stage_prior_204()),
        ("WP 6.13 receipt check", *stage_wp613_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 212 Locked Artifacts (WP 9.13)")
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
