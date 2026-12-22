#!/usr/bin/env python3
"""Work Package 9.12: Cumulative global regression gate over all 204 locked artifacts.

Locks:
  - 196 prior files from GLOBAL-MANIFEST-196.json
  - 3 WP 9.11 runner files
  - 5 WP 6.12 artifacts (3 + 2 dtbr_cross_domain_v2 .lean)

Crosses the 200+ SHA-256-verified artifact milestone. Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-204.json"
WP612_RECEIPT = HERE / "dtbr_wp612_odometer_boundary_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 204 or data.get("count") != 204:
        return (False, f"expected 204 entries, found {len(entries)}")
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
    return (True, "204/204 SHA-256 verified")


def stage_prior_196() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_196.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_196.py rc={res.returncode}")


def stage_wp612_receipt() -> tuple[bool, str]:
    rec = json.loads(WP612_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.12"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("odometer_wrap_sweep_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, wrap_rows={rec.get('odometer_wrap_sweep_rows')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 196-file gate", *stage_prior_196()),
        ("WP 6.12 receipt check", *stage_wp612_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 204 Locked Artifacts (WP 9.12)")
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
