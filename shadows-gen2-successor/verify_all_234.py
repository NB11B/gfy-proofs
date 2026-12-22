#!/usr/bin/env python3
"""Work Package 9.15: Cumulative global regression gate over all 234 locked artifacts.

Locks:
  - 224 prior files from GLOBAL-MANIFEST-224.json
  - 3 WP 9.14 runner files
  - 5 WP 6.16 artifacts (3 + 2 dtbr_cross_domain_v4 .lean)
  - 2 WP 6.17 artifacts (receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-234.json"
WP616_RECEIPT = HERE / "dtbr_wp616_logs_transfer_receipts.json"
WP617_RECEIPT = HERE / "dtbr_wp617_zeta23_scan_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 234 or data.get("count") != 234:
        return (False, f"expected 234 entries, found {len(entries)}")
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
    return (True, "234/234 SHA-256 verified")


def stage_prior_224() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_224.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_224.py rc={res.returncode}")


def stage_wp616_receipt() -> tuple[bool, str]:
    rec = json.loads(WP616_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.16"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("exact_sweep_rows") == 81
        and rec.get("exact_sweep_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, sweep_rows={rec.get('exact_sweep_rows')}")


def stage_wp617_receipt() -> tuple[bool, str]:
    rec = json.loads(WP617_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.17"
        and rec.get("total_lean_files") == 326
        and rec.get("outcome") == "MATHLIB_DEPENDENT_ONLY_NO_STANDALONE_PROOF_TARGET"
    )
    return (ok, f"total_files={rec.get('total_lean_files')}, outcome={rec.get('outcome')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 224-file gate", *stage_prior_224()),
        ("WP 6.16 receipt check", *stage_wp616_receipt()),
        ("WP 6.17 receipt check", *stage_wp617_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 234 Locked Artifacts (WP 9.15)")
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
