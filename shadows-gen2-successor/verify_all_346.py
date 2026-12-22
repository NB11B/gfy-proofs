#!/usr/bin/env python3
"""Work Package 9.30: Cumulative global regression gate over all 346 locked artifacts.

Locks:
  - 337 prior files from GLOBAL-MANIFEST-337.json
  - 3 WP 9.29 runner files
  - 1 WP 6.41 Lean module (overlapping_edge_noncomm.lean)
  - 1 Rosetta Stone v5 JSON
  - 3 WP 6.42 artifacts (dtbr_euclid_and_sqrt2.lean + harness + receipt)
  - 1 Rosetta Stone v6 JSON

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-346.json"
WP642_RECEIPT = HERE / "dtbr_wp642_dtbr_native_receipts.json"
WP642_ROSETTA = HERE / "dtbr_rosetta_stone_v6_wp642.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 346 or data.get("count") != 346:
        return (False, f"expected 346 entries, found {len(entries)}")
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
    return (True, "346/346 SHA-256 verified")


def stage_prior_337() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_337.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_337.py rc={res.returncode}")


def stage_wp642_receipt() -> tuple[bool, str]:
    rec = json.loads(WP642_RECEIPT.read_text(encoding="utf-8"))
    e = rec.get("euclid_native_dtbr", {})
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.42"
        and rec.get("all_ok") is True
        and e.get("pairs_passed") == 275
        and rec.get("lean_verification", {}).get("all_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, euclid={e.get('pairs_passed')}/{e.get('pairs_tested')}, pell_steps={len(rec.get('pell_sqrt2_convergents', []))}")


def stage_wp642_rosetta_v6() -> tuple[bool, str]:
    rec = json.loads(WP642_ROSETTA.read_text(encoding="utf-8"))
    n = len(rec.get("entries", []))
    ok = rec.get("ticket") == "SHADOWS-SPACE-001-WP6.42" and n == 16
    return (ok, f"version={rec.get('version')}, entries={n}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 337-file gate", *stage_prior_337()),
        ("WP 6.42 native DTBR", *stage_wp642_receipt()),
        ("Rosetta Stone v6", *stage_wp642_rosetta_v6()),
    ]
    print("GLOBAL REGRESSION GATE — 346 Locked Artifacts (WP 9.30)")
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
