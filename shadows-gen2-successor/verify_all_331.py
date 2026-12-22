#!/usr/bin/env python3
"""Work Package 9.28: Cumulative global regression gate over all 331 locked artifacts.

Locks:
  - 320 prior files from GLOBAL-MANIFEST-320.json
  - 3 WP 9.27 runner files
  - 1 WP 6.37 Lean module (mix_mid_commute_and_boundary.lean)
  - 1 Rosetta Stone v3 JSON
  - 6 WP 6.38/6.39/v4 artifacts (2 Lean + taxonomy + harness + receipt + Rosetta v4)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-331.json"
WP639_RECEIPT = HERE / "dtbr_wp639_constraints_abc_receipts.json"
WP639_ROSETTA = HERE / "dtbr_rosetta_stone_v4_wp639.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 331 or data.get("count") != 331:
        return (False, f"expected 331 entries, found {len(entries)}")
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
    return (True, "331/331 SHA-256 verified")


def stage_prior_320() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_320.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_320.py rc={res.returncode}")


def stage_wp639_receipt() -> tuple[bool, str]:
    rec = json.loads(WP639_RECEIPT.read_text(encoding="utf-8"))
    d4 = rec.get("constraint_c_d4_blind_discovery", {})
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.39"
        and rec.get("all_ok") is True
        and rec.get("constraint_a_cauchy_lean", {}).get("all_ok") is True
        and rec.get("constraint_a_negative_control", {}).get("rejected_as_expected") is True
        and rec.get("constraint_b_taxonomy_ok") is True
        and d4.get("order_discovered") == 8
        and rec.get("constraint_c_d4_lean", {}).get("all_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, d4_order={d4.get('order_discovered')}, neg_ctrl=True")


def stage_wp639_rosetta_v4() -> tuple[bool, str]:
    rec = json.loads(WP639_ROSETTA.read_text(encoding="utf-8"))
    n = len(rec.get("entries", []))
    ok = rec.get("ticket") == "SHADOWS-SPACE-001-WP6.39" and n == 14
    return (ok, f"version={rec.get('version')}, entries={n}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 320-file gate", *stage_prior_320()),
        ("WP 6.38/6.39 receipt", *stage_wp639_receipt()),
        ("Rosetta Stone v4", *stage_wp639_rosetta_v4()),
    ]
    print("GLOBAL REGRESSION GATE — 331 Locked Artifacts (WP 9.28)")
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
