#!/usr/bin/env python3
"""Work Package 9.25b: Cumulative global regression gate over all 308 locked artifacts.

Locks:
  - 300 prior files from GLOBAL-MANIFEST-300.json
  - 3 WP 9.24 runner files
  - 3 WP 6.32 artifacts (triple_face_right_reset.lean + harness + receipt)
  - 2 WP 6.33 Rosetta Stone metadata artifacts (JSON + Markdown)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-308.json"
WP632_RECEIPT = HERE / "dtbr_wp632_right_reset_receipts.json"
WP633_ROSETTA = HERE / "dtbr_rosetta_stone_wp633.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 308 or data.get("count") != 308:
        return (False, f"expected 308 entries, found {len(entries)}")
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
    return (True, "308/308 SHA-256 verified")


def stage_prior_300() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_300.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_300.py rc={res.returncode}")


def stage_wp632_receipt() -> tuple[bool, str]:
    rec = json.loads(WP632_RECEIPT.read_text(encoding="utf-8"))
    lean_ok = rec.get("lean_verification", {}).get("all_ok") is True
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.32"
        and rec.get("all_ok") is True
        and rec.get("total_pre_pruned") == 13140
        and rec.get("total_raw") == 22641
        and rec.get("final_classes") == 7418
        and lean_ok
    )
    return (
        ok,
        f"all_ok={rec.get('all_ok')}, pre_pruned={rec.get('total_pre_pruned')}/{rec.get('total_raw')}, "
        f"classes={rec.get('final_classes')}, lean_ok={lean_ok}",
    )


def stage_wp633_rosetta() -> tuple[bool, str]:
    rec = json.loads(WP633_ROSETTA.read_text(encoding="utf-8"))
    n = len(rec.get("entries", []))
    ok = rec.get("ticket") == "SHADOWS-SPACE-001-WP6.33" and n == 7
    return (ok, f"entries={n}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 300-file gate", *stage_prior_300()),
        ("WP 6.32 receipt check", *stage_wp632_receipt()),
        ("WP 6.33 Rosetta Stone", *stage_wp633_rosetta()),
    ]
    print("GLOBAL REGRESSION GATE — 308 Locked Artifacts (WP 9.25b)")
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
