#!/usr/bin/env python3
"""Work Package 9.41: Cumulative global regression gate over all 392 locked artifacts.

Locks:
  - 387 prior files from GLOBAL-MANIFEST-387.json
  - 3 WP 9.40 runner files
  - 1 WP 6.53 Lean module (dtbr_cubic_nonunit_and_finite_diag.lean)
  - 1 Rosetta Stone v8 JSON (21 entries)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-392.json"
ROSETTA_V8 = HERE / "dtbr_rosetta_stone_v8_wp653.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 392 or data.get("count") != 392:
        return (False, f"expected 392 entries, found {len(entries)}")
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
    return (True, "392/392 SHA-256 verified")


def stage_prior_387() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_387.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_387.py rc={res.returncode}")


def stage_rosetta_v8() -> tuple[bool, str]:
    rec = json.loads(ROSETTA_V8.read_text(encoding="utf-8"))
    n = len(rec.get("entries", []))
    ok = rec.get("ticket") == "SHADOWS-SPACE-001-WP6.53" and n == 21
    return (ok, f"version={rec.get('version')}, entries={n}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 387-file gate", *stage_prior_387()),
        ("Rosetta Stone v8", *stage_rosetta_v8()),
    ]
    print("GLOBAL REGRESSION GATE — 392 Locked Artifacts (WP 9.41)")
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
