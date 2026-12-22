#!/usr/bin/env python3
"""Work Package 9.35: Cumulative global regression gate over all 367 locked artifacts.

Locks:
  - 363 prior files from GLOBAL-MANIFEST-363.json
  - 3 WP 9.34 runner files
  - 1 WP 6.47 Lean module (dtbr_pell_abelian_group.lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-367.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 367 or data.get("count") != 367:
        return (False, f"expected 367 entries, found {len(entries)}")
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
    return (True, "367/367 SHA-256 verified")


def stage_prior_363() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_363.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_363.py rc={res.returncode}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 363-file gate", *stage_prior_363()),
    ]
    print("GLOBAL REGRESSION GATE — 367 Locked Artifacts (WP 9.35)")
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
