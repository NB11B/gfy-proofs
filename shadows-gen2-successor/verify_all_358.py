#!/usr/bin/env python3
"""Work Package 9.33: Cumulative global regression gate over all 358 locked artifacts.

Locks:
  - 354 prior files from GLOBAL-MANIFEST-354.json
  - 3 WP 9.32 runner files
  - 1 WP 6.45 Lean module (dtbr_brahmagupta_pell_universal.lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-358.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 358 or data.get("count") != 358:
        return (False, f"expected 358 entries, found {len(entries)}")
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
    return (True, "358/358 SHA-256 verified")


def stage_prior_354() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_354.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_354.py rc={res.returncode}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 354-file gate", *stage_prior_354()),
    ]
    print("GLOBAL REGRESSION GATE — 358 Locked Artifacts (WP 9.33)")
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
