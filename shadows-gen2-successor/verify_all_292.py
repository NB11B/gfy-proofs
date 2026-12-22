#!/usr/bin/env python3
"""Work Package 9.23: Cumulative global regression gate over all 292 locked artifacts.

Locks:
  - 285 prior files from GLOBAL-MANIFEST-285.json
  - 3 WP 9.22 runner files
  - 4 WP 6.28/6.29 artifacts (triple_mid_omega_and_comm.lean + harness + receipt + spec)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-292.json"
WP629_RECEIPT = HERE / "dtbr_wp629_triple_mid_sweep_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 292 or data.get("count") != 292:
        return (False, f"expected 292 entries, found {len(entries)}")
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
    return (True, "292/292 SHA-256 verified")


def stage_prior_285() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_285.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_285.py rc={res.returncode}")


def stage_wp629_receipt() -> tuple[bool, str]:
    rec = json.loads(WP629_RECEIPT.read_text(encoding="utf-8"))
    lean_ok = rec.get("lean_verification", {}).get("all_ok") is True
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.29"
        and rec.get("all_ok") is True
        and rec.get("final_classes") == 6307
        and rec.get("global_max_base2_exp") == 3
        and rec.get("global_max_base3_exp") == 15
        and lean_ok
    )
    return (
        ok,
        f"all_ok={rec.get('all_ok')}, classes={rec.get('final_classes')}, "
        f"max_b2={rec.get('global_max_base2_exp')}, max_b3={rec.get('global_max_base3_exp')}, lean_ok={lean_ok}",
    )


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 285-file gate", *stage_prior_285()),
        ("WP 6.28/6.29 receipt check", *stage_wp629_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 292 Locked Artifacts (WP 9.23)")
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
