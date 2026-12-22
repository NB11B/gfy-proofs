#!/usr/bin/env python3
"""Work Package 9.8: Cumulative global regression gate over all 171 locked artifacts.

Locks:
  - 149 prior files from GLOBAL-MANIFEST-149.json
  - 3 WP 9.7 runner files
  - 12 WP 6.7 artifacts (3 + 9 corpus_v5 .lean)
  - 7 WP 6.8 artifacts (3 + 4 real_gap_v1 .lean)

WP 8.11 remains paused and outside this lock. Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-171.json"
WP67_RECEIPT = HERE / "dtbr_wp67_two_mod_chain_receipts.json"
WP68_RECEIPT = HERE / "dtbr_wp68_real_gap_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 171 or data.get("count") != 171:
        return (False, f"expected 171 entries, found {len(entries)}")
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
    return (True, "171/171 SHA-256 verified")


def stage_prior_149() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_149.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_149.py rc={res.returncode}")


def stage_wp67_receipt() -> tuple[bool, str]:
    rec = json.loads(WP67_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.7"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("chains", [])) == 3
    )
    return (ok, f"all_ok={rec.get('all_ok')}, chains={len(rec.get('chains', []))}")


def stage_wp68_receipt() -> tuple[bool, str]:
    rec = json.loads(WP68_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.8"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and rec.get("verification", {}).get("outcome") == "CLOSED_AND_FOLDED_BACK"
        and rec.get("stage1b_operator_scan", {}).get("all_ok") is True
    )
    return (ok, f"all_ok={rec.get('all_ok')}, outcome={rec.get('verification', {}).get('outcome')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 149-file gate", *stage_prior_149()),
        ("WP 6.7 receipt check", *stage_wp67_receipt()),
        ("WP 6.8 receipt check", *stage_wp68_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 171 Locked Artifacts (WP 9.8)")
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
