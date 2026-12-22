#!/usr/bin/env python3
"""Work Package 9.19: Cumulative global regression gate over all 264 locked artifacts.

Locks:
  - 257 prior files from GLOBAL-MANIFEST-257.json
  - 3 WP 9.18 runner files
  - 1 WP 6.22 orbit diagnostic receipt
  - 3 WP 6.23 closed-loop barrier artifacts

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-264.json"
WP622_RECEIPT = HERE / "dtbr_wp622_order5_orbit_receipts.json"
WP623_RECEIPT = HERE / "dtbr_wp623_closed_loop_barrier_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 264 or data.get("count") != 264:
        return (False, f"expected 264 entries, found {len(entries)}")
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
    return (True, "264/264 SHA-256 verified")


def stage_prior_257() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_257.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_257.py rc={res.returncode}")


def stage_wp622_receipt() -> tuple[bool, str]:
    rec = json.loads(WP622_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.22"
        and rec.get("order5_novel_total") == 1047
        and rec.get("max_base_3_exp") == 1
        and rec.get("by_combinator_tag", {}).get("Comp") == 1020
    )
    return (ok, f"novel={rec.get('order5_novel_total')}, Comp={rec.get('by_combinator_tag', {}).get('Comp')}, max_b3={rec.get('max_base_3_exp')}")


def stage_wp623_receipt() -> tuple[bool, str]:
    rec = json.loads(WP623_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.23"
        and rec.get("all_ok") is True
        and rec.get("classes_preserved_exact") is True
        and rec.get("evaluations_saved_by_L") == 24
    )
    return (ok, f"all_ok={rec.get('all_ok')}, saved={rec.get('evaluations_saved_by_L')}, preserved={rec.get('classes_preserved_exact')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 257-file gate", *stage_prior_257()),
        ("WP 6.22 receipt check", *stage_wp622_receipt()),
        ("WP 6.23 receipt check", *stage_wp623_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 264 Locked Artifacts (WP 9.19)")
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
