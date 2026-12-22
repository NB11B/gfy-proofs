#!/usr/bin/env python3
"""Work Package 9.26: Cumulative global regression gate over all 316 locked artifacts.

Locks:
  - 308 prior files from GLOBAL-MANIFEST-308.json
  - 3 WP 9.25b runner files
  - 3 WP 6.34 artifacts (right_reset_leaky_refutation.lean + harness + receipt)
  - 2 WP 6.35 artifacts (quint_mid_and_p_generalization.lean + Rosetta Stone v2 JSON)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-316.json"
WP634_RECEIPT = HERE / "dtbr_wp634_order8_and_leaky_receipts.json"
WP635_ROSETTA = HERE / "dtbr_rosetta_stone_v2_wp635.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 316 or data.get("count") != 316:
        return (False, f"expected 316 entries, found {len(entries)}")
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
    return (True, "316/316 SHA-256 verified")


def stage_prior_308() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_308.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_308.py rc={res.returncode}")


def stage_wp634_receipt() -> tuple[bool, str]:
    rec = json.loads(WP634_RECEIPT.read_text(encoding="utf-8"))
    lean_ok = rec.get("lean_verification", {}).get("all_ok") is True
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.34"
        and rec.get("all_ok") is True
        and rec.get("matches_wp632_prefix") is True
        and rec.get("holds_exact_3_pow_law_at_8") is True
        and rec.get("final_classes") == 9883
        and lean_ok
    )
    return (
        ok,
        f"all_ok={rec.get('all_ok')}, classes={rec.get('final_classes')}, "
        f"max_b2={rec.get('global_max_base2_exp')}, max_b3={rec.get('global_max_base3_exp')}, lean_ok={lean_ok}",
    )


def stage_wp635_rosetta_v2() -> tuple[bool, str]:
    rec = json.loads(WP635_ROSETTA.read_text(encoding="utf-8"))
    n = len(rec.get("entries", []))
    ok = rec.get("ticket") == "SHADOWS-SPACE-001-WP6.35" and n == 11
    return (ok, f"version={rec.get('version')}, entries={n}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 308-file gate", *stage_prior_308()),
        ("WP 6.34 receipt check", *stage_wp634_receipt()),
        ("WP 6.35 Rosetta v2", *stage_wp635_rosetta_v2()),
    ]
    print("GLOBAL REGRESSION GATE — 316 Locked Artifacts (WP 9.26)")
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
