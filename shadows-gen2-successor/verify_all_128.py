#!/usr/bin/env python3
"""Work Package 9.6: Cumulative global regression gate over all 128 locked artifacts.

Locks:
  - 91 prior files from GLOBAL-MANIFEST-91.json
  - 3 WP 9.5 runner files
  - 4 WP 8.10 artifacts
  - 14 WP 6.3 artifacts (3 + 11 dtbr_discovery_corpus)
  - 16 WP 6.4 artifacts (3 + 13 dtbr_discovery_corpus_v2)

Zero mutation on any locked file. Zero floats.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-128.json"
WP63_RECEIPT = HERE / "dtbr_discovery_loop_receipts.json"
WP64_RECEIPT = HERE / "dtbr_four_lane_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 128 or data.get("count") != 128:
        return (False, f"expected 128 entries, found {len(entries)}")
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
    return (True, "128/128 SHA-256 verified")


def stage_prior_91() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_91.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_91.py rc={res.returncode}")


def stage_wp63_receipt() -> tuple[bool, str]:
    rec = json.loads(WP63_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.3"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("scenarios", [])) == 4
    )
    return (ok, f"all_ok={rec.get('all_ok')}, scenarios={len(rec.get('scenarios', []))}")


def stage_wp64_receipt() -> tuple[bool, str]:
    rec = json.loads(WP64_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.4"
        and rec.get("all_ok") is True
        and rec.get("float_free") is True
        and rec.get("rng_free") is True
        and len(rec.get("scenarios", [])) == 7
    )
    return (ok, f"all_ok={rec.get('all_ok')}, scenarios={len(rec.get('scenarios', []))}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 91-file gate", *stage_prior_91()),
        ("WP 6.3 receipt check", *stage_wp63_receipt()),
        ("WP 6.4 receipt check", *stage_wp64_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 128 Locked Artifacts (WP 9.6)")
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
