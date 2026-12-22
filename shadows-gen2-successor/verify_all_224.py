#!/usr/bin/env python3
"""Work Package 9.14: Cumulative global regression gate over all 224 locked artifacts.

Locks:
  - 212 prior files from GLOBAL-MANIFEST-212.json
  - 3 WP 9.13 runner files
  - 4 WP 6.14 artifacts (3 + discovered_order2_identities.lean)
  - 5 WP 6.15 artifacts (3 + 2 dtbr_auto_meta_v2 .lean)

Zero floats. Zero mutation.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-224.json"
WP614_RECEIPT = HERE / "dtbr_wp614_auto_meta_receipts.json"
WP615_RECEIPT = HERE / "dtbr_wp615_probe_triple_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 224 or data.get("count") != 224:
        return (False, f"expected 224 entries, found {len(entries)}")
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
    return (True, "224/224 SHA-256 verified")


def stage_prior_212() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_212.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_212.py rc={res.returncode}")


def stage_wp614_receipt() -> tuple[bool, str]:
    rec = json.loads(WP614_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.14"
        and rec.get("all_ok") is True
        and rec.get("discovery", {}).get("novel_distinct_count") == 53
    )
    return (ok, f"all_ok={rec.get('all_ok')}, novel={rec.get('discovery', {}).get('novel_distinct_count')}")


def stage_wp615_receipt() -> tuple[bool, str]:
    rec = json.loads(WP615_RECEIPT.read_text(encoding="utf-8"))
    ok = (
        rec.get("ticket") == "SHADOWS-SPACE-001-WP6.15"
        and rec.get("all_ok") is True
        and rec.get("probe_collision", {}).get("weak_vertex_only_collides") is True
        and rec.get("probe_collision", {}).get("full_with_centroid_catches") is True
        and rec.get("triple_face_thirds_closure", {}).get("status") == "CLOSED"
    )
    return (ok, f"all_ok={rec.get('all_ok')}, thirds={rec.get('triple_face_thirds_closure', {}).get('status')}")


def main() -> int:
    stages = [
        ("Global SHA-256 lock", *stage_global_sha()),
        ("Prior 212-file gate", *stage_prior_212()),
        ("WP 6.14 receipt check", *stage_wp614_receipt()),
        ("WP 6.15 receipt check", *stage_wp615_receipt()),
    ]
    print("GLOBAL REGRESSION GATE — 224 Locked Artifacts (WP 9.14)")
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
