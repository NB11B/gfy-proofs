#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.229) — MSC 2020 60-Class DTBR-Rooted Tracker.

Reads `msc2020_full_queue.json` (immutable raw taxonomy), enriches all 60
theorem-bearing MSC 2020 classes (`03`..`94`) with `dtbr_roots` and
`emergence_bridge` metadata, and writes `msc2020_full_queue_rooted.json`
plus a deterministic coverage report (`msc2020_coverage_report.json`).

Never mutates `GLOBAL-MANIFEST-1396.json` or any historical ledger.
"""

from __future__ import annotations

import collections
import hashlib
import json
import pathlib

STAGE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor/staging_post5k_hunt")
RAW_QUEUE = STAGE / "msc2020_full_queue.json"
ROOTED_QUEUE = STAGE / "msc2020_full_queue_rooted.json"
REPORT = STAGE / "msc2020_coverage_report.json"

# Deterministic lane-default DTBRCore roots + class-specific overrides
LANE_DEFAULT_ROOTS = {
    "EXACT_CORE": ["algebra", "Comp", "Iter"],
    "EXACT_SKELETON": ["log_scale", "recursion", "Ω"],
    "CONSERVATION_STRUCT": ["Ω", "IsInversePair", "FreezeOrderSwap"],
}

SPECIFIC_ROOTS = {
    "03": ["recursion", "Comp", "VerifiedStratum"],
    "05": ["geometry", "Ω", "FoldInvariant"],
    "06": ["recursion", "ClosureOp", "Iter"],
    "08": ["algebra", "Comp", "Conj"],
    "11": ["algebra", "SmoothExclusion", "MonoidInvariant"],
    "12": ["algebra", "MonoidInvariant", "Comp"],
    "15": ["algebra", "geometry", "DTBR4"],
    "17": ["algebra", "FreezeOrderSwap", "DTBR4"],
    "18": ["Comp", "Iter", "Conj", "VerifiedStratum"],
    "20": ["algebra", "Conj", "IsInversePair"],
    "22": ["algebra", "MonoidInvariant", "IsInversePair"],
    "31": ["geometry", "Ω", "FoldInvariant"],
    "33": ["recursion", "log_scale", "Iter"],
    "35": ["geometry", "Ω", "FoldInvariant"],
    "37": ["recursion", "Iter", "Conj"],
    "42": ["algebra", "IsInversePair", "Ω"],
    "43": ["algebra", "Conj", "IsInversePair"],
    "46": ["geometry", "log_scale", "DTBR4"],
    "51": ["geometry", "DTBR4", "Conj"],
    "52": ["geometry", "DTBR4", "Ω"],
    "54": ["recursion", "ClosureOp", "Comp"],
    "55": ["geometry", "IsInversePair", "Comp"],
    "57": ["geometry", "Ω", "IsInversePair"],
    "58": ["geometry", "IsInversePair", "FreezeOrderSwap"],
    "60": ["log_scale", "Ω", "FoldInvariant"],
    "68": ["recursion", "Comp", "FoldInvariant"],
    "70": ["Ω", "IsInversePair", "FreezeOrderSwap"],
    "76": ["Ω", "FoldInvariant", "geometry"],
    "78": ["IsInversePair", "Comp", "FreezeOrderSwap"],
    "80": ["Ω", "log_scale", "MonoidInvariant"],
    "81": ["FreezeOrderSwap", "IsInversePair", "DTBR4"],
    "82": ["Ω", "log_scale", "FoldInvariant"],
    "83": ["MonoidInvariant", "IsInversePair", "DTBR4"],
    "90": ["Ω", "FoldInvariant", "recursion"],
    "91": ["algebra", "Ω", "FreezeOrderSwap"],
    "92": ["Ω", "FoldInvariant", "log_scale"],
    "93": ["recursion", "Iter", "MonoidInvariant"],
    "94": ["geometry", "IsInversePair", "FoldInvariant"],
}


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    data = json.loads(RAW_QUEUE.read_text(encoding="utf-8"))
    classes = data["classes"]
    assert len(classes) == 60, f"Expected 60 MSC classes, got {len(classes)}"
    excluded = set(data["excluded_meta_classes"])

    enriched = []
    lane_counts: dict[str, int] = collections.Counter()
    root_counts: dict[str, int] = collections.Counter()
    for c in classes:
        msc = c["msc"]
        assert msc not in excluded, f"Excluded meta class leaked: {msc}"
        roots = SPECIFIC_ROOTS.get(msc, LANE_DEFAULT_ROOTS[c["lane"]])
        primary_target = c["targets"][0]
        entry = dict(c)
        entry["dtbr_roots"] = roots
        entry["emergence_bridge"] = f"dtbr_root_to_msc{msc}_{primary_target}"
        entry["status"] = "OPEN"
        enriched.append(entry)
        lane_counts[c["lane"]] += 1
        for r in roots:
            root_counts[r] += 1

    out_data = dict(data)
    out_data["schema_version"] = "1.1.0-dtbr-rooted"
    out_data["classes"] = enriched
    ROOTED_QUEUE.write_text(json.dumps(out_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    report = {
        "ticket": "SHADOWS-SPACE-001-WP6.229-MSC2020-ROOTED-TRACKER",
        "total_classes": len(enriched),
        "excluded_meta_classes": sorted(excluded),
        "lane_distribution": dict(sorted(lane_counts.items())),
        "dtbr_root_fanout": dict(sorted(root_counts.items())),
        "status_counts": {"OPEN": len(enriched), "PARTIAL": 0, "VERIFIED": 0},
        "coverage_pct": 0,
        "raw_queue_sha256": sha256_file(RAW_QUEUE),
        "rooted_queue_sha256": sha256_file(ROOTED_QUEUE),
    }
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"MSC2020_ROOTED_OK: classes={len(enriched)} lanes={report['lane_distribution']} "
        f"rooted_sha256={report['rooted_queue_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
