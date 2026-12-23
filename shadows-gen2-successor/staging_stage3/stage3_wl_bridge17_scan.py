#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.246) — Second-Order Bridge-to-Bridge (17x17) & 254x60 WL-Color Scanner.

Extends the kernel `Expr` Weisfeiler-Lehman (WL) subtree color scan to include
all 17 Stage 3 bridge modules (excluding `Stage3SuperCapstone*` and
`SuperGrandCapstone*`) alongside the 237 historical modules and 60 MSC 2020
modules:
  1. `17 x 17` bridge-to-bridge WL-color Jaccard graph (Stage 4 meta-bridge
     candidates — second-order structural isomorphisms across cross-domain bridges).
  2. `254 x 60` cross-corpus WL-color scan (`hist + bridge17` vs `MSC 2020`),
     emitting top 20 diverse pairs.

Zero Mathlib, zero floats, zero RNG, strictly deterministic. Never mutates
`GLOBAL-MANIFEST-1549.json`.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import sys

HERE = pathlib.Path(".")
STAGE = HERE / "staging_post5k_hunt"
S3 = HERE / "staging_stage3"
sys.path.insert(0, str(S3))
import stage3_wl_proposer as wlp  # noqa: E402


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    olean = pathlib.Path(wlp.OLEAN)
    all_oleans = sorted(p.stem for p in olean.glob("*.olean"))
    hist_mods = [
        m for m in all_oleans
        if not m.startswith((
            "Post5K_", "RR_", "MSC", "Stage3", "SuperGrand",
            "Poison", "Alpha", "Taint",
        ))
    ]
    bridge17_mods = sorted(
        m for m in all_oleans
        if m.startswith("Stage3") and not m.startswith("Stage3SuperCapstone")
    )

    msc_to_mod: dict[str, str] = {}
    for fn in ("msc2020_3lane_ledger.jsonl", "msc2020_specific_ledger.jsonl", "msc2020_rem42_ledger.jsonl"):
        for ln in (STAGE / fn).read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            msc = r.get("msc")
            if msc and msc not in msc_to_mod:
                msc_to_mod[msc] = r["module"]
    msc_mods = [msc_to_mod[k] for k in sorted(msc_to_mod)]
    assert len(msc_mods) == 60, f"expected 60 msc modules, got {len(msc_mods)}"
    assert len(bridge17_mods) == 17, f"expected 17 Stage3 bridge modules, got {len(bridge17_mods)}: {bridge17_mods}"

    env = os.environ.copy()
    env["LEAN_PATH"] = str(olean)

    def batch_extract(mods: list[str]) -> tuple[dict[str, list[str]], int]:
        out: dict[str, list[str]] = {}
        failed = 0
        for i in range(0, len(mods), 20):
            batch = mods[i:i + 20]
            try:
                out.update(wlp.extract_wl_colors(batch, env))
            except Exception as exc:
                print(f"BATCH_FAIL: {batch[0]}..{batch[-1]}: {exc}", file=sys.stderr)
                failed += 1
        return out, failed

    hist_wl, h_fail = batch_extract(hist_mods)
    b17_wl, b_fail = batch_extract(bridge17_mods)
    msc_wl, m_fail = batch_extract(msc_mods)

    # 1. 17 x 17 bridge-to-bridge WL-color Jaccard graph (upper triangle)
    b17_sets = {m: set(b17_wl.get(m, [])) for m in bridge17_mods}
    b17_pairs = []
    for i, m1 in enumerate(bridge17_mods):
        s1 = b17_sets[m1]
        if not s1:
            continue
        for m2 in bridge17_mods[i + 1:]:
            s2 = b17_sets[m2]
            if not s2:
                continue
            inter = len(s1 & s2)
            union = len(s1 | s2)
            jacc_milli = (inter * 1000) // union if union else 0
            b17_pairs.append({
                "bridge_a": m1,
                "bridge_b": m2,
                "wl_jaccard_milli": jacc_milli,
                "shared_wl_colors": inter,
                "union_wl_colors": union,
            })
    b17_pairs.sort(key=lambda x: (-x["wl_jaccard_milli"], -x["shared_wl_colors"], x["bridge_a"], x["bridge_b"]))

    # Per-bridge color counts for transparency
    b17_color_counts = {m: len(b17_sets[m]) for m in bridge17_mods}

    # 2. 254 x 60 cross-corpus scan (hist + bridge17 vs MSC 2020)
    combined_wl = dict(hist_wl)
    combined_wl.update(b17_wl)
    combined_sets = {m: set(cs) for m, cs in combined_wl.items() if cs}
    msc_sets = {k: set(msc_wl.get(msc_to_mod[k], [])) for k in sorted(msc_to_mod)}
    msc_sets = {k: s for k, s in msc_sets.items() if s}

    scored_254x60 = []
    for src_m, ss in sorted(combined_sets.items()):
        kind = "stage3_bridge" if src_m in b17_sets else "historical"
        for msc_k, ms in sorted(msc_sets.items()):
            inter = len(ss & ms)
            if inter < 8:
                continue
            union = len(ss | ms)
            jacc_milli = (inter * 1000) // union
            scored_254x60.append({
                "source_kind": kind,
                "source_module": src_m,
                "msc": msc_k,
                "msc_module": msc_to_mod[msc_k],
                "wl_jaccard_milli": jacc_milli,
                "shared_wl_colors": inter,
                "union_wl_colors": union,
            })
    scored_254x60.sort(key=lambda x: (-x["wl_jaccard_milli"], -x["shared_wl_colors"], x["source_module"], x["msc"]))

    top20_diverse = []
    used_s: set[str] = set()
    used_m: set[str] = set()
    for p in scored_254x60:
        if p["source_module"] in used_s or p["msc"] in used_m:
            continue
        top20_diverse.append(p)
        used_s.add(p["source_module"])
        used_m.add(p["msc"])
        if len(top20_diverse) == 20:
            break

    # Also top 15 strictly Stage3-bridge x MSC pairs (excluding self-hits already expected)
    top15_b17_x_msc = [p for p in scored_254x60 if p["source_kind"] == "stage3_bridge"][:15]

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.246-WL-BRIDGE17-AND-254x60-SCAN",
        "historical_modules_indexed": len(hist_wl),
        "historical_modules_total": len(hist_mods),
        "bridge17_modules_indexed": len(b17_wl),
        "bridge17_modules_total": len(bridge17_mods),
        "msc_modules_indexed": len(msc_wl),
        "msc_modules_total": len(msc_mods),
        "failed_batches": h_fail + b_fail + m_fail,
        "bridge17_color_counts": b17_color_counts,
        "bridge17_pairs_total": len(b17_pairs),
        "bridge17_top_20_pairs": b17_pairs[:20],
        "bridge17_jacc_range_milli": [
            b17_pairs[-1]["wl_jaccard_milli"] if b17_pairs else 0,
            b17_pairs[0]["wl_jaccard_milli"] if b17_pairs else 0,
        ],
        "qualifying_254x60_pairs_ge8": len(scored_254x60),
        "top_20_diverse_254x60": top20_diverse,
        "top_15_bridge17_x_msc": top15_b17_x_msc,
        "float_free": True,
        "rng_free": True,
    }

    out_path = S3 / "stage3_wl_bridge17_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"WL_B17_254x60_DONE: hist={len(hist_wl)}/{len(hist_mods)} "
        f"b17={len(b17_wl)}/{len(bridge17_mods)} msc={len(msc_wl)}/60 "
        f"failed={h_fail + b_fail + m_fail} "
        f"b17_pairs={len(b17_pairs)} range={receipt['bridge17_jacc_range_milli']} "
        f"254x60_ge8={len(scored_254x60)} sha256={sha256_file(out_path)}"
    )
    print("--- TOP 12 BRIDGE-TO-BRIDGE (STAGE 4 META-BRIDGE CANDIDATES) ---")
    for idx, p in enumerate(b17_pairs[:12], 1):
        print(
            f"  #{idx:02d} wl_jacc={p['wl_jaccard_milli']:3d}‰ "
            f"({p['shared_wl_colors']:2d}/{p['union_wl_colors']:2d}) "
            f"{p['bridge_a']} ↔ {p['bridge_b']}"
        )
    print("--- TOP 10 BRIDGE x MSC ---")
    for idx, p in enumerate(top15_b17_x_msc[:10], 1):
        print(
            f"  #{idx:02d} wl_jacc={p['wl_jaccard_milli']:3d}‰ "
            f"({p['shared_wl_colors']:2d}/{p['union_wl_colors']:2d}) "
            f"{p['source_module']} ↔ MSC {p['msc']} ({p['msc_module']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
