#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.243) — Full 237×60 Cross-Corpus Kernel Expr WL-Color Scanner.

Runs deterministic Lean 4.37.1 MetaM WL-color subtree extraction across ALL
237 historical `.olean` modules (7,178 theorems: `MinedFam1–180`, `Adapter*`,
`Seam*`, `SuperStrataCapstone*`) × ALL 60 MSC 2020 modules (`03`..`94`).

Ranks the highest-signal `Historical × MSC 2020` cross-corpus bridges strictly
by kernel `Expr` operator-DAG WL-color Jaccard overlap (milli-units, zero floats,
zero RNG). Never mutates `GLOBAL-MANIFEST-1526.json`.
"""

from __future__ import annotations

import collections
import hashlib
import json
import os
import pathlib
import sys

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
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
        if not m.startswith(("Post5K_", "RR_", "MSC", "Stage3", "Poison", "Alpha", "Taint"))
    ]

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
    assert len(msc_mods) == 60

    env = os.environ.copy()
    env["LEAN_PATH"] = str(olean)

    def batch_extract(mods: list[str]) -> tuple[dict[str, list[str]], int]:
        out: dict[str, list[str]] = {}
        failed = 0
        for i in range(0, len(mods), 20):
            batch = mods[i:i + 20]
            try:
                out.update(wlp.extract_wl_colors(batch, env))
            except Exception:
                failed += 1
        return out, failed

    hist_wl, h_fail = batch_extract(hist_mods)
    msc_wl, m_fail = batch_extract(msc_mods)

    # Focus on substantive cross-corpus pairs: MinedFam/Adapter/Seam vs MSC 2020
    scored = []
    hist_sets = {m: set(cs) for m, cs in hist_wl.items() if cs}
    msc_sets = {k: set(msc_wl.get(msc_to_mod[k], [])) for k in sorted(msc_to_mod)}
    msc_sets = {k: s for k, s in msc_sets.items() if s}

    for hm, hs in sorted(hist_sets.items()):
        for msc_k, ms in sorted(msc_sets.items()):
            inter = len(hs & ms)
            if inter < 8:
                continue
            union = len(hs | ms)
            jacc_milli = (inter * 1000) // union
            scored.append({
                "hist_module": hm,
                "msc": msc_k,
                "msc_module": msc_to_mod[msc_k],
                "wl_jaccard_milli": jacc_milli,
                "shared_wl_colors": inter,
                "union_wl_colors": union,
            })

    scored.sort(key=lambda x: (-x["wl_jaccard_milli"], -x["shared_wl_colors"], x["hist_module"], x["msc"]))

    # Diverse top 15 (at most 1 per MSC and 1 per historical module for breadth)
    top15 = []
    used_h: set[str] = set()
    used_m: set[str] = set()
    for p in scored:
        if p["hist_module"] in used_h or p["msc"] in used_m:
            continue
        top15.append(p)
        used_h.add(p["hist_module"])
        used_m.add(p["msc"])
        if len(top15) == 15:
            break

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.243-WL-CORPUS-237x60-SCAN",
        "historical_modules_indexed": len(hist_wl),
        "historical_modules_total": len(hist_mods),
        "msc_modules_indexed": len(msc_wl),
        "msc_modules_total": len(msc_mods),
        "failed_batches": h_fail + m_fail,
        "qualifying_pairs_ge8": len(scored),
        "float_free": True,
        "rng_free": True,
        "top_15_diverse_hist_x_msc": top15,
    }
    out_path = S3 / "stage3_wl_corpus237x60_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"WL_237x60_DONE: hist={len(hist_wl)}/{len(hist_mods)} msc={len(msc_wl)}/60 "
        f"failed={h_fail + m_fail} pairs={len(scored)} sha256={sha256_file(out_path)}"
    )
    for idx, p in enumerate(top15[:10], 1):
        print(
            f"  #{idx:02d} wl_jacc={p['wl_jaccard_milli']:3d}‰ ({p['shared_wl_colors']:2d}/{p['union_wl_colors']:2d}) "
            f"{p['hist_module']} ↔ MSC {p['msc']} ({p['msc_module']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
