#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.238) — Non-Traditional Cross-Cluster Bridge Proposer (Stage 3).

Completely deterministic, zero-float, zero-RNG proposal engine scanning all 60
verified MSC 2020 modules from `GLOBAL-MANIFEST-1513.json` (`equations_db_v23.jsonl`)
to discover surprising CROSS-LANE bridge candidates via:

  1. Proof-Skeleton AST/Token-Subtree Jaccard Overlap (structural isomorphism across
     different mathematical domains & lanes)
  2. Dual / Adjoint / Obstruction-Signature Pairing (contravariant & failure-mode
     clustering: involution, skew/antisymm, nilpotent/div-curl, duality/minimax,
     conservation/zero-sum)

Strictly a PROPOSAL generator outside Lean — every promoted bridge must still
compile in Lean 4.37.1, pass `evaluate_candidate(..., seen_dbj=..., seen_skel=...)`,
and reject hypothesis-drop mutations (`rc=1`). Never mutates `GLOBAL-MANIFEST-1513.json`.
"""

from __future__ import annotations

import collections
import hashlib
import itertools
import json
import pathlib
import re

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
S3 = HERE / "staging_stage3"

STRUCT_TOKENS = re.compile(
    r"\b(induction|cases|omega|grind|decide|rfl|simp|rw|exact|unfold|"
    r"Int\.mul_nonneg|Int\.mul_le_mul_of_nonneg_left|Int\.neg_mul_neg|"
    r"Int\.max_le|Int\.le_min|Int\.le_trans|Nat\.pow_succ|Nat\.gcd_rec|"
    r"Nat\.mul_add_div|Nat\.mul_add_mod|DTBRCore\.Comp|DTBRCore\.Iter|"
    r"DTBR4|Chain2|SmallCat|Bool|List|Prod\.ext)\b"
)

OBSTRUCTION_TAGS = {
    "NILPOTENT_EXACT_ZERO": re.compile(r"(= 0|zeroC|d_sq_zero|div_curl|ext_deriv|stokes|kirchhoff|centered_sum|zero_work)"),
    "INVOLUTION_ANTISYM": re.compile(r"(antisymm|anticommute|involution|adjoint|transpose|pauli|reflect|spin_flip|z2_flip)"),
    "DUALITY_MINIMAX": re.compile(r"(minimax|farkas|dual|gapSum|galois|adjunct|markov|convex|halfspace|chebyshev)"),
    "CONSERVATION_NORM": re.compile(r"(conserve|invariant|preserv|det|minkInterval|angMom|sympArea|disc_shift|euler)"),
}


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def extract_bigrams(tokens: list[str]) -> set[str]:
    if len(tokens) < 2:
        return set(tokens)
    return {f"{tokens[i]}>{tokens[i+1]}" for i in range(len(tokens) - 1)} | set(tokens)


def main() -> int:
    rooted = json.loads((STAGE / "msc2020_full_queue_rooted.json").read_text(encoding="utf-8"))["classes"]
    meta_by_msc = {c["msc"]: c for c in rooted}

    # Gather exact Lean file for each of the 60 MSC 2020 classes from locked ledgers
    msc_info: dict[str, dict] = {}
    for fn in ("msc2020_3lane_ledger.jsonl", "msc2020_specific_ledger.jsonl", "msc2020_rem42_ledger.jsonl"):
        for ln in (STAGE / fn).read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            msc = r.get("msc")
            if not msc or msc in msc_info:
                continue
            p = pathlib.Path(r["lean_file"]) if r.get("lean_file") else None
            if p is None or not p.exists():
                # Fallback locate by module name
                for sub in ("msc_modules", "spec_modules", "msc42_modules"):
                    cand = STAGE / sub / f"{r['module']}.lean"
                    if cand.exists():
                        p = cand
                        break
            if p is None or not p.exists():
                continue
            src = p.read_text(encoding="utf-8")
            toks = STRUCT_TOKENS.findall(src)
            feats = extract_bigrams(toks)
            tags = sorted(k for k, pat in OBSTRUCTION_TAGS.items() if pat.search(src))
            roots = sorted(meta_by_msc[msc]["dtbr_roots"])
            msc_info[msc] = {
                "msc": msc,
                "name": meta_by_msc[msc]["name"],
                "lane": meta_by_msc[msc]["lane"],
                "module": r["module"],
                "feats": feats,
                "tags": tags,
                "roots": roots,
            }

    assert len(msc_info) == 60, f"Expected 60 MSC modules, found {len(msc_info)}"

    # Score every CROSS-LANE pair (rational integer numerator/denominator — ZERO FLOATS!)
    scored_pairs = []
    for a, b in itertools.combinations(sorted(msc_info), 2):
        ia, ib = msc_info[a], msc_info[b]
        if ia["lane"] == ib["lane"]:
            continue
        inter_f = len(ia["feats"] & ib["feats"])
        union_f = len(ia["feats"] | ib["feats"]) or 1
        shared_tags = sorted(set(ia["tags"]) & set(ib["tags"]))
        shared_roots = sorted(set(ia["roots"]) & set(ib["roots"]))
        # Pure integer composite rank: skeleton Jaccard (scaled x1000) + 250*shared_tags + 150*shared_roots
        jacc_milli = (inter_f * 1000) // union_f
        score = jacc_milli + 250 * len(shared_tags) + 150 * len(shared_roots)
        if not shared_tags and inter_f == 0:
            continue
        scored_pairs.append({
            "pair": [a, b],
            "lanes": [ia["lane"], ib["lane"]],
            "modules": [ia["module"], ib["module"]],
            "score": score,
            "skeleton_jaccard_milli": jacc_milli,
            "shared_features": inter_f,
            "shared_obstruction_tags": shared_tags,
            "shared_dtbr_roots": shared_roots,
        })

    scored_pairs.sort(key=lambda x: (-x["score"], x["pair"][0], x["pair"][1]))

    # Group obstruction families across all 60 classes
    obs_families: dict[str, list[str]] = collections.defaultdict(list)
    for msc, info in sorted(msc_info.items()):
        for t in info["tags"]:
            obs_families[t].append(msc)

    # Select top 12 diverse cross-lane proposals (max 2 appearances per MSC so results span taxonomy)
    diverse_top = []
    appear: dict[str, int] = collections.Counter()
    for p in scored_pairs:
        a, b = p["pair"]
        if appear[a] >= 2 or appear[b] >= 2:
            continue
        diverse_top.append(p)
        appear[a] += 1
        appear[b] += 1
        if len(diverse_top) == 12:
            break

    out = {
        "ticket": "SHADOWS-SPACE-001-WP6.238-CROSS-CLUSTER-PROPOSER",
        "msc_classes_scanned": len(msc_info),
        "cross_lane_pairs_scored": len(scored_pairs),
        "float_free": True,
        "rng_free": True,
        "obstruction_families": {k: sorted(v) for k, v in sorted(obs_families.items())},
        "top_12_diverse_cross_lane_proposals": diverse_top,
    }
    S3.mkdir(parents=True, exist_ok=True)
    out_path = S3 / "stage3_cross_cluster_proposals.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PROPOSER_DONE: scanned={len(msc_info)} pairs={len(scored_pairs)} top={len(diverse_top)} sha256={sha256_file(out_path)}")
    for idx, p in enumerate(diverse_top[:8], 1):
        print(
            f"  #{idx:02d} score={p['score']:4d} jacc={p['skeleton_jaccard_milli']:3d}‰ "
            f"MSC {p['pair'][0]}×{p['pair'][1]} ({p['modules'][0]} ↔ {p['modules'][1]}) "
            f"tags={p['shared_obstruction_tags']} roots={p['shared_dtbr_roots']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
