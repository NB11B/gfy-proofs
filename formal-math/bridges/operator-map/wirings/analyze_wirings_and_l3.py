#!/usr/bin/env python3
"""
Follow-up diagnostic analysis of the exhaustive wiring enumeration:
1. Per-size top wirings (sizes 1, 2, 3, 4).
2. Genuine-synthesis score: counts fillings that reproduce a catalog operator
   WITHOUT using that target operator as one of the filled holes (eliminating
   the idempotent avg(y,y)=y and zero-padding sub(y,y)=0 degeneracies).
3. Level-3 mechanical search: enumerate pairwise compositions of the top
   size 1-4 wirings and detect exact behavioral equalities across all fillings.
"""
from __future__ import annotations
import csv
import itertools
import json
from pathlib import Path
from enumerate_wirings import (
    UNARY_NAMES, BINARY_NAMES, UNARY_FNS, BINARY_FNS,
    UNARY_TARGETS, BINARY_TARGETS, G1, G2,
    explore_arity, eval_tree_on_grid, tree_str
)

OUT_DIR = Path(__file__).resolve().parent

def genuine_synthesis_analysis(res: dict) -> list[dict]:
    arity = res["arity"]
    targets = UNARY_TARGETS if arity == 1 else BINARY_TARGETS
    enriched = []
    for r in res["records"]:
        table = r["table"]
        synth_hits = 0
        synth_targets: set[str] = set()
        synth_examples: list[str] = []
        for (uf, bf), vec in table.items():
            if vec in targets:
                tname = targets[vec]
                used_ops = {UNARY_NAMES[u] for u in uf} | {BINARY_NAMES[b] for b in bf}
                if tname not in used_ops:
                    synth_hits += 1
                    synth_targets.add(tname)
                    if len(synth_examples) < 6:
                        parts = [f"u{i+1}={UNARY_NAMES[u]}" for i, u in enumerate(uf)] +                                 [f"b{i+1}={BINARY_NAMES[b]}" for i, b in enumerate(bf)]
                        synth_examples.append(f"({', '.join(parts)}) -> {tname}")
        enriched.append({
            "size": r["size"],
            "expr": r["expr"],
            "nu": r["nu"],
            "nb": r["nb"],
            "num_fillings": r["num_fillings"],
            "synth_targets": len(synth_targets),
            "synth_target_list": sorted(synth_targets),
            "synth_hits": synth_hits,
            "synth_score": 10 * len(synth_targets) + synth_hits,
            "raw_score": r["recurrence_score"],
            "new_behaviors": r["distinct_new_behaviors"],
            "synth_examples": synth_examples,
        })
    enriched.sort(key=lambda x: (-x["synth_score"], x["size"], -x["new_behaviors"], x["expr"]))
    return enriched

def main() -> None:
    res1 = explore_arity(1)
    res2 = explore_arity(2)

    for label, res in (("UNARY-OUTPUT", res1), ("BINARY-OUTPUT", res2)):
        print(f"=== {label}: TOP BY SIZE (RAW SCORE) ===")
        for s in (1, 2, 3, 4):
            sub = [r for r in res["records"] if r["size"] == s]
            sub.sort(key=lambda r: (-r["recurrence_score"], -r["distinct_new_behaviors"], r["expr"]))
            print(f"  Size {s} ({len(sub)} unique):")
            for r in sub[:5]:
                print(f"    {r['expr']:26s} | raw={r['recurrence_score']:3d} targets={r['distinct_catalog_targets']} hits={r['catalog_hits']:2d} new={r['distinct_new_behaviors']:3d} | {','.join(r['catalog_targets'])}")

        synth = genuine_synthesis_analysis(res)
        print(f"\n=== {label}: TOP 15 BY GENUINE SYNTHESIS (target not in filled holes) ===")
        for idx, x in enumerate(synth[:15], start=1):
            print(f"  #{idx:2d} [s={x['size']}, u={x['nu']}, b={x['nb']}] {x['expr']:26s} | s_targets={x['synth_targets']} s_hits={x['synth_hits']:2d} s_score={x['synth_score']:2d} new={x['new_behaviors']:3d} | {','.join(x['synth_target_list'])} | ex: {x['synth_examples'][:2]}")

        # Also check size <= 2 genuine synthesis specifically
        print(f"\n=== {label}: ALL SIZE <= 2 WITH GENUINE SYNTHESIS > 0 ===")
        for x in [e for e in synth if e["size"] <= 2 and e["synth_hits"] > 0]:
            print(f"  [s={x['size']}] {x['expr']:22s} | s_targets={x['synth_targets']} s_hits={x['synth_hits']:2d} | {x['synth_examples']}")

        # Save synthesis CSV
        scsv = OUT_DIR / f"synthesis_arity{res['arity']}.csv"
        with scsv.open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=["rank", "size", "expr", "nu", "nb", "num_fillings", "synth_targets", "synth_hits", "synth_score", "raw_score", "new_behaviors", "synth_target_list", "synth_examples"])
            w.writeheader()
            for idx, x in enumerate(synth, start=1):
                w.writerow({
                    "rank": idx,
                    **{k: x[k] for k in ("size", "expr", "nu", "nb", "num_fillings", "synth_targets", "synth_hits", "synth_score", "raw_score", "new_behaviors")},
                    "synth_target_list": ";".join(x["synth_target_list"]),
                    "synth_examples": " | ".join(x["synth_examples"]),
                })

    # =========================================================================
    # LEVEL 3: Mechanical Search over Pairwise Combinations of Top L2 Wirings
    # =========================================================================
    print("\n=== LEVEL-3 MECHANICAL EQUALITY SEARCH ===")
    # Define clean typed L2 operators (acting on catalog functions):
    # Family A: (Bin -> Bin) operators:
    #   IdB(B) = B
    #   Swap(B)(x,y) = B(y,x)
    #   RightTwist_u(B)(x,y) = B(x, u(y))   for u in U
    #   LeftTwist_u(B)(x,y)  = B(u(x), y)   for u in U
    #   PostComp_u(B)(x,y)   = u(B(x, y))   for u in U
    #   BothTwist_u(B)(x,y)  = B(u(x), u(y)) for u in U
    #   BinTrans_u(B)(x,y)   = u(B(u(x), u(y))) for u in U
    bin_l2: dict[str, callable] = {
        "IdB": lambda B: B,
        "Swap": lambda B: (lambda x, y: B(y, x)),
    }
    for uname, ufn in zip(UNARY_NAMES, UNARY_FNS):
        bin_l2[f"RightTwist({uname})"] = (lambda u: (lambda B: (lambda x, y: B(x, u(y)))))(ufn)
        bin_l2[f"LeftTwist({uname})"]  = (lambda u: (lambda B: (lambda x, y: B(u(x), y))))(ufn)
        bin_l2[f"PostComp({uname})"]   = (lambda u: (lambda B: (lambda x, y: u(B(x, y)))))(ufn)
        bin_l2[f"BothTwist({uname})"]  = (lambda u: (lambda B: (lambda x, y: B(u(x), u(y)))))(ufn)
        bin_l2[f"BinTrans({uname})"]   = (lambda u: (lambda B: (lambda x, y: u(B(u(x), u(y))))))(ufn)

    def sig_bin_l2(L) -> tuple:
        return tuple(tuple(L(B)(x, y) for (x, y) in G2) for B in BINARY_FNS)

    l2_sigs = {name: sig_bin_l2(L) for name, L in bin_l2.items()}
    sig_to_name = {}
    for name, s in l2_sigs.items():
        sig_to_name.setdefault(s, []).append(name)

    # Enumerate all pairwise compositions L1 o L2
    l3_identities = []
    l3_commuting = []
    names = list(bin_l2.keys())
    for i, n1 in enumerate(names):
        for j, n2 in enumerate(names):
            if n1 == "IdB" or n2 == "IdB":
                continue
            comp_fn = (lambda f1, f2: (lambda B: f1(f2(B))))(bin_l2[n1], bin_l2[n2])
            csig = sig_bin_l2(comp_fn)
            if csig in sig_to_name:
                l3_identities.append((n1, n2, sig_to_name[csig][0]))
            if i < j:
                comp_rev = (lambda f1, f2: (lambda B: f2(f1(B))))(bin_l2[n1], bin_l2[n2])
                if csig == sig_bin_l2(comp_rev):
                    l3_commuting.append((n1, n2))

    # Also test (Bin -> Un) o (Bin -> Bin): specifically Diag o L
    def sig_diag_l(L) -> tuple:
        return tuple(tuple(L(B)(x, x) for x in G1) for B in BINARY_FNS)
    diag_base = sig_diag_l(bin_l2["IdB"])
    diag_absorbs = [n for n, L in bin_l2.items() if n != "IdB" and sig_diag_l(L) == diag_base]

    print(f"  Bin->Bin L2 pool size: {len(names)} (total ordered pairs tested: {(len(names)-1)**2})")
    print(f"  Exact L3 composition collapses (L1 o L2 = L3 in pool): {len(l3_identities)}")
    for a, b, c in l3_identities[:30]:
        print(f"    {a} o {b} = {c}")
    print(f"  Commuting L2 pairs (L1 o L2 = L2 o L1 across all 5 B on G2): {len(l3_commuting)}")
    for a, b in l3_commuting[:25]:
        print(f"    [{a}, {b}] = 0")
    print(f"  Diag absorbs L (Diag o L = Diag): {diag_absorbs}")

    # Save L3 discoveries JSON
    l3_out = {
        "pool_size": len(names),
        "identities_count": len(l3_identities),
        "identities": l3_identities,
        "commuting_count": len(l3_commuting),
        "commuting_pairs": l3_commuting,
        "diag_absorbs": diag_absorbs,
    }
    (OUT_DIR / "l3_discoveries.json").write_text(json.dumps(l3_out, indent=2), encoding="utf-8")

if __name__ == "__main__":
    main()
