#!/usr/bin/env python3
"""Mechanical Operator Emergence Engine:
Enumerates exact formal power series from operator words (including Fix and Fix-in-Fix),
deduplicates by exact coefficient vector, runs exact Fraction structure detectors,
saves emergence_results.jsonl, and prints summary statistics."""
import json
import time
from collections import Counter, defaultdict
from fractions import Fraction
from series_ops import FPS, make_seeds, make_atomic_ops, op_Fix, fps_add
from detectors import analyze_series, detect_product_form

N_WORK = 36
N_EVAL = 30

def op_family(op_name: str) -> str:
    if op_name in ("J", "J2"):
        return "J"
    if op_name in ("J12", "J13"):
        return "J_frac"
    if op_name == "D":
        return "D"
    if op_name == "Mx":
        return "Mx"
    if op_name == "H":
        return "H"
    if op_name.startswith("S_"):
        return "S_a"
    if op_name.startswith("Jq_"):
        return "Jq"
    if op_name == "Fix":
        return "Fix"
    return op_name

def seed_family(seed_name: str) -> str:
    if seed_name in ("1", "x", "geom"):
        return "alg_seed"
    if seed_name == "log1p":
        return "log_seed"
    return "fractal_seed"

def main():
    t0 = time.time()
    seeds = make_seeds(N_WORK)
    ops = make_atomic_ops()

    # Registry: key = (beta, coeffs[:N_EVAL]) -> metadata
    registry = {}
    collapses = []  # (deep_word, deep_cost, short_word, short_cost, key)

    def register(word: str, depth: int, cost: int, ingredients: frozenset, seed_name: str, fps: FPS):
        if fps is None or fps.is_zero():
            return False
        key = (fps.beta, fps.coeffs[:N_EVAL])
        if key in registry:
            rec = registry[key]
            # Record notable collapse if a strictly deeper word with different structure hits an existing series
            if cost >= rec["cost"] + 2 and len(collapses) < 500:
                collapses.append((word, cost, rec["word"], rec["cost"]))
            if cost < rec["cost"]:
                rec["word"] = word
                rec["depth"] = depth
                rec["cost"] = cost
                rec["ingredients"] = ingredients
                rec["seed"] = seed_name
            return False
        registry[key] = {
            "word": word,
            "depth": depth,
            "cost": cost,
            "ingredients": ingredients,
            "seed": seed_name,
            "fps": fps,
        }
        return True

    # --- Depth 0: Seeds ---
    frontier_0 = []
    for sname, sfps in seeds.items():
        if register(sname, 0, 1, frozenset([seed_family(sname)]), sname, sfps):
            frontier_0.append((sname, 0, 1, frozenset([seed_family(sname)]), sname, sfps))

    # --- Depth 1: All 14 atomic ops on all 8 seeds ---
    frontier_1 = []
    for word, depth, cost, ing, sname, sfps in frontier_0:
        for oname, ofn in ops.items():
            out = ofn(sfps)
            if out is None or out.is_zero():
                continue
            nw = f"{oname}({word})"
            ning = ing | {op_family(oname)}
            if register(nw, 1, cost + 1, ning, sname, out):
                frontier_1.append((nw, 1, cost + 1, ning, sname, out))

    # --- Depth 2: Representative atomic ops on depth 1 ---
    d2_ops = ["J", "J2", "J12", "J13", "D", "Mx", "H", "S_1/2", "S_1/3", "S_2", "Jq_1/2", "Jq_1/3"]
    frontier_2 = []
    for word, depth, cost, ing, sname, sfps in frontier_1:
        for oname in d2_ops:
            out = ops[oname](sfps)
            if out is None or out.is_zero():
                continue
            nw = f"{oname}({word})"
            ning = ing | {op_family(oname)}
            if register(nw, 2, cost + 1, ning, sname, out):
                frontier_2.append((nw, 2, cost + 1, ning, sname, out))

    # --- Depth 3: Focused atomic ops on depth 2 (sample all beta=0 & selected beta>0, cap to keep runtime < 90s) ---
    d3_ops = ["J", "J12", "H", "S_1/2", "Jq_1/2"]
    frontier_3 = []
    # Prioritize non-fractal + fractal mix (take first 250 from frontier_2 evenly across seeds)
    by_seed = defaultdict(list)
    for item in frontier_2:
        by_seed[item[4]].append(item)
    d2_selected = []
    for sname in seeds:
        d2_selected.extend(by_seed[sname][:30])
    for word, depth, cost, ing, sname, sfps in d2_selected:
        for oname in d3_ops:
            out = ops[oname](sfps)
            if out is None or out.is_zero():
                continue
            nw = f"{oname}({word})"
            ning = ing | {op_family(oname)}
            if register(nw, 3, cost + 1, ning, sname, out):
                frontier_3.append((nw, 3, cost + 1, ning, sname, out))

    # --- Single-Fix Layer: Fix(seed; A) for 1-op and 2-op order-raising operators A ---
    fix_inner = [
        ("J", ops["J"], 1, {"J"}),
        ("J2", ops["J2"], 1, {"J"}),
        ("Mx", ops["Mx"], 1, {"Mx"}),
        ("Jq_1/2", ops["Jq_1/2"], 1, {"Jq"}),
        ("Jq_1/3", ops["Jq_1/3"], 1, {"Jq"}),
        ("J∘S_1/2", lambda g: ops["J"](ops["S_1/2"](g)), 2, {"J", "S_a"}),
        ("J∘S_1/3", lambda g: ops["J"](ops["S_1/3"](g)), 2, {"J", "S_a"}),
        ("J∘S_2/3", lambda g: ops["J"](ops["S_2/3"](g)), 2, {"J", "S_a"}),
        ("J∘S_2", lambda g: ops["J"](ops["S_2"](g)), 2, {"J", "S_a"}),
        ("J2∘S_1/2", lambda g: ops["J2"](ops["S_1/2"](g)), 2, {"J", "S_a"}),
        ("J2∘S_1/3", lambda g: ops["J2"](ops["S_1/3"](g)), 2, {"J", "S_a"}),
        ("Jq_1/2∘S_1/2", lambda g: ops["Jq_1/2"](ops["S_1/2"](g)), 2, {"Jq", "S_a"}),
        ("Jq_1/3∘S_1/3", lambda g: ops["Jq_1/3"](ops["S_1/3"](g)), 2, {"Jq", "S_a"}),
        ("Jq_1/2∘S_1/2^2", lambda g: ops["Jq_1/2"](ops["S_1/2"](ops["S_1/2"](g))), 3, {"Jq", "S_a"}),
        ("Jq_1/3∘S_1/3^2", lambda g: ops["Jq_1/3"](ops["S_1/3"](ops["S_1/3"](g))), 3, {"Jq", "S_a"}),
        ("Mx∘S_1/2", lambda g: ops["Mx"](ops["S_1/2"](g)), 2, {"Mx", "S_a"}),
        ("Mx∘S_1/3", lambda g: ops["Mx"](ops["S_1/3"](g)), 2, {"Mx", "S_a"}),
        ("H∘J", lambda g: ops["H"](ops["J"](g)), 2, {"H", "J"}),
        ("J+J∘S_1/2", lambda g: fps_add(ops["J"](g), ops["J"](ops["S_1/2"](g))), 3, {"J", "S_a"}),
        ("J+J∘S_1/3", lambda g: fps_add(ops["J"](g), ops["J"](ops["S_1/3"](g))), 3, {"J", "S_a"}),
        ("J+Jq_1/2", lambda g: fps_add(ops["J"](g), ops["Jq_1/2"](g)), 3, {"J", "Jq"}),
    ]

    fix_frontier = []
    for sname, sfps in seeds.items():
        for aname, afn, acost, aing in fix_inner:
            out = op_Fix(sfps, afn)
            if out is None or out.is_zero():
                continue
            nw = f"Fix({sname}; {aname})"
            depth = 1 + acost
            cost = 2 + acost
            ning = frozenset([seed_family(sname), "Fix"]) | aing
            if register(nw, depth, cost, ning, sname, out):
                fix_frontier.append((nw, depth, cost, ning, sname, out))

    # --- Post-Fix atomic ops (1 layer after Fix on key seeds) ---
    post_ops = ["J", "D", "H", "J12", "Jq_1/2"]
    for word, depth, cost, ing, sname, sfps in fix_frontier:
        if sname in ("1", "x", "geom", "log1p"):
            for oname in post_ops:
                out = ops[oname](sfps)
                if out is None or out.is_zero():
                    continue
                nw = f"{oname}({word})"
                ning = ing | {op_family(oname)}
                register(nw, depth + 1, cost + 1, ning, sname, out)

    # --- Nested Fix inside Fix: Fix(Fix(seed; A); B) ---
    nested_inner = [
        ("J", ops["J"], 1, {"J"}),
        ("J2", ops["J2"], 1, {"J"}),
        ("Mx", ops["Mx"], 1, {"Mx"}),
        ("Jq_1/2", ops["Jq_1/2"], 1, {"Jq"}),
        ("Jq_1/3", ops["Jq_1/3"], 1, {"Jq"}),
        ("J∘S_1/2", lambda g: ops["J"](ops["S_1/2"](g)), 2, {"J", "S_a"}),
        ("J∘S_1/3", lambda g: ops["J"](ops["S_1/3"](g)), 2, {"J", "S_a"}),
    ]
    nested_seeds = ["1", "x", "geom", "log1p", "cantor_egf", "takagi_egf"]
    for sname in nested_seeds:
        sfps = seeds[sname]
        for a_name, a_fn, a_cost, a_ing in nested_inner:
            mid = op_Fix(sfps, a_fn)
            if mid is None or mid.is_zero():
                continue
            for b_name, b_fn, b_cost, b_ing in nested_inner:
                out = op_Fix(mid, b_fn)
                if out is None or out.is_zero():
                    continue
                nw = f"Fix(Fix({sname}; {a_name}); {b_name})"
                depth = 2 + a_cost + b_cost
                cost = 3 + a_cost + b_cost
                ning = frozenset([seed_family(sname), "Fix"]) | a_ing | b_ing
                register(nw, depth, cost, ning, sname, out)

    t_enum = time.time() - t0
    print(f"Enumeration complete in {t_enum:.2f}s: {len(registry)} unique series, {len(collapses)} duplicate collapses logged.", flush=True)

    # --- Run Structure Detectors on all unique series ---
    t1 = time.time()
    results = []
    class_counts = Counter()
    depth_class = defaultdict(Counter)
    ing_class = defaultdict(Counter)
    pair_class = defaultdict(Counter)
    known_hits = []
    irreducibles = []

    for idx, (key, rec) in enumerate(registry.items()):
        det = analyze_series(rec["fps"], N_EVAL)
        # Secondary product check if c[0] == 1 and primary class wasn't product_form
        prod_tag = None
        if rec["fps"].coeffs[0] == 1 and det["class"] != "product_form":
            pt = detect_product_form(rec["fps"].coeffs[:N_EVAL])
            if pt is not None:
                prod_tag = pt["witness"]
        cls = det["class"]
        wsize = det["witness_size"]
        gain = rec["cost"] - wsize
        entry = {
            "word": rec["word"],
            "depth": rec["depth"],
            "cost": rec["cost"],
            "beta": str(rec["fps"].beta),
            "seed": rec["seed"],
            "ingredients": sorted(rec["ingredients"]),
            "class": cls,
            "known": det["known"],
            "witness_size": wsize,
            "shortcut_gain": gain,
            "witness": det["witness"],
            "product_tag": prod_tag,
            "first6": [str(x) for x in rec["fps"].coeffs[:6]],
        }
        results.append(entry)
        class_counts[cls] += 1
        depth_class[rec["depth"]][cls] += 1
        for ig in rec["ingredients"]:
            ing_class[ig][cls] += 1
        op_ings = sorted([ig for ig in rec["ingredients"] if not ig.endswith("_seed")])
        for i in range(len(op_ings)):
            for j in range(i, len(op_ings)):
                pair_class[(op_ings[i], op_ings[j])][cls] += 1
        if det["known"] is not None:
            known_hits.append(entry)
        if cls == "irreducible":
            irreducibles.append(entry)
        if (idx + 1) % 500 == 0:
            print(f"  Analyzed {idx + 1}/{len(registry)} ({time.time() - t1:.1f}s)...", flush=True)

    # Save emergence_results.jsonl
    out_path = "/workspace/research/emergence-engine/emergence_results.jsonl"
    with open(out_path, "w") as f:
        for r in results:
            f.write(json.dumps(r) + "\n")

    print(f"Detection complete in {time.time() - t1:.2f}s. Saved {len(results)} records to {out_path}.", flush=True)
    print("\n=== CLASS COUNTS ===")
    for k, v in class_counts.most_common():
        print(f"  {k:18s}: {v}")

    print("\n=== DEPTH x CLASS ===")
    for d in sorted(depth_class):
        print(f"  depth {d}: {dict(depth_class[d])}")

    print("\n=== TOP SHORTCUT COLLAPSES (highest shortcut_gain, non-polynomial) ===")
    non_poly = [r for r in results if r["class"] not in ("polynomial", "irreducible")]
    non_poly.sort(key=lambda r: (r["shortcut_gain"], r["cost"]), reverse=True)
    for r in non_poly[:25]:
        print(f"  gain={r['shortcut_gain']:+2d} cost={r['cost']} | {r['word']:42s} -> {r['class']:16s} | known={r['known']} | {r['witness']}")

    print("\n=== KNOWN SEQUENCE MATCHES (depth >= 2) ===")
    kh = [r for r in known_hits if r["depth"] >= 1]
    kh.sort(key=lambda r: r["cost"], reverse=True)
    for r in kh[:25]:
        print(f"  cost={r['cost']} | {r['word']:42s} -> known={r['known']:18s} | class={r['class']}")

    print("\n=== INGREDIENT -> CLASS ===")
    for ig in sorted(ing_class):
        print(f"  {ig:14s}: {dict(ing_class[ig])}")

    print("\n=== IRREDUCIBLE SAMPLE (non-fractal seeds first, then fractal seeds) ===")
    irr_non_frac = [r for r in irreducibles if "fractal_seed" not in r["ingredients"]]
    irr_frac = [r for r in irreducibles if "fractal_seed" in r["ingredients"]]
    print(f"  Total irreducibles: {len(irreducibles)} (non-fractal seeds: {len(irr_non_frac)}, fractal seeds: {len(irr_frac)})")
    for r in irr_non_frac[:20]:
        print(f"  [non-frac] cost={r['cost']} | {r['word']:45s} | first6={r['first6']}")
    for r in irr_frac[:10]:
        print(f"  [fractal ] cost={r['cost']} | {r['word']:45s} | first6={r['first6']}")

    print("\n=== ALGEBRAIC WORD COLLAPSES (deeper word == shorter word) ===")
    for dw, dc, sw, sc in collapses[:20]:
        print(f"  {dw} (cost {dc}) == {sw} (cost {sc})")

if __name__ == "__main__":
    main()
