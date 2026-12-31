#!/usr/bin/env python3
"""Run higher-level detectors and transform bridges on all 1,697 irreducibles from emergence_results.jsonl.
Saves bridges_results.jsonl incrementally and prints exact gap -> bridge closure tables."""
import json
import os
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add
from bridge_detectors import analyze_with_bridges

N_WORK = 36
N_EVAL = 30

# Build exact word evaluator matching run_engine.py's naming syntax
_SEEDS = make_seeds(N_WORK)
_OPS = make_atomic_ops()
_FIX_INNER = {
    "J": _OPS["J"],
    "J2": _OPS["J2"],
    "Mx": _OPS["Mx"],
    "Jq_1/2": _OPS["Jq_1/2"],
    "Jq_1/3": _OPS["Jq_1/3"],
    "J∘S_1/2": lambda g: _OPS["J"](_OPS["S_1/2"](g)),
    "J∘S_1/3": lambda g: _OPS["J"](_OPS["S_1/3"](g)),
    "J∘S_2/3": lambda g: _OPS["J"](_OPS["S_2/3"](g)),
    "J∘S_2": lambda g: _OPS["J"](_OPS["S_2"](g)),
    "J2∘S_1/2": lambda g: _OPS["J2"](_OPS["S_1/2"](g)),
    "J2∘S_1/3": lambda g: _OPS["J2"](_OPS["S_1/3"](g)),
    "Jq_1/2∘S_1/2": lambda g: _OPS["Jq_1/2"](_OPS["S_1/2"](g)),
    "Jq_1/3∘S_1/3": lambda g: _OPS["Jq_1/3"](_OPS["S_1/3"](g)),
    "Jq_1/2∘S_1/2^2": lambda g: _OPS["Jq_1/2"](_OPS["S_1/2"](_OPS["S_1/2"](g))),
    "Jq_1/3∘S_1/3^2": lambda g: _OPS["Jq_1/3"](_OPS["S_1/3"](_OPS["S_1/3"](g))),
    "Mx∘S_1/2": lambda g: _OPS["Mx"](_OPS["S_1/2"](g)),
    "Mx∘S_1/3": lambda g: _OPS["Mx"](_OPS["S_1/3"](g)),
    "H∘J": lambda g: _OPS["H"](_OPS["J"](g)),
    "J+J∘S_1/2": lambda g: fps_add(_OPS["J"](g), _OPS["J"](_OPS["S_1/2"](g))),
    "J+J∘S_1/3": lambda g: fps_add(_OPS["J"](g), _OPS["J"](_OPS["S_1/3"](g))),
    "J+Jq_1/2": lambda g: fps_add(_OPS["J"](g), _OPS["Jq_1/2"](g)),
}

def eval_word(w: str):
    if w in _SEEDS:
        return _SEEDS[w]
    if w.startswith("Fix(") and w.endswith(")"):
        inner = w[4:-1]
        # Split on top-level "; "
        depth = 0
        split_idx = -1
        for i, ch in enumerate(inner):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ";" and depth == 0:
                split_idx = i
                break
        seed_part = inner[:split_idx].strip()
        op_part = inner[split_idx + 1:].strip()
        return op_Fix(eval_word(seed_part), _FIX_INNER[op_part])
    # Atomic op: NAME(arg)
    lp = w.index("(")
    op_name = w[:lp]
    arg = w[lp + 1:-1]
    return _OPS[op_name](eval_word(arg))

def classify_gap(rec: dict) -> str:
    ings = set(rec["ingredients"])
    w = rec["word"]
    if "fractal_seed" in ings:
        return "G1_fractal"
    # G3: mixed bases (both 1/2 and 1/3, or 2 and 3, or 2/3 with 1/2 or 1/3)
    has_2 = any(tok in w for tok in ("1/2", "S_2(", "S_2)", "S_2;", "2/3"))
    has_3 = any(tok in w for tok in ("1/3", "S_3(", "S_3)", "S_3;", "2/3"))
    if has_2 and has_3:
        return "G3_multi_base"
    # G2: J / J_frac / H combined with Jq
    if "Jq" in ings and ({"J", "J_frac", "H"} & ings):
        return "G2_J_plus_Jq"
    return "G4_other_non_fractal"

def process_one(rec: dict) -> dict:
    fps = eval_word(rec["word"])
    res = analyze_with_bridges(fps, N_EVAL)
    gap = classify_gap(rec)
    return {
        "word": rec["word"],
        "depth": rec["depth"],
        "cost": rec["cost"],
        "seed": rec["seed"],
        "ingredients": rec["ingredients"],
        "gap": gap,
        "bridge_type": res["bridge_type"],
        "transform": res["transform"],
        "new_class": res["class"],
        "witness_size": res["witness_size"],
        "witness": res["witness"],
        "first6": rec["first6"],
    }

def main():
    t0 = time.time()
    in_path = "/workspace/research/emergence-engine/emergence_results.jsonl"
    out_path = "/workspace/research/emergence-engine/bridges_results.jsonl"
    irreds = []
    with open(in_path) as f:
        for line in f:
            r = json.loads(line)
            if r["class"] == "irreducible":
                irreds.append(r)

    ncpu = min(os.cpu_count() or 4, 8)
    print(f"Loaded {len(irreds)} irreducibles. Running bridge detectors across {ncpu} workers...", flush=True)

    results = []
    with ProcessPoolExecutor(max_workers=ncpu) as ex:
        futs = [ex.submit(process_one, r) for r in irreds]
        for i, fut in enumerate(as_completed(futs), 1):
            results.append(fut.result())
            if i % 200 == 0 or i == len(irreds):
                print(f"  Bridged {i}/{len(irreds)} ({time.time() - t0:.1f}s)...", flush=True)

    # Sort deterministically by (gap, cost, word)
    results.sort(key=lambda r: (r["gap"], r["cost"], r["word"]))
    with open(out_path, "w") as f:
        for r in results:
            f.write(json.dumps(r) + "\n")

    print(f"Done in {time.time() - t0:.1f}s. Saved {len(results)} records to {out_path}.", flush=True)

    # Print Gap -> Bridge Summary
    gap_tot = Counter()
    gap_closed = Counter()
    gap_by_class = defaultdict(Counter)
    gap_by_transform = defaultdict(Counter)
    open_by_gap = defaultdict(list)

    for r in results:
        g = r["gap"]
        gap_tot[g] += 1
        if r["bridge_type"] != "open":
            gap_closed[g] += 1
            key = r["new_class"] if r["bridge_type"] == "direct" else f"T[{r['transform']}]->{r['new_class']}"
            gap_by_class[g][r["new_class"]] += 1
            if r["transform"]:
                gap_by_transform[g][r["transform"]] += 1
        else:
            open_by_gap[g].append(r)

    print("\n=== GAP CLOSURE SUMMARY ===")
    tot_all = sum(gap_tot.values())
    closed_all = sum(gap_closed.values())
    print(f"TOTAL: {closed_all}/{tot_all} closed, {tot_all - closed_all} still open")
    for g in sorted(gap_tot):
        c = gap_closed[g]
        t = gap_tot[g]
        print(f"  {g:22s}: {c:4d}/{t:4d} closed ({t - c:4d} open)")
        print(f"    by new_class: {dict(gap_by_class[g].most_common(8))}")
        if gap_by_transform[g]:
            print(f"    by transform: {dict(gap_by_transform[g].most_common(8))}")

    print("\n=== REPRESENTATIVE OPEN SERIES BY GAP ===")
    for g in sorted(open_by_gap):
        print(f"  {g} ({len(open_by_gap[g])} open):")
        for r in open_by_gap[g][:6]:
            print(f"    cost={r['cost']} | {r['word']}")

if __name__ == "__main__":
    main()
