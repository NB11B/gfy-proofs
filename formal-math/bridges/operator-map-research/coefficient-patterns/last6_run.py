#!/usr/bin/env python3
"""Run Step 2B benchmark + solve all 6 remaining open fractal words in parallel
using modular/CRT Cramer nullspace + mixed (D^m S_q^n) Ore elimination."""
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe
import last6_solver as ls

OUT = "/workspace/research/coefficient-patterns"

WORDS_6 = [
    "Fix(Fix(cantor_egf; J2); Jq_1/2)",
    "Fix(Fix(cantor_egf; Jq_1/2); J2)",
    "Fix(Fix(takagi_egf; J2); Jq_1/3)",
    "Fix(Fix(takagi_egf; Jq_1/3); J2)",
    "Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)",
    "Fix(cantor_ogf; J+Jq_1/2)",
]


def _init_w():
    oe.left_nullvector_sympy = ls.modular_left_nullvector
    oe.elim_right_one_minus_Sq = ls.elim_right_one_minus_Sq_mixed


def _solve_one(word):
    t0 = time.monotonic()
    try:
        eq = oe.predict_equation(word)
        lhs = [t for t in eq["terms"] if t["side"] == "lhs"]
        rhs = [t for t in eq["terms"] if t["side"] == "rhs"]
        r = eq["r"]
        n_sc = len(set(t["scale"] for t in lhs))
        n_el = len(set(t["exp_rate"] for t in lhs))
        n_er = len(set(t["exp_rate"] for t in rhs))
        dx = max(t["x_power"] for t in eq["terms"])
        grid_cols = (r + 1) * n_sc * n_el * (dx + 1) + (n_er * (dx + 1) if rhs else 0)
        eq["dx"] = dx
        eq["grid_cols"] = grid_cols
        eq["n_nonzero_lhs"] = len(lhs)
        eq["n_nonzero_rhs"] = len(rhs)
        eq["n_scales"] = n_sc
        eq["n_exp_lhs"] = n_el
        eq["n_exp_rhs"] = n_er
        eq["predict_s"] = round(time.monotonic() - t0, 3)
        eq["method"] = "modular_crt_cramer+mixed_Dm_Sqn"
        return (word, eq, "ok")
    except Exception as ex:
        return (word, None, f"err:{type(ex).__name__}:{ex}")


def main():
    # First quick Step 2B check on 2 solved neighbors to confirm mixed (D^m S_q^n) speedup
    _init_w()
    print("=== STEP 2B: MIXED (D^m S_q^n) + MODULAR CRT CHECK ===", flush=True)
    for w in ["Fix(cantor_ogf; Jq_1/2)", "Fix(Fix(cantor_egf; J2); Jq_1/3)"]:
        _, eq, st = _solve_one(w)
        assert st == "ok", (w, st)
        print(f"  {w:42s} | time={eq['predict_s']:6.2f}s | r={eq['r']:2d} dx={eq['dx']:2d} sc={eq['n_scales']:2d} nz={len(eq['terms']):5d} grid={eq['grid_cols']:6d}", flush=True)

    # Check already-checkpointed words in last6_predicted.jsonl
    out_path = f"{OUT}/last6_predicted.jsonl"
    done = set()
    if os.path.exists(out_path):
        for l in open(out_path):
            if l.strip():
                done.add(json.loads(l)["word"])
    todo = [w for w in WORDS_6 if w not in done]
    print(f"\n=== SOLVING LAST 6 WORDS ({len(todo)} todo, {len(done)} already done) ===", flush=True)
    t0 = time.monotonic()
    with open(out_path, "a") as outf:
        with ProcessPoolExecutor(max_workers=6, initializer=_init_w) as ex:
            futs = {ex.submit(_solve_one, w): w for w in todo}
            for fut in as_completed(futs):
                w, eq, st = fut.result()
                if eq is not None:
                    outf.write(json.dumps(eq, ensure_ascii=False) + "\n")
                    outf.flush()
                    print(f"  SOLVED {w:42s} | time={eq['predict_s']:7.2f}s | r={eq['r']:2d} dx={eq['dx']:2d} sc={eq['n_scales']:2d} nz={len(eq['terms']):5d} grid={eq['grid_cols']:6d}", flush=True)
                else:
                    print(f"  FAIL   {w:42s} | {st}", flush=True)
    print(f"ALL DONE in {time.monotonic()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
