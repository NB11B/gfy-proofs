#!/usr/bin/env python3
"""Profile where each of the 6 remaining words spends time (matrix dims, deg_x, deg_E)."""
import sys, time
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe
import solve_remaining_27 as s27

WORDS = [
    "Fix(Fix(cantor_egf; J2); Jq_1/2)",
    "Fix(Fix(cantor_egf; Jq_1/2); J2)",
    "Fix(Fix(takagi_egf; J2); Jq_1/3)",
    "Fix(Fix(takagi_egf; Jq_1/3); J2)",
    "Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)",
    "Fix(cantor_ogf; J+Jq_1/2)",
]

orig_nv = s27.fast_left_nullvector

def logged_nv(rows, E_sym):
    t0 = time.monotonic()
    nr, nc = len(rows), len(rows[0])
    # Quick degree estimate on first and last row
    dx = 0
    dE = 0
    for r in (rows[0], rows[-1]):
        for v in r:
            n, d = sp.fraction(sp.together(v))
            for poly in (n, d):
                if poly.has(oe.x):
                    dx = max(dx, sp.Poly(poly, oe.x).degree())
                if poly.has(E_sym):
                    dE = max(dE, sp.Poly(poly, E_sym).degree())
    print(f"    nullspace call: {nr}x{nc}, sample deg_x<={dx}, deg_E<={dE}", flush=True)
    if nr >= nc + 1 and (nr >= 4 and (dE >= 4 or dx >= 4)):
        print(f"    -> STOPPING BEFORE HEAVY CALL (this is the bottleneck!)", flush=True)
        raise StopIteration(f"bottleneck {nr}x{nc} dx={dx} dE={dE}")
    res = orig_nv(rows, E_sym)
    print(f"       -> {'FOUND' if res is not None else 'none'} in {time.monotonic()-t0:.2f}s", flush=True)
    return res

oe.left_nullvector_sympy = logged_nv

for w in WORDS:
    print(f"\nWORD: {w}", flush=True)
    try:
        seed, ops = oe.parse_word(w)
        L, R, is_ogf, beta = oe.seed_eq(seed)
        for idx, op in enumerate(ops):
            print(f"  step {idx+1}: {op} (L terms={len(L.terms)}, scales={len({a for _,a in L.terms})})", flush=True)
            L, R, is_ogf, beta = oe.apply_step(L, R, is_ogf, beta, op)
        print(f"  FINISHED! L terms={len(L.terms)}", flush=True)
    except StopIteration as st:
        print(f"  Hit {st}", flush=True)
    except Exception as ex:
        print(f"  ERR: {ex}", flush=True)
