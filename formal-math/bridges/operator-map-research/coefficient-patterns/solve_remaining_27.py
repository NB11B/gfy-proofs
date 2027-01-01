#!/usr/bin/env python3
"""Solve the remaining 27 open words using fast DomainMatrix nullspace in ore_engine."""
import json
import signal
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe

OUT = "/workspace/research/coefficient-patterns"
x = oe.x


def fast_left_nullvector(rows, E_sym):
    """Fast exact left nullvector over QQ(x, E) using SymPy DomainMatrix."""
    # Clear common denominator per row first so all entries are in QQ[x, E]
    n_rows = len(rows)
    n_cols = len(rows[0])
    poly_rows = []
    row_cds = []
    has_x = False
    has_E = False
    for row in rows:
        dens = []
        nums = []
        for v in row:
            n, d = sp.fraction(sp.together(v))
            nums.append(n)
            dens.append(d)
        cd = sp.Integer(1)
        for d in dens:
            if d != 1:
                cd = sp.lcm(cd, d)
        prow = []
        for n, d in zip(nums, dens):
            val = sp.expand(n * sp.cancel(cd / d))
            if val.has(x):
                has_x = True
            if val.has(E_sym):
                has_E = True
            prow.append(val)
        row_cds.append(cd)
        poly_rows.append(prow)

    gens = []
    if has_x:
        gens.append(x)
    if has_E:
        gens.append(E_sym)

    if gens:
        ring = sp.QQ.poly_ring(*gens)
        field = ring.get_field()
        # Transpose: we want left nullspace of rows -> right nullspace of rows^T
        dm_cols = [[field.from_sympy(poly_rows[r][c]) for r in range(n_rows)] for c in range(n_cols)]
        dm = DomainMatrix(dm_cols, (n_cols, n_rows), field)
    else:
        dm_cols = [[sp.QQ.from_sympy(poly_rows[r][c]) for r in range(n_rows)] for c in range(n_cols)]
        dm = DomainMatrix(dm_cols, (n_cols, n_rows), sp.QQ)

    ns = dm.nullspace()
    if ns.shape[0] == 0:
        return None
    # First nullvector row
    raw = [ns[0, j].element for j in range(n_rows)]
    if gens:
        # Clear denominators in ring
        dens = [el.denom for el in raw]
        cd = ring.one
        for d in dens:
            cd = ring.lcm(cd, d)
        polys = [el.numer * (cd // el.denom) for el in raw]
        # Divide by gcd
        g = ring.zero
        for p in polys:
            if p != ring.zero:
                g = p if g == ring.zero else ring.gcd(g, p)
        if g != ring.zero:
            polys = [p // g for p in polys]
        vec = [ring.to_sympy(p) for p in polys]
    else:
        vec = [sp.QQ.to_sympy(el) for el in raw]
        # Clear integer denoms
        cd = sp.Integer(1)
        for v in vec:
            cd = sp.lcm(cd, sp.fraction(v)[1])
        vec = [sp.cancel(v * cd) for v in vec]
    # Multiply back per-row denominator scaling cd_r!
    vec = [sp.cancel(v * cd_r) for v, cd_r in zip(vec, row_cds)]
    # Clear any remaining denominators and divide by gcd
    dens = [sp.fraction(sp.together(v))[1] for v in vec]
    cd_all = sp.Integer(1)
    for d in dens:
        if d != 1: cd_all = sp.lcm(cd_all, d)
    vec = [sp.expand(sp.cancel(v * cd_all)) for v in vec]
    g = sp.Integer(0)
    for v in vec:
        if v != 0: g = v if g == 0 else sp.gcd(g, v)
    if g != 0:
        vec = [sp.cancel(v / g) for v in vec]
    return vec


# Monkey-patch ore_engine with fast DomainMatrix nullspace
oe.left_nullvector_sympy = fast_left_nullvector


class WordTimeout(Exception):
    pass

def _alarm(signum, frame):
    raise WordTimeout()


def _worker(item):
    word, timeout_s = item
    t0 = time.monotonic()
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(timeout_s)
    try:
        eq = oe.predict_equation(word)
        signal.alarm(0)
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
        eq["predict_s"] = round(time.monotonic() - t0, 3)
        return (word, eq, "ok")
    except WordTimeout:
        signal.alarm(0)
        return (word, None, f"timeout_{timeout_s}s")
    except Exception as ex:
        signal.alarm(0)
        return (word, None, f"err:{type(ex).__name__}:{ex}")


def main():
    fails = json.load(open(f"{OUT}/open_129_predict_failures.json"))
    words = [w for w, _ in fails]
    print(f"Attempting remaining {len(words)} open words with DomainMatrix nullspace (timeout=90s each)...", flush=True)
    t0 = time.monotonic()
    solved = []
    still_fail = []
    with open(f"{OUT}/open_27_predicted.jsonl", "w") as outf:
        with ProcessPoolExecutor(max_workers=8) as ex:
            futs = {ex.submit(_worker, (w, 90)): w for w in words}
            for i, fut in enumerate(as_completed(futs), 1):
                w, eq, st = fut.result()
                if eq is not None:
                    solved.append(eq)
                    outf.write(json.dumps(eq, ensure_ascii=False) + "\n")
                    outf.flush()
                    print(f"  [{i}/{len(words)}] SOLVED {w} in {eq['predict_s']}s | r={eq['r']} dx={eq['dx']} sc={eq['n_scales']} nz={len(eq['terms'])} grid={eq['grid_cols']}", flush=True)
                else:
                    still_fail.append((w, st))
                    print(f"  [{i}/{len(words)}] FAIL   {w}: {st}", flush=True)
    print(f"\nDONE in {time.monotonic()-t0:.1f}s: solved={len(solved)}/{len(words)}, still_fail={len(still_fail)}", flush=True)
    with open(f"{OUT}/open_27_still_failed.json", "w") as f:
        json.dump(still_fail, f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
