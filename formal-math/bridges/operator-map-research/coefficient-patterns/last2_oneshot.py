#!/usr/bin/env python3
"""One-shot D^2 elimination (elim_right_D2) for the final 2 open words:
  - Fix(Fix(cantor_egf; Jq_1/2); J2)
  - Fix(Fix(takagi_egf; Jq_1/3); J2)
Avoids the 27x degree blowup of calling elim_right_D twice!
"""
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe
import last6_solver as ls

OUT = "/workspace/research/coefficient-patterns"

WORDS_2 = [
    "Fix(Fix(cantor_egf; Jq_1/2); J2)",
    "Fix(Fix(takagi_egf; Jq_1/3); J2)",
]


def elim_right_D2(L: oe.OreOp, R: oe.ExpRat):
    """Find minimal Q = sum_{m=0}^M q_m(x, E) D^m such that Q * L = L_tilde * D^2
    (eliminating both i=0 and i=1 terms simultaneously in ONE shot!)."""
    scales01 = sorted({a for (i, a) in L.terms if i <= 1})
    cols = [(0, a) for a in scales01] + [(1, a) for a in scales01]
    E_sym = sp.Symbol("E")
    br = oe.base_exp_rate(L.rates() | R.rates())

    L_list = [L]
    R_list = [R]
    rows = [[L.terms.get((i, a), oe.ExpRat.zero()).to_sympy(E_sym, br) for (i, a) in cols]]

    for m in range(1, len(cols) + 2):
        L_list.append(L_list[-1].left_mul_D())
        R_list.append(R_list[-1].deriv())
        rows.append([L_list[-1].terms.get((i, a), oe.ExpRat.zero()).to_sympy(E_sym, br) for (i, a) in cols])
        if len(rows) >= 3:
            nv = ls.modular_left_nullvector(rows, E_sym)
            if nv is not None:
                QL = oe.OreOp()
                QR = oe.ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = oe.ExpRat.from_sympy(qk, E_sym, br)
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                assert all(i >= 2 for (i, _) in QL.terms), f"elim_right_D2 failed: {list(QL.terms.keys())}"
                L_tilde = oe.OreOp({(i - 2, a): c for (i, a), c in QL.terms.items()})
                return L_tilde, QR
    raise RuntimeError("elim_right_D2 did not find nullvector")


def solve_one(word):
    oe.left_nullvector_sympy = ls.modular_left_nullvector
    oe.elim_right_one_minus_Sq = ls.elim_right_one_minus_Sq_mixed
    t0 = time.monotonic()
    seed, ops = oe.parse_word(word)
    L, R, is_ogf, beta = oe.seed_eq(seed)
    assert len(ops) == 2 and ops[1] == "Fix:J2" and not is_ogf and beta == 0
    # Step 1: Fix:Jq_*
    L1, R1, is_ogf, beta = oe.apply_step(L, R, is_ogf, beta, ops[0])
    print(f"[{word}] Step 1 done in {time.monotonic()-t0:.2f}s (L1 terms={len(L1.terms)}, scales={len({a for _,a in L1.terms})})", flush=True)
    # Step 2: One-shot Fix:J2 via elim_right_D2
    L2, R2 = elim_right_D2(L1, R1)
    M = oe.OreOp({(2, Fraction(1)): oe.ExpRat.const(1), (0, Fraction(1)): oe.ExpRat.const(-1)})
    Lf = L2.compose(M)
    Rf = R2
    print(f"[{word}] Step 2 (elim_right_D2) done in {time.monotonic()-t0:.2f}s (Lf terms={len(Lf.terms)})", flush=True)

    # Convert (Lf, Rf) to normalized equation dict (same logic as oe.predict_equation)
    from math import gcd, lcm
    all_exprs = []
    for er in Lf.terms.values():
        all_exprs.extend(er.terms.values())
    all_exprs.extend(Rf.terms.values())
    common_den = sp.Integer(1)
    for e in all_exprs:
        _, d = sp.fraction(sp.together(e))
        common_den = sp.lcm(common_den, d)
    raw_terms = []
    for (i, a), er in Lf.terms.items():
        for rt, e in er.terms.items():
            poly = sp.Poly(sp.expand(sp.cancel(e * common_den)), oe.x)
            for (k,), coeff in poly.terms():
                c = Fraction(int(coeff.p), int(coeff.q))
                if c != 0:
                    raw_terms.append(dict(side="lhs", deriv=i, scale=str(a), exp_rate=str(rt), x_power=k, coeff=c))
    for rt, e in Rf.terms.items():
        poly = sp.Poly(sp.expand(sp.cancel(-e * common_den)), oe.x)
        for (k,), coeff in poly.terms():
            c = Fraction(int(coeff.p), int(coeff.q))
            if c != 0:
                raw_terms.append(dict(side="rhs", exp_rate=str(rt), x_power=k, coeff=c))
    den = 1
    for t in raw_terms:
        den = lcm(den, t["coeff"].denominator)
    ints = [int(t["coeff"] * den) for t in raw_terms]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    lhs_terms = [t for t in raw_terms if t["side"] == "lhs"]
    lead = max(lhs_terms, key=lambda t: (t["deriv"], Fraction(t["scale"]), Fraction(t["exp_rate"]), t["x_power"]))
    sign = -1 if lead["coeff"] < 0 else 1
    sc_fac = Fraction(den * sign, g)
    final_terms = []
    for t in raw_terms:
        nt = dict(t)
        c = t["coeff"] * sc_fac
        assert c.denominator == 1
        nt["coeff"] = str(c.numerator)
        final_terms.append(nt)
    r = max(t["deriv"] for t in final_terms if t["side"] == "lhs")
    scales = sorted({Fraction(t["scale"]) for t in final_terms if t["side"] == "lhs"}, reverse=True)
    lhs = [t for t in final_terms if t["side"] == "lhs"]
    rhs = [t for t in final_terms if t["side"] == "rhs"]
    n_sc = len(scales)
    n_el = len(set(t["exp_rate"] for t in lhs))
    n_er = len(set(t["exp_rate"] for t in rhs))
    dx = max(t["x_power"] for t in final_terms)
    grid_cols = (r + 1) * n_sc * n_el * (dx + 1) + (n_er * (dx + 1) if rhs else 0)
    return dict(
        word=word, seed=seed, prep=[], r=r, dx=dx,
        scales=[str(s) for s in scales],
        cols=len(final_terms), terms=final_terms,
        grid_cols=grid_cols, n_nonzero_lhs=len(lhs), n_nonzero_rhs=len(rhs),
        n_scales=n_sc, n_exp_lhs=n_el, n_exp_rhs=n_er,
        predict_s=round(time.monotonic() - t0, 3),
        method="modular_crt_cramer+oneshot_elim_right_D2",
    )


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=2) as ex:
        futs = {ex.submit(solve_one, w): w for w in WORDS_2}
        for fut in as_completed(futs):
            w = futs[fut]
            eq = fut.result()
            with open(f"{OUT}/last6_predicted.jsonl", "a") as outf:
                outf.write(json.dumps(eq, ensure_ascii=False) + "\n")
                outf.flush()
            print(f"SOLVED {w} in {eq['predict_s']}s | r={eq['r']} dx={eq['dx']} sc={eq['n_scales']} nz={len(eq['terms'])} grid={eq['grid_cols']}", flush=True)
