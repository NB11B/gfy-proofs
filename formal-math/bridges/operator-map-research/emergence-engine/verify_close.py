#!/usr/bin/env python3
"""Independent re-verification of dd_close_equations.jsonl.

Independent of dd_close.py and of save_close_equations.py:
  * series rebuilt from series_ops.make_seeds with the plain op_* functions and op_Fix;
  * columns built directly in exact Fraction arithmetic;
  * residual  sum_j coeff_j * column_j[n]  checked to be exactly 0 for every n < N,
    with N - (cols + 4) >= 20 held-out coefficients;
  * the relation must be nontrivial and must involve at least two distinct scales.
Also checks that the plain-op series agrees with dd_close.fast_op_Fix (diagnostic only).
"""
import json
import sys
from fractions import Fraction
from math import factorial
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "/workspace/research/emergence-engine")
from series_ops import (make_seeds, op_Fix, fps_add, op_J, op_J2, op_J12, op_J13, op_D,
                        op_Mx, op_H, op_Sa, op_Jq, FPS)

BASE = "/workspace/research/emergence-engine"
N = 260
NW = N + 16
SEEDS = None


def init():
    global SEEDS
    SEEDS = make_seeds(NW)


def S(a):
    return lambda g: op_Sa(g, Fraction(a))


FIX = {
    "J": op_J, "J2": op_J2, "Mx": op_Mx,
    "Jq_1/2": lambda g: op_Jq(g, Fraction(1, 2)),
    "Jq_1/3": lambda g: op_Jq(g, Fraction(1, 3)),
    "J∘S_1/2": lambda g: op_J(S("1/2")(g)),
    "J∘S_1/3": lambda g: op_J(S("1/3")(g)),
    "J∘S_2/3": lambda g: op_J(S("2/3")(g)),
    "J∘S_2": lambda g: op_J(S("2")(g)),
    "J2∘S_1/2": lambda g: op_J2(S("1/2")(g)),
    "J2∘S_1/3": lambda g: op_J2(S("1/3")(g)),
    "Jq_1/2∘S_1/2": lambda g: op_Jq(S("1/2")(g), Fraction(1, 2)),
    "Jq_1/3∘S_1/3": lambda g: op_Jq(S("1/3")(g), Fraction(1, 3)),
    "Jq_1/2∘S_1/2^2": lambda g: op_Jq(S("1/2")(S("1/2")(g)), Fraction(1, 2)),
    "Jq_1/3∘S_1/3^2": lambda g: op_Jq(S("1/3")(S("1/3")(g)), Fraction(1, 3)),
    "Mx∘S_1/2": lambda g: op_Mx(S("1/2")(g)),
    "Mx∘S_1/3": lambda g: op_Mx(S("1/3")(g)),
    "H∘J": lambda g: op_H(op_J(g)),
    "J+J∘S_1/2": lambda g: fps_add(op_J(g), op_J(S("1/2")(g))),
    "J+J∘S_1/3": lambda g: fps_add(op_J(g), op_J(S("1/3")(g))),
    "J+Jq_1/2": lambda g: fps_add(op_J(g), op_Jq(g, Fraction(1, 2))),
}
ATOM = {
    "J": op_J, "J2": op_J2, "J12": op_J12, "J13": op_J13, "D": op_D, "Mx": op_Mx, "H": op_H,
    "S_2": S("2"), "S_1/2": S("1/2"), "S_1/3": S("1/3"), "S_2/3": S("2/3"),
    "Jq_1/2": lambda g: op_Jq(g, Fraction(1, 2)),
    "Jq_1/3": lambda g: op_Jq(g, Fraction(1, 3)),
}


def ev(w):
    if w in SEEDS:
        return SEEDS[w]
    if w.startswith("Fix(") and w.endswith(")"):
        inner = w[4:-1]
        depth, sp = 0, -1
        for i, ch in enumerate(inner):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ";" and depth == 0:
                sp = i
                break
        return op_Fix(ev(inner[:sp].strip()), FIX[inner[sp + 1:].strip()])
    lp = w.index("(")
    return ATOM[w[:lp]](ev(w[lp + 1:-1]))


def F(s):
    return Fraction(s)


def exp_series(rate, n):
    out = [Fraction(1)]
    for k in range(1, n):
        out.append(out[-1] * rate / k)
    return out


def conv(a, b, n):
    out = [Fraction(0)] * n
    for i in range(n):
        if a[i]:
            for j in range(n - i):
                out[i + j] += a[i] * b[j]
    return out


def check(eq):
    w = eq["word"]
    fps = ev(w)
    c = list(fps.coeffs)
    prep = []
    if fps.beta != 0:
        ratio = Fraction(1)
        cc = []
        for n, val in enumerate(c):
            if n > 0:
                ratio = ratio * (fps.beta + n) / n
            cc.append(val * ratio)
        c = cc
        prep.append(f"Gamma_unweight({fps.beta})")
    if "ogf" in eq["seed"]:
        c = [c[n] / factorial(n) for n in range(len(c))]
        prep.append("Borel")

    # diagnostic: agreement with the fast solver used by dd_close
    import dd_close
    dd_close._init_worker(NW, N, SEEDS)
    fast = dd_close.eval_word(w)
    agree = tuple(fast.coeffs) == tuple(fps.coeffs) and fast.beta == fps.beta

    r = eq["r"]
    ds = [c[:N]]
    cur = c[: N + r + 1]
    for _ in range(r):
        cur = [cur[n + 1] * (n + 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])

    resid = [Fraction(0)] * N
    scales_used = set()
    nonzero = 0
    exps = {}
    for t in eq["terms"]:
        coef = F(t["coeff"])
        if coef == 0:
            continue
        nonzero += 1
        rt = F(t["exp_rate"])
        k = t["x_power"]
        if t["side"] == "lhs":
            sc = F(t["scale"])
            scales_used.add(sc)
            base = [ds[t["deriv"]][n] * sc ** n for n in range(N)]
        else:
            base = [Fraction(1)] + [Fraction(0)] * (N - 1)
        if rt != 0:
            if rt not in exps:
                exps[rt] = exp_series(rt, N)
            base = conv(exps[rt], base, N)
        for n in range(k, N):
            resid[n] += coef * base[n - k]
    cols = eq["cols"]
    held = N - (cols + 4)
    zero = all(x == 0 for x in resid)
    first_bad = next((n for n, x in enumerate(resid) if x != 0), None)
    ok = zero and held >= 20 and nonzero > 0 and len(scales_used) >= 2 and cols == len(eq["terms"])
    return {
        "word": w, "group": eq["group"], "ok": ok, "residual_zero_all_N": zero,
        "first_nonzero": first_bad, "N": N, "cols": cols, "held_out": held,
        "nonzero_coeffs": nonzero, "distinct_scales_used": sorted(str(s) for s in scales_used),
        "prep": prep, "prep_matches": prep == eq["prep"], "fast_fix_agrees": agree,
    }


def main():
    eqs = [json.loads(l) for l in open(f"{BASE}/dd_close_equations.jsonl") if l.strip()]
    results = []
    with ProcessPoolExecutor(max_workers=7, initializer=init) as ex:
        futs = [ex.submit(check, e) for e in eqs]
        for fu in as_completed(futs):
            res = fu.result()
            results.append(res)
            print(("PASS" if res["ok"] else "FAIL"), res["group"], res["word"],
                  "held", res["held_out"], "scales", res["distinct_scales_used"],
                  "fast_agrees", res["fast_fix_agrees"], "prep_ok", res["prep_matches"], flush=True)
    n_ok = sum(1 for r in results if r["ok"])
    print(f"SUMMARY {n_ok}/{len(results)} passed", flush=True)
    with open(f"{BASE}/verify_close_results.jsonl", "w") as f:
        for r in sorted(results, key=lambda r: (r["group"], r["word"])):
            f.write(json.dumps(r, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
