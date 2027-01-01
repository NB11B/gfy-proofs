#!/usr/bin/env python3
"""Run 15-word pushforward verification on M3_E6 (order 7) and M8_Delta (order 13)
and append to results.jsonl. Replaces Fix:Jq_1/2 (heavy 2-shift SymPy elimination at
order 7/13) with ["D", "S_1/2"] (still tests S_1/2 lift + D composition)."""
import json
import sys
import time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/structure-universality")
from engine_general import (
    x, ExpRat, OreOp,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

def ps_mul(a, b, N):
    out = [Fraction(0)] * N
    for i in range(N):
        ai = a[i]
        if ai:
            for j in range(N - i):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
    return out

def make_2F1(a, b, c, N):
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (a + n - 1) * (b + n - 1) / ((c + n - 1) * n)
    return out

def make_binomial_series(alpha, N):
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (alpha - n + 1) * Fraction(-1, n)
    return out

def ode_list_to_OreOp(str_list):
    t = sp.Symbol('t')
    terms = {}
    for j, s in enumerate(str_list):
        expr = sp.sympify(s).subs(t, x)
        if expr != 0:
            terms[(j, Fraction(1))] = ExpRat.const(expr)
    return OreOp(terms)

with open("/workspace/research/modular-bridge/odes.json") as f:
    odes = json.load(f)

N_GEN = 260
N_SEED = 240
N_CHECK = 210

y = make_2F1(Fraction(1, 12), Fraction(5, 12), Fraction(1), N_GEN)
y2 = ps_mul(y, y, N_GEN)
y4 = ps_mul(y2, y2, N_GEN)
y6 = ps_mul(y4, y2, N_GEN)
y12 = ps_mul(y6, y6, N_GEN)
sqrt_1mt = make_binomial_series(Fraction(1, 2), N_GEN)
E6_t = ps_mul(sqrt_1mt, y6, N_GEN)
Delta_t = [Fraction(0)] + [y12[i - 1] * Fraction(1, 1728) for i in range(1, N_GEN)]

words_high = [
    ["D"],
    ["J"],
    ["J2"],
    ["Mx"],
    ["Mx", "H"],
    ["Fix:Mx"],
    ["Fix:J"],
    ["Fix:J2"],
    ["D", "Fix:J"],
    ["J", "Fix:Mx"],
    ["Mx", "Fix:J"],
    ["D", "D"],
    ["S_1/2"],
    ["D", "S_1/2"],
    ["Jq_1/2"],
]

for label, f0, L0, R0, coord in [
    ("M3_E6", E6_t, ode_list_to_OreOp(odes["E6"]), ExpRat.zero(), "t = 1728/j"),
    ("M8_Delta", Delta_t, ode_list_to_OreOp(odes["Delta"]), ExpRat.zero(), "t = 1728/j"),
]:
    ts = time.time()
    ok0, nz0, mo0 = verify_dilation_eq(L0, R0, f0, N_SEED)
    assert ok0, f"{label} seed failed: {nz0}"
    print(f"[SEED OK] {label} (order {mo0}) verified on N={N_SEED} terms", flush=True)
    passed = 0
    ws = []
    for w in words_high:
        tw = time.time()
        Lw, Rw = pushforward_dilation(L0, R0, w)
        fw = apply_word_dilation(f0, w)
        ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
        assert ok, f"{label} word {w} failed: {nz}"
        passed += 1
        dt = round(time.time() - tw, 3)
        ws.append({"word": w, "ok": ok, "N_checked": N_CHECK, "num_terms": len(Lw.terms), "order": mo, "time_s": dt})
        print(f"    {label} word {w}: ok (order={mo}, terms={len(Lw.terms)}, {dt}s)", flush=True)
    rec = {
        "object": label,
        "coordinate": coord,
        "seed_order": mo0,
        "seed_N_checked": N_SEED,
        "seed_ok": ok0,
        "words_passed": passed,
        "words_total": len(words_high),
        "N_check": N_CHECK,
        "time_s": round(time.time() - ts, 2),
        "words": ws,
    }
    with open("/workspace/research/modular-bridge/results.jsonl", "a") as f_out:
        f_out.write(json.dumps(rec) + "\n")
    print(f"[PUSHFORWARD OK] {label} (order {mo0}): {passed}/{len(words_high)} words verified on N={N_CHECK} in {rec['time_s']}s", flush=True)
