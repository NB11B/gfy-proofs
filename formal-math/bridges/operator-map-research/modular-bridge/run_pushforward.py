#!/usr/bin/env python3
"""Part 2: Run all Hauptmodul-bridged modular & quasimodular objects through the
Family D pushforward engine (engine_general.py), 15 operator words each, N >= 200 exact check."""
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

def ps_deriv(a, N):
    return [a[i + 1] * (i + 1) if i + 1 < len(a) else Fraction(0) for i in range(N)]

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

t0 = time.time()
# Build exact power series of length N_GEN
y = make_2F1(Fraction(1, 12), Fraction(5, 12), Fraction(1), N_GEN)
y2 = ps_mul(y, y, N_GEN)
y4 = ps_mul(y2, y2, N_GEN)
y6 = ps_mul(y4, y2, N_GEN)
y12 = ps_mul(y6, y6, N_GEN)
sqrt_1mt = make_binomial_series(Fraction(1, 2), N_GEN)

E4_t = y4
E6_t = ps_mul(sqrt_1mt, y6, N_GEN)
Delta_t = [Fraction(0)] + [y12[i - 1] * Fraction(1, 1728) for i in range(1, N_GEN)]
yp = ps_deriv(y, N_GEN + 1) if False else ps_deriv(make_2F1(Fraction(1, 12), Fraction(5, 12), Fraction(1), N_GEN + 1), N_GEN)
yyp = ps_mul(y, yp, N_GEN)
tyyp = [Fraction(0)] + [yyp[i - 1] * 12 for i in range(1, N_GEN)]
E2_t = ps_mul(sqrt_1mt, [y2[i] + tyyp[i] for i in range(N_GEN)], N_GEN)
Sigma1_t = [(Fraction(1 if i == 0 else 0) - E2_t[i]) * Fraction(1, 24) for i in range(N_GEN)]

th3_2_lam = make_2F1(Fraction(1, 2), Fraction(1, 2), Fraction(1), N_GEN)
pow_1mlam_16 = make_binomial_series(Fraction(1, 6), N_GEN)
eta2_ps_lam = ps_mul(pow_1mlam_16, th3_2_lam, N_GEN)

print(f"Generated exact series (N={N_GEN}) in {time.time()-t0:.2f}s")

words = [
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
    ["Jq_1/2"],
    ["Fix:Jq_1/2"],
]

seeds = [
    ("M1_y_E4_quarter", y, ode_list_to_OreOp(odes["y_E4_quarter"]), ExpRat.zero(), "t = 1728/j"),
    ("M2_E4", E4_t, ode_list_to_OreOp(odes["E4"]), ExpRat.zero(), "t = 1728/j"),
    ("M4_E2", E2_t, ode_list_to_OreOp(odes["E2"]), ExpRat.zero(), "t = 1728/j"),
    ("M5_Sigma1_inhom", Sigma1_t, ode_list_to_OreOp(odes["E2"]), ExpRat.const(sp.Rational(1, 24)), "t = 1728/j"),
    ("M6_theta3_sq", th3_2_lam, ode_list_to_OreOp(odes["theta3_sq"]), ExpRat.zero(), "lambda = theta2^4/theta3^4"),
    ("M7_eta_sq_ps", eta2_ps_lam, ode_list_to_OreOp(odes["eta_sq_ps"]), ExpRat.zero(), "lambda = theta2^4/theta3^4"),
    ("M3_E6", E6_t, ode_list_to_OreOp(odes["E6"]), ExpRat.zero(), "t = 1728/j"),
    ("M8_Delta", Delta_t, ode_list_to_OreOp(odes["Delta"]), ExpRat.zero(), "t = 1728/j"),
]

# Also verify Sigma1 homogeneous order-4 seed
ok_s1h, nz_s1h, _ = verify_dilation_eq(ode_list_to_OreOp(odes["Sigma1_hom"]), ExpRat.zero(), Sigma1_t, N_SEED)
assert ok_s1h, f"Sigma1_hom seed failed: {nz_s1h}"
print(f"[SEED OK] Sigma1_hom (order 4) verified on N={N_SEED} terms")

open("/workspace/research/modular-bridge/results.jsonl", "w").close()
records = []
total_passed = 0
total_words = 0

for label, f0, L0, R0, coord in seeds:
    ts = time.time()
    ok0, nz0, mo0 = verify_dilation_eq(L0, R0, f0, N_SEED)
    assert ok0, f"{label} seed failed: {nz0}"
    passed = 0
    ws = []
    for w in words:
        tw = time.time()
        Lw, Rw = pushforward_dilation(L0, R0, w)
        fw = apply_word_dilation(f0, w)
        ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
        assert ok, f"{label} word {w} failed: {nz}"
        passed += 1
        if label in ("M3_E6", "M8_Delta"):
            print(f"    {label} word {w}: ok (order={mo}, terms={len(Lw.terms)}, {time.time()-tw:.2f}s)", flush=True)
        ws.append({
            "word": w,
            "ok": ok,
            "N_checked": N_CHECK,
            "num_terms": len(Lw.terms),
            "order": mo,
            "time_s": round(time.time() - tw, 3),
        })
    total_passed += passed
    total_words += len(words)
    rec = {
        "object": label,
        "coordinate": coord,
        "seed_order": mo0,
        "seed_N_checked": N_SEED,
        "seed_ok": ok0,
        "words_passed": passed,
        "words_total": len(words),
        "N_check": N_CHECK,
        "time_s": round(time.time() - ts, 2),
        "words": ws,
    }
    records.append(rec)
    with open("/workspace/research/modular-bridge/results.jsonl", "a") as f_out:
        f_out.write(json.dumps(rec) + "\n")
    print(f"[PUSHFORWARD OK] {label} (order {mo0}, {coord}): {passed}/{len(words)} words verified on N={N_CHECK} in {rec['time_s']}s", flush=True)

pass

print(f"ALL DONE: {total_passed}/{total_words} pushforward words verified on N={N_CHECK} in {time.time()-t0:.2f}s")
