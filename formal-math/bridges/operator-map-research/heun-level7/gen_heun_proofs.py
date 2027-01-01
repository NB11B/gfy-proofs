#!/usr/bin/env python3
"""Generate Heun C' / C11+GMP formal proof input heun_l5_l7.txt covering:
- Gamma_0(5): u5_G05 (HEUN) + T12 (F5), T13 (Delta5), T14 (E2), Sigma1_G05
- Gamma_0(7): u7_G07 (HEUN) + L7_T1 (F7), L7_T2 (Delta7), L7_T3 (b7), L7_T4 (E4), L7_T5 (E2), Sigma1_G07
Exact integer/rational coefficients only."""
import json
import sympy as sp

t = sp.Symbol('t')
n = sp.Symbol('n')

def poly_str(expr, var=t):
    expr = sp.expand(expr)
    if expr == 0:
        return "-1"
    p = sp.Poly(expr, var, domain='QQ')
    deg = p.degree()
    parts = [str(deg)]
    for i in range(deg + 1):
        r = sp.Rational(p.nth(i))
        parts.append(str(r.p) if r.q == 1 else f"{r.p}/{r.q}")
    return " ".join(parts)

def rat_str(expr, var=t):
    num, den = sp.fraction(sp.cancel(expr))
    return f"NUM {poly_str(num, var)} DEN {poly_str(den, var)}"

with open("/workspace/research/preregistered/odes_prereg.json") as f:
    odes5 = json.load(f)
with open("/workspace/research/heun-level7/odes_level7.json") as f:
    odes7 = json.load(f)

lines = ["# Exact Heun Picard-Fuchs proofs for Gamma_0(5) (T12-T14) and Gamma_0(7) (L7-T1..L7-T5)"]

def emit_heun(name, a1_str, rp, r0, rm, ode_coeffs):
    lines.append(f"HEUN {name} {a1_str} 2")
    lines.append(f"  REC_P {poly_str(rp, n)}")
    lines.append(f"  REC_0 {poly_str(r0, n)}")
    lines.append(f"  REC_M {poly_str(rm, n)}")
    for j, c in enumerate(ode_coeffs):
        lines.append(f"  COEFF {j} {poly_str(c, t)}")
    lines.append("END")

def emit_module(name, base, k, gauge_expr, init_dict, coeffs_str_list):
    ord_ = len(coeffs_str_list) - 1
    lines.append(f"MODULE_ODE {name} {base} {k} {ord_}")
    lines.append(f"  GAUGE {rat_str(gauge_expr, t)}")
    for m, expr in sorted(init_dict.items()):
        lines.append(f"  INIT_VEC {m} {rat_str(expr, t)}")
    for j, s in enumerate(coeffs_str_list):
        lines.append(f"  COEFF {j} {poly_str(sp.sympify(s), t)}")
    lines.append("END")

def emit_sigma1(name, e2_name, e2_coeffs_str_list):
    e2_cs = [sp.sympify(s) for s in e2_coeffs_str_list]
    e2_ord = len(e2_cs) - 1
    ord_ = e2_ord + 1
    # L_E2(Sigma1) = (1/24)*c0(t) (constant -1 since c0 = -24)
    inhom_rhs = sp.Rational(1, 24) * e2_cs[0]
    # D * L_E2
    dl = []
    for j in range(ord_ + 1):
        p = sp.Integer(0)
        if j > 0: p += e2_cs[j - 1]
        if j <= e2_ord: p += sp.diff(e2_cs[j], t)
        dl.append(sp.expand(p))
    lines.append(f"SIGMA1_FROM_E2 {name} {e2_name} 1/24 -1/24 {ord_}")
    lines.append(f"  INHOM_RHS {poly_str(inhom_rhs, t)}")
    for j, p in enumerate(dl):
        lines.append(f"  HOM_COEFF {j} {poly_str(p, t)}")
    lines.append("END")

# ---- Gamma_0(5) ----
P5 = 125 * t**2 + 22 * t + 1
dP5 = sp.diff(P5, t) / P5
emit_heun(
    "u5_G05", "-5/2",
    4 * (n + 1)**2,
    88 * n**2 + 44 * n + 10,
    125 * (2 * n - 1)**2,
    [125 * t + 10, 1000 * t**2 + 132 * t + 4, 4 * t * P5],
)
emit_module("T12_G05_F5", "u5_G05", 2, sp.Rational(1, 2) * dP5, {0: sp.Integer(1)}, odes5["T12_G05_F5"]["coeffs"])
emit_module("T13_G05_Delta5", "u5_G05", 4, sp.Integer(1) / t, {0: sp.Integer(1)}, odes5["T13_G05_Delta5"]["coeffs"])
emit_module("T14_G05_E2", "u5_G05", 2, sp.Rational(1, 2) * dP5, {0: sp.Integer(1), 1: 12 * t}, odes5["T14_G05_E2"]["coeffs"])
emit_sigma1("Sigma1_G05", "T14_G05_E2", odes5["T14_G05_E2"]["coeffs"])

# ---- Gamma_0(7) ----
P7 = 49 * t**2 + 13 * t + 1
dP7 = sp.diff(P7, t) / P7
Q2 = 2401 * t**2 + 245 * t + 1
emit_heun(
    "u7_G07", "-7/3",
    9 * (n + 1)**2,
    117 * n**2 + 78 * n + 21,
    49 * (3 * n - 1)**2,
    [196 * t + 21, 1029 * t**2 + 195 * t + 9, 9 * t * P7],
)
emit_module("L7_T1_F7", "u7_G07", 2, sp.Rational(2, 3) * dP7, {0: sp.Integer(1)}, odes7["L7_T1_F7"]["coeffs"])
emit_module("L7_T2_Delta7", "u7_G07", 3, sp.Integer(1) / t, {0: sp.Integer(1)}, odes7["L7_T2_Delta7"]["coeffs"])
emit_module("L7_T3_b7", "u7_G07", 3, sp.Integer(0), {0: sp.Integer(1)}, odes7["L7_T3_b7"]["coeffs"])
emit_module("L7_T4_E4", "u7_G07", 4, sp.Rational(1, 3) * dP7 + sp.diff(Q2, t) / Q2, {0: sp.Integer(1)}, odes7["L7_T4_E4"]["coeffs"])
emit_module("L7_T5_E2", "u7_G07", 2, sp.Rational(2, 3) * dP7, {0: sp.Integer(1), 1: 12 * t}, odes7["L7_T5_E2"]["coeffs"])
emit_sigma1("Sigma1_G07", "L7_T5_E2", odes7["L7_T5_E2"]["coeffs"])

out_path = "/workspace/research/heun-level7/heun_l5_l7.txt"
with open(out_path, "w") as f:
    f.write("\n".join(lines) + "\n")
print(f"Wrote {out_path} ({len(lines)} lines)")
