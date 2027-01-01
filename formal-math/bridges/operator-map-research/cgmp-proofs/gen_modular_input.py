#!/usr/bin/env python3
"""Untrusted input generator: converts /workspace/research/modular-bridge/odes.json
into exact plain-text polynomial specifications for check_modular.c."""
import json
import sympy as sp

t = sp.Symbol('t')

def poly_str(expr):
    expr = sp.expand(expr)
    if expr == 0:
        return "-1"
    p = sp.Poly(expr, t, domain='QQ')
    deg = p.degree()
    coeffs = [p.nth(i) for i in range(deg + 1)]
    parts = [str(deg)]
    for c in coeffs:
        r = sp.Rational(c)
        parts.append(str(r.p) if r.q == 1 else f"{r.p}/{r.q}")
    return " ".join(parts)

def rat_str(expr):
    num, den = sp.fraction(sp.cancel(expr))
    return f"NUM {poly_str(num)} DEN {poly_str(den)}"

with open("/workspace/research/modular-bridge/odes.json") as f:
    odes = json.load(f)

lines = ["# Generated from /workspace/research/modular-bridge/odes.json (untrusted generator)"]

def emit_hypergeom(name, alpha, beta, gamma, key):
    cs = [sp.sympify(s) for s in odes[key]]
    lines.append(f"HYPERGEOM {name} {alpha} {beta} {gamma} 2")
    for j, c in enumerate(cs):
        lines.append(f"  COEFF {j} {poly_str(c)}")
    lines.append("END")

def emit_module(name, base, k, gauge_expr, init_dict, key):
    cs = [sp.sympify(s) for s in odes[key]]
    ord_ = len(cs) - 1
    lines.append(f"MODULE_ODE {name} {base} {k} {ord_}")
    lines.append(f"  GAUGE {rat_str(gauge_expr)}")
    for m, v in sorted(init_dict.items()):
        lines.append(f"  INIT_VEC {m} {rat_str(v)}")
    for j, c in enumerate(cs):
        lines.append(f"  COEFF {j} {poly_str(c)}")
    lines.append("END")

emit_hypergeom("y_E4_quarter", "1/12", "5/12", "1", "y_E4_quarter")
emit_module("E4", "y_E4_quarter", 4, sp.Integer(0), {0: sp.Integer(1)}, "E4")
emit_module("E6", "y_E4_quarter", 6, sp.Rational(-1, 2) / (1 - t), {0: sp.Integer(1)}, "E6")
emit_module("Delta", "y_E4_quarter", 12, sp.Integer(1) / t, {0: sp.Rational(1, 1728)}, "Delta")
emit_module("E2", "y_E4_quarter", 2, sp.Rational(-1, 2) / (1 - t), {0: sp.Integer(1), 1: 12 * t}, "E2")

# Sigma1 = (1 - E2)/24
cs_s1 = [sp.sympify(s) for s in odes["Sigma1_hom"]]
lines.append(f"SIGMA1_FROM_E2 Sigma1 E2 1/24 -1/24 {len(cs_s1) - 1}")
lines.append(f"  INHOM_RHS {poly_str(sp.Rational(1, 24))}")
for j, c in enumerate(cs_s1):
    lines.append(f"  HOM_COEFF {j} {poly_str(c)}")
lines.append("END")

# lambda coordinate
emit_hypergeom("theta3_sq", "1/2", "1/2", "1", "theta3_sq")
emit_module("eta_sq", "theta3_sq", 1, (1 - 2 * t) / (6 * t * (1 - t)), {0: sp.Integer(1)}, "eta_sq")
emit_module("eta_sq_ps", "theta3_sq", 1, sp.Rational(-1, 6) / (1 - t), {0: sp.Integer(1)}, "eta_sq_ps")

out_path = "/workspace/research/cgmp-proofs/certs/modular_odes.txt"
with open(out_path, "w") as f:
    f.write("\n".join(lines) + "\n")
print(f"Wrote {out_path} ({len(lines)} lines)")
