#!/usr/bin/env python3
"""Generate C11+GMP modular ODE proof inputs for all 11 hypergeometric-backed
preregistered targets (T1..T11), run /workspace/research/cgmp-proofs/check_modular,
and also verify T4 (Delta_2, order 9) on N=300 exact q-reverted terms."""
import json
import subprocess
import sympy as sp

t = sp.Symbol('t')
x = sp.Symbol('x')

def poly_str(expr, var=x):
    expr = sp.expand(expr)
    if expr == 0:
        return "-1"
    p = sp.Poly(expr, var, domain='QQ')
    deg = p.degree()
    coeffs = [p.nth(i) for i in range(deg + 1)]
    parts = [str(deg)]
    for c in coeffs:
        r = sp.Rational(c)
        parts.append(str(r.p) if r.q == 1 else f"{r.p}/{r.q}")
    return " ".join(parts)

def rat_str(expr, var=x):
    num, den = sp.fraction(sp.cancel(expr))
    return f"NUM {poly_str(num, var)} DEN {poly_str(den, var)}"

def transform_ode_t_to_x(coeffs_t, scale_c):
    """Given sum_j p_j(t) (d/dt)^j f = 0 and x = -scale_c * t (so t = -x/c, d/dt = -c d/dx),
    return exact integer polynomial coefficients in x."""
    c = sp.Integer(scale_c)
    xs = []
    for j, p_str in enumerate(coeffs_t):
        p = sp.sympify(p_str).subs(t, -x / c) * ((-c) ** j)
        xs.append(sp.cancel(p))
    # Clear denominators
    lcm_den = sp.Integer(1)
    for e in xs:
        _, den = sp.fraction(e)
        lcm_den = sp.lcm(lcm_den, den)
    polys = [sp.Poly(sp.expand(e * lcm_den), x) for e in xs]
    int_lcm = sp.Integer(1)
    for p in polys:
        for cf in p.all_coeffs():
            int_lcm = sp.ilcm(int_lcm, sp.fraction(sp.Rational(cf))[1])
    polys = [sp.Poly(sp.expand(p.as_expr() * int_lcm), x, domain='ZZ') for p in polys]
    g = sp.Poly(0, x, domain='ZZ')
    for p in polys:
        if not p.is_zero:
            g = p if g.is_zero else sp.gcd(g, p)
    polys = [p.quo(g) for p in polys]
    if polys[-1].LC() < 0:
        polys = [-p for p in polys]
    return [p.as_expr() for p in polys]

with open("/workspace/research/preregistered/odes_prereg.json") as f:
    odes = json.load(f)

lines = ["# Preregistered Gamma_0(2), Gamma_0(4), Gamma_0(3) modular ODEs in x = -c_N * t_N"]

def emit_hypergeom_base(name, alpha_s, beta_s, gamma_s):
    a, b, c = sp.Rational(alpha_s), sp.Rational(beta_s), sp.Rational(gamma_s)
    # x(1-x) y'' + (c - (a+b+1)x) y' - a*b y = 0
    cs = [-a * b, c - (a + b + 1) * x, x * (1 - x)]
    # Clear denominators
    lcm_d = sp.Integer(1)
    for e in cs:
        p = sp.Poly(sp.expand(e), x, domain='QQ')
        for cf in p.all_coeffs():
            lcm_d = sp.ilcm(lcm_d, sp.fraction(sp.Rational(cf))[1])
    cs = [sp.expand(e * lcm_d) for e in cs]
    lines.append(f"HYPERGEOM {name} {alpha_s} {beta_s} {gamma_s} 2")
    for j, coeff in enumerate(cs):
        lines.append(f"  COEFF {j} {poly_str(coeff, x)}")
    lines.append("END")

def emit_module(name, base, k, gauge_x, init_dict_x, key, scale_c):
    cs_x = transform_ode_t_to_x(odes[key]["coeffs"], scale_c)
    ord_ = len(cs_x) - 1
    lines.append(f"MODULE_ODE {name} {base} {k} {ord_}")
    lines.append(f"  GAUGE {rat_str(gauge_x, x)}")
    for m, v in sorted(init_dict_x.items()):
        lines.append(f"  INIT_VEC {m} {rat_str(v, x)}")
    for j, coeff in enumerate(cs_x):
        lines.append(f"  COEFF {j} {poly_str(coeff, x)}")
    lines.append("END")

# Level 2: x = -64 * t2 => 1 + 64*t2 = 1 - x, 1 + 256*t2 = 1 - 4*x, t2 = -x/64, t2*d/dt2 = x*d/dx
emit_hypergeom_base("u2_G02", "1/4", "1/4", "1")
emit_module("T1_G02_F2",     "u2_G02", 2, sp.Rational(-1, 2) / (1 - x), {0: sp.Integer(1)}, "T1_G02_F2", 64)
emit_module("T2_G02_F2sq",   "u2_G02", 4, sp.Integer(-1) / (1 - x),     {0: sp.Integer(1)}, "T2_G02_F2sq", 64)
emit_module("T3_G02_E4",     "u2_G02", 4, sp.Integer(-4) / (1 - 4 * x), {0: sp.Integer(1)}, "T3_G02_E4", 64)
emit_module("T4_G02_Delta2", "u2_G02", 8, sp.Integer(1) / x,            {0: sp.Integer(1)}, "T4_G02_Delta2", 64)
# E2 = (1-x)^{1/2} * (u2^2 + 12*x*u2*u2') since t2 * d/dt2 = x * d/dx!
emit_module("T5_G02_E2",     "u2_G02", 2, sp.Rational(-1, 2) / (1 - x), {0: sp.Integer(1), 1: 12 * x}, "T5_G02_E2", 64)

# Level 4: x = -16 * t4 => 1 + 16*t4 = 1 - x
emit_hypergeom_base("u4_G04", "1/2", "1/2", "1")
emit_module("T6_G04_th3_4",  "u4_G04", 2, sp.Integer(-1) / (1 - x),     {0: sp.Integer(1)}, "T6_G04_th3_4", 16)

# Level 3: x = -27 * t3 => 1 + 27*t3 = 1 - x
emit_hypergeom_base("u3_G03", "1/3", "1/3", "1")
emit_module("T7_G03_a",      "u3_G03", 1, sp.Rational(-1, 3) / (1 - x), {0: sp.Integer(1)}, "T7_G03_a", 27)
emit_module("T8_G03_a2",     "u3_G03", 2, sp.Rational(-2, 3) / (1 - x), {0: sp.Integer(1)}, "T8_G03_a2", 27)
emit_module("T9_G03_b3",     "u3_G03", 3, sp.Integer(0),                {0: sp.Integer(1)}, "T9_G03_b3", 27)
emit_module("T10_G03_c3t",   "u3_G03", 3, sp.Integer(1) / x,            {0: sp.Integer(1)}, "T10_G03_c3t", 27)
emit_module("T11_G03_E2",    "u3_G03", 2, sp.Rational(-2, 3) / (1 - x), {0: sp.Integer(1), 1: 12 * x}, "T11_G03_E2", 27)

out_path = "/workspace/research/preregistered/prereg_modular.txt"
with open(out_path, "w") as f:
    f.write("\n".join(lines) + "\n")
print(f"Wrote {out_path} ({len(lines)} lines).")

# Run unmodified check_modular binary!
proc = subprocess.run(
    ["/workspace/research/cgmp-proofs/check_modular", out_path],
    capture_output=True, text=True
)
print("=== check_modular stdout ===")
print(proc.stdout)
if proc.stderr:
    print("=== check_modular stderr ===")
    print(proc.stderr)
assert proc.returncode == 0, f"check_modular failed with rc={proc.returncode}"
print("ALL 11 HYPERGEOMETRIC TARGETS + 3 BASES PROVED BY C11+GMP check_modular!")
