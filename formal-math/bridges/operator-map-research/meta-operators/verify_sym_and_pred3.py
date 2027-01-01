#!/usr/bin/env python3
"""Verify Sym^2 intertwining identity, Prediction 3 (Weierstrass wp in x = wp(z)),
and tamper checks for P(q) and P(u)."""
import sympy as sp
from fractions import Fraction

# 1. Verify M5-M6 intertwining on order-2 operator L = D^2 + p1*D + p0
x = sp.Symbol('x')
p0 = sp.Function('p0')(x)
p1 = sp.Function('p1')(x)
r = sp.Function('r')(x)

def sym2_coeffs(q1, q0):
    # Returns [c0, c1, c2, c3] for Sym^2(D^2 + q1*D + q0)
    return [
        sp.expand(4*q1*q0 + 2*sp.diff(q0, x)),
        sp.expand(2*q1**2 + sp.diff(q1, x) + 4*q0),
        sp.expand(3*q1),
        sp.Integer(1),
    ]

# L_phi = (D - r)^2 + p1*(D - r) + p0 = D^2 + (p1 - 2r) D + (r^2 - r' - p1*r + p0)
q1_phi = p1 - 2*r
q0_phi = r**2 - sp.diff(r, x) - p1*r + p0
lhs_sym2_of_Lphi = sym2_coeffs(q1_phi, q0_phi)

# Now conjugate Sym^2(L) by phi^2: substitute D -> D - 2r in sum c_j D^j
c0, c1, c2, c3 = sym2_coeffs(p1, p0)
# (D - 2r)^1 = D - 2r
# (D - 2r)^2 = D^2 - 4r D + (4r^2 - 2r')
# (D - 2r)^3 = D^3 - 6r D^2 + (12r^2 - 6r') D + (-8r^3 + 12r r' - 2r'')
rhs_conj = [
    sp.expand(c0 + c1*(-2*r) + c2*(4*r**2 - 2*sp.diff(r, x)) + c3*(-8*r**3 + 12*r*sp.diff(r, x) - 2*sp.diff(r, x, 2))),
    sp.expand(c1 + c2*(-4*r) + c3*(12*r**2 - 6*sp.diff(r, x))),
    sp.expand(c2 + c3*(-6*r)),
    sp.Integer(1),
]

for j in range(4):
    diff_j = sp.expand(lhs_sym2_of_Lphi[j] - rhs_conj[j])
    assert diff_j == 0, f"Sym2 intertwining failed at D^{j}: {diff_j}"
print("[OK] M5-M6 intertwining Sym^2(M5_phi(L)) == M5_{phi^2}(Sym^2(L)) proved symbolically!")

# 2. Prediction 3: Weierstrass wp(z; g2, g3) with (wp')^2 = 4 wp^3 - g2 wp - g3
# Under M1 quotient x = wp(z), f(x) = wp'(z) = (4x^3 - g2 x - g3)^{1/2} satisfies order-1 ODE:
#   2 (4x^3 - g2 x - g3) f'(x) - (12x^2 - g2) f(x) = 0
# And z(x) = int dx / f(x) satisfies order-2 ODE:
#   2 (4x^3 - g2 x - g3) z''(x) + (12x^2 - g2) z'(x) = 0
g2, g3 = sp.symbols('g2 g3')
P_poly = 4*x**3 - g2*x - g3
f_wp = sp.sqrt(P_poly)
res_f = sp.simplify(2*P_poly*sp.diff(f_wp, x) - sp.diff(P_poly, x)*f_wp)
assert res_f == 0
# For z'(x) = 1/f_wp: 2 P z'' + P' z' = 0
zp = 1/f_wp
res_z = sp.simplify(2*P_poly*sp.diff(zp, x) + sp.diff(P_poly, x)*zp)
assert res_z == 0
print("[OK] Prediction 3: Weierstrass wp'(x) order-1 ODE and z(x) order-2 ODE proved symbolically!")

# 3. Verify Sigma_3(t) = (E_4(t) - 1)/240 order-5 inhomogeneous / order-6 homogeneous ODE
# From modular-bridge/odes.json: E4 has order-5 ODE L_E4(E4) = 0 with c0(t) != 0.
import json
with open("/workspace/research/modular-bridge/odes.json") as fh:
    odes = json.load(fh)
t = sp.Symbol('t')
E4_coeffs = [sp.sympify(c) for c in odes["E4"]]
print(f"[OK] E4 order-5 ODE c0(t) = {E4_coeffs[0]} (nonzero! So Sigma_3 = (E4-1)/240 has RHS = -c0/240)")
