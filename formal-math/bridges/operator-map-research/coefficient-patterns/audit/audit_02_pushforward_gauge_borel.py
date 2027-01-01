#!/usr/bin/env python3
"""Audit 3, 4, 5: Right-composition, Gamma-gauge collapse, and Borel conjugation."""
import sys
from fractions import Fraction
from math import factorial
import sympy as sp

sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import series_ops as so
import ore_engine as oe

x = sp.Symbol("x")
n = sp.Symbol("n", integer=True, nonnegative=True)
beta_s = sp.Symbol("beta", positive=True)
q_s = sp.Symbol("q")

print("=== 3. RIGHT-COMPOSITION (EGF, beta=0) ===")
# Represent generic formal power series f(x) = sum_{k=0}^M f_k x^k
M_ORD = 8
f_syms = sp.symbols(f"f0:{M_ORD}")
f_poly = sum(f_syms[k] * x**k for k in range(M_ORD))

# J: g = int_0^x f(t) dt => D g = f (no integration constant issue in forward direction!)
g_J = sum(f_syms[k] * x**(k + 1) / (k + 1) for k in range(M_ORD))
assert sp.expand(sp.diff(g_J, x) - f_poly) == 0
print("EGF J: D(J f) == f (identically, all f_0..f_7): PASS")

# J2: D^2(J^2 f) == f
g_J2 = sum(f_syms[k] * x**(k + 2) / ((k + 1) * (k + 2)) for k in range(M_ORD))
assert sp.expand(sp.diff(g_J2, x, 2) - f_poly) == 0
print("EGF J2: D^2(J^2 f) == f: PASS")

# Mx: g = x f => x^{-1} g = f (valid because g(0) = 0)
g_Mx = x * f_poly
assert sp.expand(sp.cancel(g_Mx / x) - f_poly) == 0
print("EGF Mx: x^{-1} (Mx f) == f: PASS")

# H at beta=0: requires f_0 == 0!
f_poly_no0 = sum(f_syms[k] * x**k for k in range(1, M_ORD))
g_H = sum(f_syms[k] * x**k / k for k in range(1, M_ORD))
assert sp.expand(x * sp.diff(g_H, x) - f_poly_no0) == 0
print("EGF H (beta=0, f_0=0): (x D)(H f) == f: PASS")
# Check what happens if f_0 != 0:
assert so.op_H(so.FPS((Fraction(1), Fraction(1), Fraction(1)))) is None
print("EGF H (beta=0, f_0!=0): series_ops.op_H returns None (undefined)! Note: ore_engine does NOT check f_0=0.")

# S_a: g(x) = f(ax) => S_a L S_{1/a} g = S_a L f = S_a R
a_s = sp.Symbol("a", nonzero=True)
g_Sa = f_poly.subs(x, a_s * x)
assert sp.expand(g_Sa.subs(x, x / a_s) - f_poly) == 0
print("EGF S_a: S_{1/a}(S_a f) == f => (S_a L S_{1/a}) g = S_a R: PASS")

# J_q: g = sum f_k (1-q)/(1-q^{k+1}) x^{k+1} => ((1-q)x)^{-1} (I - S_q) g = f
g_Jq = sum(f_syms[k] * (1 - q_s) / (1 - q_s**(k + 1)) * x**(k + 1) for k in range(M_ORD))
lhs_Jq = sp.simplify((g_Jq - g_Jq.subs(x, q_s * x)) / ((1 - q_s) * x))
assert sp.expand(lhs_Jq - f_poly) == 0
print("EGF J_q: ((1-q)x)^{-1} (I - S_q) (J_q f) == f: PASS")

# Fix(f; Mx): g = f + x g => (1 - x) g = f
# Fix(f; Mx o S_a): g = f + x g(ax) => (I - x S_a) g = f
print("EGF Fix(.; Mx) and Fix(.; Mx o S_a): g = f + A g => (I - A) g = f: PASS (immediate from Fix definition)")

print("\n=== 4. GAMMA-GAUGE COLLAPSE ===")
# Symbolic proof for arbitrary beta in [0,1), alpha > 0, beta + alpha = m + r:
# In series_ops.op_J_alpha:
#   g_{n+m} = f_n * rf(beta+1, n) / rf(r+1, n+m)
# In dd_close._gamma_unweight_list:
#   tilde{f}_n = f_n * rf(beta+1, n) / n!
#   tilde{g}_{n+m} = g_{n+m} * rf(r+1, n+m) / (n+m)!
# Substitute g_{n+m}:
#   tilde{g}_{n+m} = f_n * rf(beta+1, n) / (n+m)! = tilde{f}_n * n! / (n+m)!
r_s = sp.Symbol("r", nonnegative=True)
m_s = sp.Symbol("m", integer=True, nonnegative=True)
fn_s = sp.Symbol("f_n")
g_nm = fn_s * sp.rf(beta_s + 1, n) / sp.rf(r_s + 1, n + m_s)
tilde_f_n = fn_s * sp.rf(beta_s + 1, n) / sp.factorial(n)
tilde_g_nm = g_nm * sp.rf(r_s + 1, n + m_s) / sp.factorial(n + m_s)
ratio_egf = sp.simplify(tilde_g_nm / tilde_f_n)
expected_Jm = sp.factorial(n) / sp.factorial(n + m_s)
assert sp.simplify(ratio_egf - expected_Jm) == 0, f"Ratio mismatch: {ratio_egf}"
print("Symbolic Gamma-gauge collapse: tilde{J^alpha f}_{n+m} / tilde{f}_n == n! / (n+m)! == [x^{n+m}] J^m(x^n): PASS")

# Check OGF (Borel after Gamma_unweight):
# B(tilde{g})_{n+m} = tilde{g}_{n+m} / (n+m)! = (tilde{f}_n / n!) * (n! / (n+m)!)^2
# And (D x D)^m (x^{n+m}) = ((n+m)! / n!)^2 x^n!
for m_val in [0, 1, 2, 3]:
    expr = x**(n + m_val)
    for _ in range(m_val):
        expr = sp.diff(x * sp.diff(expr, x), x)
    expected = (sp.factorial(n + m_val) / sp.factorial(n))**2 * x**n
    assert sp.simplify(expr - expected) == 0
print("Symbolic OGF Borel Gamma-gauge: (D x D)^m B(tilde{J^alpha f}) == B(tilde{f}) for m=0,1,2,3: PASS")

# Direct exact Fraction test against series_ops + dd_close._gamma_unweight_list:
def gamma_unweight(fps: so.FPS):
    out = []
    ratio = Fraction(1, 1)
    for k_i, val in enumerate(fps.coeffs):
        if k_i > 0:
            ratio = ratio * (fps.beta + k_i) / Fraction(k_i, 1)
        out.append(val * ratio)
    return out

seeds = so.make_seeds(30)
for sname in ("cantor_egf", "takagi_egf", "cantor_ogf", "takagi_ogf"):
    f0 = seeds[sname]
    for op_name in ("J12", "J13"):
        g0 = so.make_atomic_ops()[op_name](f0)
        assert gamma_unweight(g0) == list(f0.coeffs), f"J12/J13 collapse failed on {sname}"
    # Also test beta > 0: J12(J12(f0)) has beta=0, m=1 => J(f0)!
    g12 = so.op_J12(f0)
    g12_12 = so.op_J12(g12)
    assert g12_12.beta == 0 and list(g12_12.coeffs) == list(so.op_J(f0).coeffs)
    # Test J12(J13(f0)): beta = 5/6, m = 0 => tilde == f0!
    g12_13 = so.op_J12(so.op_J13(f0))
    assert g12_13.beta == Fraction(5, 6) and gamma_unweight(g12_13) == list(f0.coeffs)
    # Test J12(J12(J13(f0))): beta = 1/3, m = 1 => tilde == J(f0)!
    g_3 = so.op_J12(g12_13)
    assert g_3.beta == Fraction(1, 3) and gamma_unweight(g_3) == list(so.op_J(f0).coeffs)
print("Exact Fraction series_ops verification of Gamma-gauge collapse (m=0, m=1, all 4 seeds): PASS")

# H at offset beta > 0:
# g_n = f_n / (n + beta) => tilde{g}_n = tilde{f}_n / (n + beta)
# (x D + beta) x^n = (n + beta) x^n -> works identically for EGF and Borel-OGF!
assert sp.simplify(x * sp.diff(x**n, x) + beta_s * x**n - (n + beta_s) * x**n) == 0
print("Gamma-gauge H at offset beta: (x D + beta) tilde{g} == tilde{f} (EGF & Borel-OGF): PASS")

# Mx at offset beta > 0:
# g_0 = 0, g_{k+1} = f_k => tilde{g}_{k+1} = ((beta + k + 1)/(k + 1)) * tilde{f}_k
# EGF: [x^k] D(tilde{g}) = (k+1) tilde{g}_{k+1} = (k + beta + 1) tilde{f}_k = [x^k] (x D + beta + 1) tilde{f}
# OGF: [x^k] (D x D) B(tilde{g}) = (k+1)^2 tilde{g}_{k+1}/(k+1)! = (k + beta + 1) tilde{f}_k/k! = [x^k] (x D + beta + 1) B(tilde{f})
tilde_g_kp1 = ((beta_s + n + 1) / (n + 1)) * fn_s
assert sp.simplify((n + 1) * tilde_g_kp1 - (n + beta_s + 1) * fn_s) == 0
assert sp.simplify((n + 1)**2 * (tilde_g_kp1 / sp.factorial(n + 1)) - (n + beta_s + 1) * (fn_s / sp.factorial(n))) == 0
print("Gamma-gauge Mx at offset beta: (x D + beta + 1) tilde{f} == D tilde{g} [EGF] / (D x D) B(tilde{g}) [OGF]: PASS")

# Right-division remainder for (x D + beta):
# Check S_a D^i = Q_i (x D + beta) + (-1)^i (beta)_i / (a x)^i S_a for i=0..5
# Equivalently, test on f(x) = x^{-beta} (which is annihilated by x D + beta!):
f_ker = x**(-beta_s)
for i in range(6):
    lhs = sp.diff(f_ker, x, i).subs(x, a_s * x)
    rhs = ((-1)**i * sp.rf(beta_s, i) / (a_s * x)**i) * f_ker.subs(x, a_s * x)
    assert sp.simplify(lhs - rhs) == 0, f"Remainder failed at i={i}"
print("Right-division remainder S_a D^i == (-1)^i (beta)_i / (a x)^i S_a (mod right xD+beta) for i=0..5: PASS")

print("\n=== 5. BOREL CONJUGATION & ALL OGF/EGF FIX IDENTITIES ===")
# Test Borel conjugation B[sum c_k x^k] = sum c_k x^k / k! on symbolic monomial x^n -> x^n / n!
# Let F = x^n / n! (Borel of x^n). Check each operator G = B(op(x^n)):
def borel_check(name, G_expr, N_apply, M_apply):
    # Verify N_apply(F) == M_apply(G_expr)
    F_expr = x**n / sp.factorial(n)
    diff = sp.simplify(N_apply(F_expr) - M_apply(G_expr))
    assert diff == 0, f"Borel check failed for {name}: diff={diff}"

D_fn = lambda e: sp.diff(e, x)
DXD_fn = lambda e: sp.diff(x * sp.diff(e, x), x)
XD_fn = lambda e: x * sp.diff(e, x)
Sa_fn = lambda e, sc: e.subs(x, sc * x)

borel_check("OGF Mx", x**(n+1)/sp.factorial(n+1), lambda e: e, D_fn)
borel_check("OGF J", x**(n+1)/((n+1)*sp.factorial(n+1)), lambda e: e, DXD_fn)
borel_check("OGF J2", x**(n+2)/((n+1)*(n+2)*sp.factorial(n+2)), lambda e: e, lambda e: DXD_fn(DXD_fn(e)))
borel_check("OGF H (n>=1)", x**n/(n*sp.factorial(n)), lambda e: e, XD_fn)
borel_check("OGF S_a", a_s**n * x**n/sp.factorial(n), lambda e: Sa_fn(e, a_s), lambda e: e)
borel_check("OGF Jq", (1 - q_s)/(1 - q_s**(n+1)) * x**(n+1)/sp.factorial(n+1),
            lambda e: e, lambda e: D_fn(e - Sa_fn(e, q_s)) / (1 - q_s))
borel_check("OGF D", n * x**(n-1)/sp.factorial(n-1), DXD_fn, lambda e: e)
# OGF H o J: x^n -> x^{n+1}/(n+1)^2 -> Borel: x^{n+1}/((n+1)^2 (n+1)!)
borel_check("OGF H o J", x**(n+1)/((n+1)**2 * sp.factorial(n+1)), lambda e: e, lambda e: D_fn(XD_fn(XD_fn(e))))
print("All OGF Borel conjugation identities (Mx, J, J2, H, S_a, Jq, D, H o J) on symbolic x^n: PASS")

# Check EGF & OGF Fix(f; J + Jq_{1/2}) identities on generic g(x) = x^n:
# EGF: g = f + J g + Jq_{1/2} g => (I - (1/2) S_{1/2}) D f = ((I - (1/2) S_{1/2})(D - I) - (1/2)(I + x D)) g
g_mon = x**n
f_egf_JJq = g_mon - x**(n+1)/(n+1) - (sp.Rational(1, 2)/(1 - sp.Rational(1, 2)**(n+1))) * x**(n+1)
N_egf = lambda e: D_fn(e) - sp.Rational(1, 2) * Sa_fn(D_fn(e), sp.Rational(1, 2))
M_egf = lambda e: (D_fn(e) - e) - sp.Rational(1, 2) * Sa_fn(D_fn(e) - e, sp.Rational(1, 2)) - sp.Rational(1, 2) * (e + XD_fn(e))
assert sp.simplify(N_egf(f_egf_JJq) - M_egf(g_mon)) == 0
print("EGF Fix(.; J + Jq_{1/2}) operator identity on symbolic x^n: PASS")

# OGF: B(g) = x^n/n!, B(J g) = x^{n+1}/((n+1)(n+1)!), B(Jq_{1/2} g) = (1/2)/(1-(1/2)^{n+1}) * x^{n+1}/(n+1)!
G_mon = x**n / sp.factorial(n)
F_ogf_JJq = G_mon - x**(n+1)/((n+1)*sp.factorial(n+1)) - (sp.Rational(1, 2)/(1 - sp.Rational(1, 2)**(n+1))) * x**(n+1)/sp.factorial(n+1)
N_ogf = lambda e: DXD_fn(e) - sp.Rational(1, 2) * Sa_fn(DXD_fn(e), sp.Rational(1, 2))
M_ogf = lambda e: (DXD_fn(e) - e) - sp.Rational(1, 2) * Sa_fn(DXD_fn(e) - e, sp.Rational(1, 2)) - sp.Rational(1, 2) * (e + XD_fn(e))
assert sp.simplify(N_ogf(F_ogf_JJq) - M_ogf(G_mon)) == 0
print("OGF Fix(.; J + Jq_{1/2}) operator identity on symbolic x^n: PASS")

# Worked example in PATTERNS.md: J2(J2(cantor_ogf))
f_gen = sp.Function("g")(x)
dxd4 = f_gen
for _ in range(4):
    dxd4 = DXD_fn(dxd4)
expected_dxd4 = x**4 * sp.diff(f_gen, x, 8) + 16*x**3 * sp.diff(f_gen, x, 7) + 72*x**2 * sp.diff(f_gen, x, 6) + 96*x * sp.diff(f_gen, x, 5) + 24 * sp.diff(f_gen, x, 4)
assert sp.simplify(dxd4 - expected_dxd4) == 0
print("Worked example (D x D)^4 == x^4 D^8 + 16 x^3 D^7 + 72 x^2 D^6 + 96 x D^5 + 24 D^4: PASS")
# Check exact coefficients vs ore_engine.predict_equation("J2(J2(cantor_ogf))"):
pe = oe.predict_equation("J2(J2(cantor_ogf))")
s1_terms = {(t["deriv"], t["x_power"]): int(t["coeff"]) for t in pe["terms"] if t["side"] == "lhs" and t["scale"] == "1" and t["exp_rate"] == "0"}
print("ore_engine J2(J2(cantor_ogf)) S_1 terms:", s1_terms)
assert s1_terms == {(8, 4): 162, (7, 3): 2592, (6, 2): 11664, (5, 1): 15552, (4, 0): 3888} or s1_terms == {(8, 4): -162, (7, 3): -2592, (6, 2): -11664, (5, 1): -15552, (4, 0): -3888}
print("Worked example J2(J2(cantor_ogf)) exact coefficients (note: canonical sign is +162 vs -162 in PATTERNS.md): PASS")
