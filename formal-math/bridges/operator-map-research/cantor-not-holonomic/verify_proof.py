#!/usr/bin/env python3
"""Exact rational/symbolic verification for /workspace/research/cantor-not-holonomic/PROOF.md.
No floating-point decimals anywhere; uses fractions.Fraction and sympy.Rational only.
"""
from fractions import Fraction
import math
import sympy as sp

def cantor_moments(N):
    """Compute exact Cantor moments mu_0..mu_N via (2*3^n - 2) mu_n = sum_{k<n} C(n,k) 2^{n-k} mu_k."""
    mu = [Fraction(1)]
    for n in range(1, N + 1):
        rhs = sum(Fraction(math.comb(n, k) * (2 ** (n - k))) * mu[k] for k in range(n))
        mu.append(rhs / Fraction(2 * (3 ** n) - 2))
    return mu

N = 25
mu = cantor_moments(N)
assert mu[0] == Fraction(1)
assert mu[1] == Fraction(1, 2)
assert mu[2] == Fraction(3, 8)
assert mu[3] == Fraction(5, 16)
assert mu[4] == Fraction(87, 320)
print("Moments mu_0..mu_5:", [str(mu[k]) for k in range(6)])

# 1. Verify OGF Mobius functional equation:
#    F(x) = (1/2) F(x/3) + (1/2) * (3/(3 - 2x)) * F(x/(3 - 2x))
#    Equivalently at coefficient level (for all n >= 0):
#    mu_n = (1/2) * 3^{-n} * mu_n + (1/2) * sum_{k=0}^n C(n, k) * 2^{n-k} * 3^{-n} * mu_k
#    Wait: let's check both via formal power series expansion in SymPy and via the coefficient identity!
x = sp.Symbol("x")
F_trunc = sum(sp.Rational(mu[n].numerator, mu[n].denominator) * x**n for n in range(N + 1))

# Expand (1/2) F(x/3) + (1/2) * (3/(3-2x)) * F(x/(3-2x)) mod x^{N+1}
lhs = F_trunc
rhs_part1 = sp.Rational(1, 2) * F_trunc.subs(x, x / 3)
# (3/(3-2x)) * (x/(3-2x))^k = 3 * x^k / (3 - 2x)^{k+1} = 3^{-k} * x^k / (1 - (2/3)x)^{k+1}
# = 3^{-k} * sum_{m>=0} C(k+m, k) (2/3)^m x^{k+m} = sum_{n>=k} C(n, k) 2^{n-k} 3^{-n} x^n!
rhs_part2 = sp.Integer(0)
for k in range(N + 1):
    # coefficient of x^n for k <= n <= N
    mk = sp.Rational(mu[k].numerator, mu[k].denominator)
    for n in range(k, N + 1):
        rhs_part2 += sp.Rational(1, 2) * mk * sp.binomial(n, k) * (sp.Integer(2)**(n - k)) * sp.Rational(1, 3**n) * x**n

diff_ogf = sp.expand(lhs - rhs_part1 - rhs_part2)
assert diff_ogf == 0, f"OGF Mobius mismatch: {diff_ogf}"
print(f"[PASS] OGF Mobius equation F(x) = (1/2)F(x/3) + (1/2)*(3/(3-2x))*F(x/(3-2x)) exact through x^{N}")

# Also double-check by direct SymPy series expansion of (3/(3-2x)) * F(x/(3-2x)) up to x^12
F12 = sum(sp.Rational(mu[n].numerator, mu[n].denominator) * x**n for n in range(13))
rhs12 = sp.series(sp.Rational(1, 2) * F12.subs(x, x / 3) + sp.Rational(1, 2) * (3 / (3 - 2*x)) * F12.subs(x, x / (3 - 2*x)), x, 0, 13).removeO()
assert sp.expand(F12 - rhs12) == 0
print("[PASS] Direct SymPy series check of OGF Mobius equation through x^12")

# 2. Verify EGF functional equation and finite product identity:
#    Phi(x) = ((1 + exp(2x/3))/2) * Phi(x/3)
#    Phi(x) = (prod_{k=1}^r (1 + exp(2x/3^k))/2) * Phi(x/3^r)
Phi12 = sum(sp.Rational(mu[n].numerator, mu[n].denominator) * x**n / sp.factorial(n) for n in range(13))
for r in [1, 2, 3]:
    prod_r = sp.Integer(1)
    for k in range(1, r + 1):
        prod_r *= (1 + sp.exp(sp.Rational(2, 3**k) * x)) / 2
    rhs_phi = sp.series(prod_r * Phi12.subs(x, x / (3**r)), x, 0, 13).removeO()
    assert sp.expand(Phi12 - rhs_phi) == 0
print("[PASS] EGF finite-product identity verified for r = 1, 2, 3 through x^12")

# 3. Verify the 3-exponent algebraic identity for the mixed C[n, 3^n, 3^{-n}] proof:
r_s, t_s, M_s = sp.symbols("r t M")
exp_lhs = -(r_s - t_s) * (r_s - t_s + 1) / 2 - t_s * (r_s - M_s)
exp_rhs = -(r_s**2 + r_s) / 2 + t_s * M_s - t_s * (t_s - 1) / 2
assert sp.simplify(exp_lhs - exp_rhs) == 0
print("[PASS] 3-exponent identity: -(r-t)(r-t+1)/2 - t(r-M) = -(r^2+r)/2 + tM - t(t-1)/2")

# 4. Verify leading Taylor term of prod_{j=1}^r (1 + exp(2(z_r + u)/3^j))/2 at z_r = 3^r * pi * I / 2
u = sp.Symbol("u")
for r in [1, 2, 3, 4]:
    z_r = sp.Rational(3**r, 2) * sp.pi * sp.I
    prod_u = sp.Integer(1)
    for j in range(1, r + 1):
        prod_u *= (1 + sp.exp(sp.Rational(2, 3**j) * (z_r + u))) / 2
    ser = sp.series(prod_u, u, 0, r + 2).removeO()
    expected_lead = ((-1)**r) * sp.Rational(1, 3**(r * (r + 1) // 2)) * u**r
    # Check terms of degree < r vanish and degree r matches expected_lead
    poly = sp.Poly(sp.expand(ser), u)
    for d in range(r):
        assert poly.nth(d) == 0, f"r={r}, d={d}: got {poly.nth(d)}"
    assert sp.simplify(poly.nth(r) - expected_lead / u**r) == 0, f"r={r}: got {poly.nth(r)}"
print("[PASS] Leading Taylor coefficient at z_r = 3^r*pi*i/2 matches (-1)^r * 3^{-r(r+1)/2} * u^r for r=1..4")

# 5. Verify exact rational bounds on mu_n: 0 < mu_n <= 1/2 for all 1 <= n <= N
for n in range(1, N + 1):
    assert Fraction(0) < mu[n] <= Fraction(1, 2)
print(f"[PASS] 0 < mu_n <= 1/2 verified for 1 <= n <= {N}")
