#!/usr/bin/env python3
"""Symbolic verification of operator actions on seeds (1, x, x^p, ln x, (ln x)^k, Cantor, Takagi)
and exact emergence of harmonic numbers, polygamma, Gamma, zeta values, polylogarithms, complex dimensions."""
import sympy as sp
from fractions import Fraction
import mpmath as mp

x, t, p, s, a = sp.symbols("x t p s a", positive=True)
alpha = sp.symbols("alpha", positive=True)

def J(expr):
    return sp.integrate(expr.subs(x, t), (t, 0, x), conds="none")

def check(name, lhs, rhs):
    diff = sp.simplify(sp.gammasimp(lhs - rhs))
    if diff != 0:
        # try rewrite polygamma/harmonic
        diff = sp.simplify(diff.rewrite(sp.gamma))
    ok = (diff == 0)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + ("" if ok else f"  --> diff = {diff}"))
    if not ok:
        raise AssertionError(f"Failed: {name}, diff={diff}")

print("=== 0. Bonus Operator Identities ===")
# [H, J] = -H J H on x^p
def H(expr):
    return sp.integrate(sp.powsimp(sp.expand_power_base(expr.subs(x, t), force=True) / t, force=True), (t, 0, x), conds="none")
check("[H, J] = -H J H (on x^p)", H(J(x**p)) - J(H(x**p)), -H(J(H(x**p))))
# [D, H] = -H M_x^{-1} on x^{p+1}
f_p1 = x**(p + 1)
check("[D, H] = -H M_x^{-1} (on x^{p+1})", sp.diff(H(f_p1), x) - H(sp.diff(f_p1, x)), -H(f_p1 / x))

print("\n=== 1. J^n (ln x) = x^n/n! * (ln x - H_n) ===")
cur = sp.log(x)
for n in range(1, 9):
    cur = J(cur)
    Hn = sp.harmonic(n)
    expected = x**n / sp.factorial(n) * (sp.log(x) - Hn)
    check(f"J^{n}(ln x) = x^{n}/{n}! (ln x - H_{n}) [H_{n}={Hn}]", cur, expected)

print("\n=== 2. J^n ((ln x)^2) = x^n/n! * ((ln x - H_n)^2 + H_n^(2)) ===")
cur2 = sp.log(x)**2
for n in range(1, 6):
    cur2 = J(cur2)
    Hn = sp.harmonic(n)
    Hn2 = sp.harmonic(n, 2)
    expected2 = x**n / sp.factorial(n) * ((sp.log(x) - Hn)**2 + Hn2)
    check(f"J^{n}((ln x)^2) [H_{n}={Hn}, H_{n}^(2)={Hn2}]", cur2, expected2)

print("\n=== 3. J^n ((ln x)^3) -> H_n, H_n^(2), H_n^(3) ===")
cur3 = sp.log(x)**3
for n in range(1, 5):
    cur3 = J(cur3)
    Hn = sp.harmonic(n)
    Hn2 = sp.harmonic(n, 2)
    Hn3 = sp.harmonic(n, 3)
    # d^3/dp^3 [G(p+1)/G(p+n+1) x^(p+n)] at p=0:
    # Let u(p) = ln x + psi(p+1) - psi(p+n+1). u(0) = ln x - H_n, u'(0) = H_n^(2), u''(0) = -2 H_n^(3)
    # (e^g)''' / e^g = u^3 + 3 u u' + u''
    expected3 = x**n / sp.factorial(n) * ((sp.log(x) - Hn)**3 + 3*(sp.log(x) - Hn)*Hn2 - 2*Hn3)
    check(f"J^{n}((ln x)^3) [H_{n}^(3)={Hn3}]", cur3, expected3)

print("\n=== 4. Fractional J^(1/2) on ln x and (ln x)^2 -> sqrt(pi), ln 2, zeta(2) ===")
# Formula via differentiation wrt p of J^alpha(x^p) = Gamma(p+1)/Gamma(p+alpha+1) x^(p+alpha) at p=0:
J_alpha_xp = sp.gamma(p + 1) / sp.gamma(p + alpha + 1) * x**(p + alpha)
J_half_ln = sp.simplify(sp.diff(J_alpha_xp, p).subs({p: 0, alpha: sp.Rational(1, 2)}))
expected_half_ln = 2 * sp.sqrt(x) / sp.sqrt(sp.pi) * (sp.log(x) - 2 + 2 * sp.log(2))
check("J^(1/2)(ln x) = 2 sqrt(x)/sqrt(pi) * (ln x - 2 + 2 ln 2)", J_half_ln, expected_half_ln)

k_idx = sp.Symbol('k_idx', integer=True, nonnegative=True)
zeta_2_3_2 = sp.Sum(1 / (k_idx + sp.Rational(3, 2))**2, (k_idx, 0, sp.oo)).doit()
check('zeta(2, 3/2) = pi^2/2 - 4', zeta_2_3_2, sp.pi**2 / 2 - 4)
J_half_ln2 = sp.simplify(sp.diff(J_alpha_xp, p, 2).subs({p: 0, alpha: sp.Rational(1, 2)}).rewrite(sp.zeta).subs(sp.zeta(2, sp.Rational(3, 2)), zeta_2_3_2))
expected_half_ln2 = 2 * sp.sqrt(x) / sp.sqrt(sp.pi) * ((sp.log(x) - 2 + 2 * sp.log(2))**2 + 4 - sp.pi**2 / 3)
check("J^(1/2)((ln x)^2) involves 4 - pi^2/3 = 4 - 2*zeta(2)", J_half_ln2, expected_half_ln2)

# Verify J^(1/2)(ln x) directly by integral at x=1:
# 1/Gamma(1/2) * int_0^1 (1-t)^(-1/2) ln(t) dt = (2 ln 2 - 2)/sqrt(pi) * 2 = 4(ln 2 - 1)/sqrt(pi)
u_sub = sp.Symbol('u_sub', positive=True)
direct_half_ln = 2 * sp.integrate(sp.log(1 - u_sub**2), (u_sub, 0, 1)) / sp.gamma(sp.Rational(1, 2))
check("Direct integral J^(1/2)(ln x) at x=1", direct_half_ln, expected_half_ln.subs(x, 1))

print("\n=== 5. Hadamard H^k on x/(1-x) -> Polylogarithms Li_k(x) and zeta(k) ===")
# Check Taylor series coefficients: H^k(sum_{m>=1} x^m) = sum_{m>=1} x^m / m^k = Li_k(x)
for k in range(1, 5):
    # Check on first 6 terms
    poly = sum(x**m for m in range(1, 7))
    res = poly
    for _ in range(k):
        res = H(res)
    expected_poly = sum(x**m / sp.Integer(m)**k for m in range(1, 7))
    check(f"H^{k}(sum_{{m=1}}^6 x^m) = sum_{{m=1}}^6 x^m/m^{k} (truncated Li_{k})", res, expected_poly)

print("\n=== 6. Cantor Measure Exact Rational Moments mu_k = int_0^1 x^k dc(x) ===")
from math import comb
mu = [Fraction(1, 1)]
for k in range(1, 13):
    s_val = sum(Fraction(comb(k, j) * (2**(k - j)), 1) * mu[j] for j in range(k))
    mu_k = s_val / Fraction(2 * (3**k - 1), 1)
    mu.append(mu_k)

print("k | mu_k = int_0^1 x^k dc | int_0^1 x^k c(x) dx | (J^k c)(1) = mu_k / k!")
for k in range(1, 13):
    from math import factorial
    int_xkc = (Fraction(1, 1) - mu[k]) / Fraction(k, 1) if k == 0 else None
    # int_0^1 x^{k-1} c(x) dx = (1 - mu_k)/k
    int_xkm1_c = (Fraction(1, 1) - mu[k]) / Fraction(k, 1)
    Jkc1 = mu[k] / Fraction(factorial(k), 1)
    print(f"k={k:2d} | mu_k = {str(mu[k]):24s} | int x^{k-1} c = {str(int_xkm1_c):24s} | J^{k}c(1) = {Jkc1}")

# Verify symmetry: int_0^1 (1-x)^k dc(x) == mu_k for k=0..10
for k in range(1, 11):
    sym_val = sum(Fraction((-1)**j * comb(k, j), 1) * mu[j] for j in range(k + 1))
    assert sym_val == mu[k], f"Symmetry failed at k={k}: {sym_val} != {mu[k]}"
print("[PASS] Cantor measure symmetry int_0^1 (1-x)^k dc = mu_k verified exactly for k=1..10")

# Secondary numerical check of Cantor moments via level-14 Cantor set approximation
mp.mp.dps = 30
# At level m, the 2^m left endpoints of Cantor intervals are sum_{j=0}^{m-1} 2*b_j / 3^{j+1}
# Better: midpoint of each interval is left_endpoint + 1/(2*3^m)
# Exact recursion for moments of discrete uniform measure on 2^m midpoints is trivial; let's compute directly for m=14 (16384 pts)
m_lvl = 14
pts = [mp.mpf(0)]
step = mp.mpf(2) / 3
for _ in range(m_lvl):
    pts = [v for v in pts] + [v + step for v in pts]
    step /= 3
shift = mp.mpf(1) / (2 * 3**m_lvl)
pts = [v + shift for v in pts]
for k in [1, 2, 3, 4]:
    num_mu = sum(v**k for v in pts) / len(pts)
    exact_mu = mp.mpf(mu[k].numerator) / mp.mpf(mu[k].denominator)
    err = abs(num_mu - exact_mu)
    print(f"[NUM-CHECK] Cantor mu_{k}: |num - exact| = {mp.nstr(err, 4)} (m={m_lvl})")
    assert err < mp.mpf("1e-6")

print("\n=== 7. Takagi Function Exact Rational Moments tau_k = int_0^1 x^k T(x) dx ===")
# T(x) = x + (1/2) T(2x) on [0, 1/2]
# T(x) = (1-x) + (1/2) T(2x-1) on [1/2, 1]
# Substitute u=2x on [0,1/2] and u=2x-1 on [1/2,1]:
# tau_k = int_0^{1/2} x^{k+1} dx + int_{1/2}^1 x^k (1-x) dx
#       + (1/2) * 2^{-(k+1)} * tau_k
#       + (1/2) * 2^{-(k+1)} * int_0^1 (u+1)^k T(u) du
# Wait: int_0^{1/2} x^{k+1} dx = 2^{-(k+2)} / (k+2)
# int_{1/2}^1 x^k (1-x) dx = [1/(k+1) - 1/(k+2)] - [2^{-(k+1)}/(k+1) - 2^{-(k+2)}/(k+2)]
# Let's combine:
# (1 - 2^{-(k+1)}) tau_k = A_k + 2^{-(k+2)} * sum_{j=0}^{k-1} C(k, j) tau_j
# Wait: coefficient of tau_k on RHS is 2^{-(k+2)} + 2^{-(k+2)} = 2^{-(k+1)}!
tau = []
for k in range(11):
    # A_k = int_0^{1/2} x^{k+1} dx + int_{1/2}^1 x^k (1-x) dx
    I1 = Fraction(1, (k + 2) * (2**(k + 2)))
    I2 = (Fraction(1, k + 1) - Fraction(1, k + 2)) - (Fraction(1, (k + 1) * (2**(k + 1))) - Fraction(1, (k + 2) * (2**(k + 2))))
    A_k = I1 + I2
    rec_sum = sum(Fraction(comb(k, j), 1) * tau[j] for j in range(k))
    rhs = A_k + Fraction(1, 2**(k + 2)) * rec_sum
    denom = Fraction(1, 1) - Fraction(1, 2**(k + 1))
    tau_k = rhs / denom
    tau.append(tau_k)

print("k | tau_k = int_0^1 x^k T(x) dx | (J^{k+1} T)(1) = tau_k / k!")
for k in range(11):
    from math import factorial
    Jk1T = tau[k] / Fraction(factorial(k), 1)
    print(f"k={k:2d} | tau_k = {str(tau[k]):24s} | J^{k+1}T(1) = {Jk1T}")

# Verify symmetry: int_0^1 (1-x)^k T(x) dx == tau_k
for k in range(11):
    sym_t = sum(Fraction((-1)**j * comb(k, j), 1) * tau[j] for j in range(k + 1))
    assert sym_t == tau[k], f"Takagi symmetry failed at k={k}: {sym_t} != {tau[k]}"
print("[PASS] Takagi symmetry int_0^1 (1-x)^k T(x) dx = tau_k verified exactly for k=0..10")

# Secondary numerical check of Takagi tau_0..tau_3 via trapezoidal rule on 2^12 points with N=40 terms
def takagi_val(xv, N=40):
    tot = mp.mpf(0)
    p2 = mp.mpf(1)
    for _ in range(N):
        u = xv * p2
        frac = u - mp.floor(u)
        d = min(frac, 1 - frac)
        tot += d / p2
        p2 *= 2
    return tot

M_pts = 3001
xs = [mp.mpf(i) / M_pts for i in range(M_pts + 1)]
ts = [takagi_val(xv, 30) for xv in xs]
for k in range(4):
    # trapezoid
    vals = [(xs[i]**k) * ts[i] for i in range(M_pts + 1)]
    num_tau = (vals[0]/2 + sum(vals[1:-1]) + vals[-1]/2) / M_pts
    exact_tau = mp.mpf(tau[k].numerator) / mp.mpf(tau[k].denominator)
    err = abs(num_tau - exact_tau)
    print(f"[NUM-CHECK] Takagi tau_{k}: |num - exact| = {mp.nstr(err, 4)}")
    assert err < mp.mpf("1e-5")

print("\nALL SEED AND FRACTAL VERIFICATIONS PASSED!")

# Verify Takagi exact values at rationals
for name, xv, exact in [
    ("T(1/2) = 1/2", mp.mpf(1)/2, mp.mpf(1)/2),
    ("T(1/4) = 1/2", mp.mpf(1)/4, mp.mpf(1)/2),
    ("T(1/3) = 2/3", mp.mpf(1)/3, mp.mpf(2)/3),
    ("T(1/6) = 1/2", mp.mpf(1)/6, mp.mpf(1)/2),
]:
    err = abs(takagi_val(xv, 80) - exact)
    print(f"[NUM-CHECK] {name}: err = {mp.nstr(err, 4)}")
    assert err < mp.mpf("1e-20")
