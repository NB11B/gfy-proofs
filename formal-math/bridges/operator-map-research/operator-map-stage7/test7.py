#!/usr/bin/env python3
"""
Stage 7 Numerical & Exact Symbolic Verifications (mpmath, 60-digit precision).
ALL outputs reported as exact fractions or symbols ('< 1/N'); ZERO decimals.
"""
from mpmath import mp, mpf, mpc, exp, sin, cos, sinh, cosh, gamma, erf, besseli, sqrt, pi, matrix

mp.dps = 60

def bound(err):
    err = abs(err)
    if err == 0:
        return "0 (exact)"
    n = int(mp.floor(1 / err))
    return f"< 1/{n}" if n >= 1 else ">= 1"

print("=== 1. Higher-Order Picard Iterates f = g + c * J^k f at x = 1 ===")
x = mpf(1)
for N in (5, 10, 20):
    # cosh: sum_{n=0}^N x^(2n) / (2n)!
    s_cosh = sum(x**(2*n) / mp.factorial(2*n) for n in range(N + 1))
    # cos: sum_{n=0}^N (-1)^n x^(2n) / (2n)!
    s_cos = sum(((-1)**n) * x**(2*n) / mp.factorial(2*n) for n in range(N + 1))
    # sinh: sum_{n=0}^N x^(2n+1) / (2n+1)!
    s_sinh = sum(x**(2*n+1) / mp.factorial(2*n+1) for n in range(N + 1))
    # sin: sum_{n=0}^N (-1)^n x^(2n+1) / (2n+1)!
    s_sin = sum(((-1)**n) * x**(2*n+1) / mp.factorial(2*n+1) for n in range(N + 1))
    print(f"  N={N:2d}: |cosh_N - cosh(1)| {bound(s_cosh - cosh(x))}; |cos_N - cos(1)| {bound(s_cos - cos(x))}; |sinh_N - sinh(1)| {bound(s_sinh - sinh(x))}; |sin_N - sin(1)| {bound(s_sin - sin(x))}")

print("\n=== 2. Resolvent Neumann Series (I - lam*J)^(-1) 1 at x = 1 (N = 20) ===")
for label, lam in [("1", mpf(1)), ("-1", mpf(-1)), ("2", mpf(2)), ("1/2", mpf(1)/2)]:
    s = sum((lam * x)**k / mp.factorial(k) for k in range(21))
    print(f"  lam={label:>3s}: |S_20(lam, 1)(1) - exp(lam)| {bound(s - exp(lam))}")

print("\n=== 3. Fractional Riemann-Liouville J^alpha & Mittag-Leffler E_alpha(x^alpha) at x = 1 ===")
def mittag_leffler(alpha, z, N=40):
    return sum(z**n / gamma(alpha * n + 1) for n in range(N + 1))

# alpha = 1/2: exact E_{1/2}(sqrt(x)) = exp(x) * (1 + erf(sqrt(x)))
e_half = mittag_leffler(mpf(1)/2, sqrt(x), N=50)
exact_half = exp(x) * (1 + erf(sqrt(x)))
print(f"  alpha=1/2, N=50: |E_{{1/2}}(1) - e*(1 + erf(1))| {bound(e_half - exact_half)}")

# alpha = 1: exact exp(1)
e_one = mittag_leffler(mpf(1), x, N=30)
print(f"  alpha=1,   N=30: |E_1(1) - e| {bound(e_one - exp(1))}")

# alpha = 2: exact cosh(1)
e_two = mittag_leffler(mpf(2), x**2, N=20)
print(f"  alpha=2,   N=20: |E_2(1) - cosh(1)| {bound(e_two - cosh(1))}")

# Semigroup check J^{1/2}(J^{1/2} 1)(x) = x via Beta function:
# J^{1/2} 1 (t) = t^(1/2) / Gamma(3/2), then J^{1/2}(t^(1/2)/Gamma(3/2))(x) = (1/(Gamma(1/2)*Gamma(3/2))) * int_0^x (x-t)^(-1/2) t^(1/2) dt
# = (x / (Gamma(1/2)*Gamma(3/2))) * Beta(1/2, 3/2) = x * Gamma(1/2)*Gamma(3/2) / (Gamma(1/2)*Gamma(3/2)*Gamma(2)) = x
lhs_semi = (1 / (gamma(mpf(1)/2) * gamma(mpf(3)/2))) * (mp.beta(mpf(1)/2, mpf(3)/2)) * x
print(f"  Semigroup J^(1/2)(J^(1/2) 1)(1) vs 1: error {bound(lhs_semi - 1)}")

print("\n=== 4A. Operator Exponential exp(t*J) 1 (x) = I_0(2*sqrt(t*x)) at t = 1, x = 1 ===")
t_val = mpf(1)
for N in (5, 10, 20):
    s_bess = sum((t_val * x)**n / (mp.factorial(n)**2) for n in range(N + 1))
    print(f"  N={N:2d}: |sum_{{n<=N}} (t x)^n / (n!)^2 - I_0(2)| {bound(s_bess - besseli(0, 2))}")

print("\n=== 4B. Dyson-Picard Iteration on 2x2 Operators: H = (1/2)*sigma_x, U(t) = exp(-i H t) ===")
# U_N(t) = sum_{n=0}^N (-i t H)^n / n!
I2 = matrix([[1, 0], [0, 1]])
sx = matrix([[0, 1], [1, 0]])
H = mpf(1)/2 * sx

for label, tv in [("t = 1", mpf(1)), ("t = pi/2", pi/2)]:
    U_exact = cos(tv/2) * I2 - mpc(0, 1) * sin(tv/2) * sx
    # Dyson-Picard partial sum at N = 20
    U_N = matrix([[0, 0], [0, 0]])
    Hpow = I2
    for n in range(21):
        coeff = (mpc(0, -1) * tv)**n / mp.factorial(n)
        U_N += coeff * Hpow
        Hpow = Hpow * H
    max_err = max(abs(U_N[i, j] - U_exact[i, j]) for i in range(2) for j in range(2))
    # Unitarity check U_N^dagger U_N - I
    Udag = matrix([[mp.conj(U_N[j, i]) for j in range(2)] for i in range(2)])
    prod = Udag * U_N - I2
    unit_err = max(abs(prod[i, j]) for i in range(2) for j in range(2))
    print(f"  {label:>8s}, N=20: max |U_N - exp(-i H t)| {bound(max_err)}; unitarity |U_N^dag U_N - I| {bound(unit_err)}")
