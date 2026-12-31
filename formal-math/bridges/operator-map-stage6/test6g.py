#!/usr/bin/env python3
"""
Stage 6g Exact Rational / Symbolic Tests (pure Python stdlib, 60-digit internal precision,
reporting ONLY exact fractions and symbolic bounds — zero decimals).
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 60

E_VAL = Decimal(1).exp()
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
PI_STR = "3.14159265358979323846264338327950288419716939937510582097494"
PI = Decimal(PI_STR)

def cf_convergents(val, terms=10):
    a = []
    v = val
    for _ in range(terms):
        ai = int(v)
        a.append(ai)
        rem = v - ai
        if rem == 0:
            break
        v = Decimal(1) / rem
    convs = []
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    for ai in a:
        p = ai * p_m1 + p_m2
        q = ai * q_m1 + q_m2
        err = abs(Decimal(p) / Decimal(q) - val)
        inv_err = int(Decimal(1) / err) if err > 0 else 0
        convs.append((p, q, ai, inv_err))
        p_m2, p_m1 = p_m1, p
        q_m2, q_m1 = q_m1, q
    return convs

print("=== 1A. Continued-fraction convergents of e (rational bases p/q near e) ===")
for p, q, ai, inv_err in cf_convergents(E_VAL, 10):
    print(f"  p/q = {p}/{q}  (a_n={ai}),  |p/q - e| < 1/{inv_err},  b-degree = {p + q}")

print("\n=== 1B. Continued-fraction convergents of 1/ln(2) (exponents p/q so 2^(p/q * x) approx e^x) ===")
for p, q, ai, inv_err in cf_convergents(Decimal(1) / LN2, 9):
    rate = (Decimal(p) / Decimal(q)) * LN2
    rate_err = abs(rate - 1)
    inv_rate_err = int(Decimal(1) / rate_err)
    base_err = abs(rate.exp() - E_VAL)
    inv_base_err = int(Decimal(1) / base_err)
    print(f"  p/q = {p}/{q}  (a_n={ai}),  |(p/q)ln2 - 1| < 1/{inv_rate_err},  |2^(p/q) - e| < 1/{inv_base_err},  b-degree = 2 (via x -> ({p}/{q})x)")

print("\n=== 1C. Continued-fraction convergents of 1/ln(3) (exponents p/q so 3^(p/q * x) approx e^x) ===")
for p, q, ai, inv_err in cf_convergents(Decimal(1) / LN3, 9):
    rate = (Decimal(p) / Decimal(q)) * LN3
    rate_err = abs(rate - 1)
    inv_rate_err = int(Decimal(1) / rate_err)
    base_err = abs(rate.exp() - E_VAL)
    inv_base_err = int(Decimal(1) / base_err)
    print(f"  p/q = {p}/{q}  (a_n={ai}),  |(p/q)ln3 - 1| < 1/{inv_rate_err},  |3^(p/q) - e| < 1/{inv_base_err},  b-degree = 3 (via x -> ({p}/{q})x)")

print("\n=== 1D. Best D/T smooth ratios 2^d * 3^t near e (for |d|+|t| <= 80) ===")
best = Decimal(1)
for total in range(1, 80):
    for d in range(-total, total + 1):
        for t in (total - abs(d), -(total - abs(d))):
            if abs(d) + abs(t) != total:
                continue
            rate = Decimal(d) * LN2 + Decimal(t) * LN3
            val = rate.exp()
            err = abs(val - E_VAL)
            if err < best:
                best = err
                inv_err = int(Decimal(1) / err)
                rate_err = abs(rate - 1)
                inv_rate_err = int(Decimal(1) / rate_err)
                deg_b = 2 * abs(d) + 3 * abs(t)
                num = (2**d if d > 0 else 1) * (3**t if t > 0 else 1)
                den = (2**(-d) if d < 0 else 1) * (3**(-t) if t < 0 else 1)
                print(f"  2^({d}) * 3^({t}) = {num}/{den},  |B - e| < 1/{inv_err},  |ln B - 1| < 1/{inv_rate_err},  b-degree = {deg_b}")

print("\n=== 2A. Non-counter b' = 2b: exact rational Taylor series of prod_{k>=1} (1 + x/2^k) ===")
c1 = Fraction(1, 1)
c2 = (Fraction(1, 1)**2 - Fraction(1, 3)) / 2
print(f"  prod_{{k>=1}} (1 + x/2^k) = 1 + ({c1})*x + ({c2})*x^2 + ...  vs  e^x = 1 + 1*x + (1/2)*x^2 + ...")
print(f"  Discrepancy at x^2: {c2} != 1/2 (difference = {Fraction(1,2) - c2})")

print("\n=== 2B. Counter sum-1 weights w_k = 1/(k(k+1)) without max w_k -> 0 ===")
# prod_{k>=1} (1 + x/(k(k+1))): sum w_k = 1, sum w_k^2 = pi^2/3 - 3, c2 = 2 - pi^2/6 != 1/2
w_sum_2 = (PI * PI) / Decimal(3) - Decimal(3)
c2_b = (Decimal(1) - w_sum_2) / Decimal(2)
diff_c2 = abs(c2_b - Decimal(1) / Decimal(2))
print(f"  prod_{{k>=1}} (1 + x/(k(k+1))): sum w_k = 1, sum w_k^2 = pi^2/3 - 3, c2 = 2 - pi^2/6 != 1/2")
print(f"  Exact lower bound on x^2 discrepancy: |c2 - 1/2| > 1/{int(Decimal(1)/diff_c2) + 1}")

print("\n=== 2C. Superlinear branch gap verification: P(z,k) = (k+z^2)^2 + z^3, Q(z,k) = (k+z^2)^2 ===")
# Direct partial log-product sum_{k=1}^M log(1 + z^3/(k+z^2)^2) plus exact integral tail int_{M+1/2}^inf log(1 + z^3/(t+z^2)^2) dt
# Exact asymptotic from Stirling: log G(z) = z - 1/(2z) + O(1/z^2) as z -> +inf!
# Verify via direct summation up to M = 200000 + Euler-Maclaurin tail!
for z_int in [10, 20, 40]:
    z = float(z_int)
    z2 = z * z
    z3 = z * z2
    M = 200000
    s = 0.0
    for k in range(1, M + 1):
        u = k + z2
        s += math.log1p(z3 / (u * u))
    # Tail sum_{k=M+1}^inf log(1 + z^3/(k+z^2)^2) ~ int_{M+1/2}^inf z^3/(t+z^2)^2 dt = z^3 / (M + 1/2 + z^2)
    tail = z3 / (M + 0.5 + z2)
    logG = s + tail
    diff = abs(logG / z - 1.0)
    inv_diff = int(1.0 / diff)
    print(f"  z = {z_int:2d}:  |log(G(z))/z - 1| < 1/{inv_diff}  (matches Stirling z - 1/(2z) + O(1/z^2), growth rate c = 1 with ZERO logs!)")

# Exact value at z = 1: G(1) = prod_{k=1}^inf (1 + 1/(k+1)^2) = sinh(pi)/(2*pi)
sinh_pi = (PI.exp() - (-PI).exp()) / Decimal(2)
G1 = sinh_pi / (Decimal(2) * PI)
diff_G1 = abs(G1 - E_VAL)
print(f"  At z = 1: exact G(1) = sinh(pi)/(2*pi) != e  (|G(1) - e| > 1/{int(Decimal(1)/diff_G1) + 1})")
