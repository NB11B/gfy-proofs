#!/usr/bin/env python3
"""Exact symbolic/Fraction verification script for EXP_RULE.md (Part B).
All values are exact Fractions or exact SymPy expressions — zero decimals.
"""
from fractions import Fraction
from math import factorial
import sympy as sp

print("=== 1. Exact two-variable n-dependent Taylor rule ===")
x = sp.Symbol("x")
t = sp.Integer(1)
s = sp.Integer(1)
for n in range(1, 13):
    t = sp.simplify(t * x / n)
    s = sp.expand(s + t)
    expected = sum(x**k / sp.factorial(k) for k in range(n + 1))
    assert sp.simplify(s - expected) == 0, f"Mismatch at n={n}"
print("Taylor 2-var rule (t_{n+1}=t_n*x/(n+1), s_{n+1}=s_n+t_{n+1}) verified identically through n=12.")

# Check exact fractional values at x = 1 and x = 1/2
for xval in [Fraction(1, 1), Fraction(1, 2)]:
    tv, sv = Fraction(1, 1), Fraction(1, 1)
    for n in range(1, 10):
        tv = tv * xval / Fraction(n, 1)
        sv = sv + tv
    exact_sum = sum(xval**k / Fraction(factorial(k), 1) for k in range(10))
    assert sv == exact_sum
    print(f"  At x={xval}, s_9 = {sv}")

print("\n=== 2. Without 1/(n+1): autonomous 2-var rule gives geometric series 1/(1-x) ===")
t_g = sp.Integer(1)
s_g = sp.Integer(1)
for n in range(1, 10):
    t_g = sp.expand(t_g * x)
    s_g = sp.expand(s_g + t_g)
    assert sp.simplify(s_g - (1 - x**(n + 1)) / (1 - x)) == 0
print("Without 1/(n+1): s_n = (1 - x^{n+1})/(1 - x) -> 1/(1 - x) (rational), verified through n=9.")

print("\n=== 3. Autonomous 2-var rational map CAN generate individual terms x^n/n! ===")
# u_{n+1} = u_n * x / v_n, v_{n+1} = v_n + 1, (u_0, v_0) = (1, 1)
u, v = sp.Integer(1), sp.Integer(1)
for n in range(1, 11):
    u, v = sp.simplify(u * x / v), v + 1
    assert sp.simplify(u - x**n / sp.factorial(n)) == 0
print("Autonomous 2-var (u', v') = (u*x/v, v+1) produces u_n = x^n/n! (terms only, no sum), verified through n=10.")

print("\n=== 4. Autonomous 3-var rational map gives Taylor partial sums -> e^x ===")
# (t', s', c') = (t*x*c, s + t*x*c, c/(1+c)) with (t_0, s_0, c_0) = (1, 1, 1)
# Note c_n = 1/(n+1), so t_{n+1} = t_n * x / (n+1)
t3, s3, c3 = sp.Integer(1), sp.Integer(1), sp.Integer(1)
for n in range(1, 11):
    t_next = sp.simplify(t3 * x * c3)
    s_next = sp.expand(s3 + t_next)
    c_next = sp.simplify(c3 / (1 + c3))
    t3, s3, c3 = t_next, s_next, c_next
    expected = sum(x**k / sp.factorial(k) for k in range(n + 1))
    assert sp.simplify(s3 - expected) == 0
    assert sp.simplify(c3 - sp.Rational(1, n + 1)) == 0
print("Autonomous 3-var (t*x*c, s+t*x*c, c/(1+c)) produces exact Taylor partial sums & c_n=1/(n+1), verified through n=10.")

print("\n=== 5. Autonomous linear/affine m-var map Cayley-Hamilton verification ===")
# Example 2-var affine map where v_n DIVERGES (v_{n+1} = 2 v_n + 1) while u_n converges!
# u_{n+1} = (1/2) u_n + 0*v_n + x  (decoupled) or coupled in non-trivial basis:
# Let A = [[1/2, 0], [1, 2]] in eigenbasis, conjugated by P = [[1, 1], [0, 1]]:
# Even simpler: check directly on a 2x2 symbolic matrix A(x) that (E-1)^k Q(E) u_n = 0
# implies L(x) = w_0(x) / Q(1)(x) in Q(x).
a11, a12, a21, a22, b1, b2 = sp.symbols("a11 a12 a21 a22 b1 b2")
A = sp.Matrix([[a11, a12], [a21, a22]])
b = sp.Matrix([b1, b2])
Atilde = sp.Matrix([[a11, a12, b1], [a21, a22, b2], [0, 0, 1]])
E = sp.Symbol("E")
charpoly = sp.factor(Atilde.charpoly(E).as_expr())
print("Block matrix Atilde charpoly:", charpoly)
# Verify Cayley-Hamilton: charpoly(Atilde) == 0
p_coeffs = sp.Poly(charpoly, E).all_coeffs()
M_sum = sp.zeros(3, 3)
deg = len(p_coeffs) - 1
for idx, cf in enumerate(p_coeffs):
    M_sum += cf * (Atilde ** (deg - idx))
assert sp.simplify(M_sum) == sp.zeros(3, 3)
print("Cayley-Hamilton for augmented 3x3 affine block matrix verified identically.")

print("\n=== 6. Operator resolvent: Fix(1; J) = e^x vs Fix(1; Mx) = 1/(1-x) vs Fix(1; Jq) = e_q(x) ===")
def op_J(poly, N):
    # (J sum c_n x^n) = sum c_n x^{n+1}/(n+1)
    out = [Fraction(0, 1)] * N
    for n in range(N - 1):
        out[n + 1] = poly[n] / Fraction(n + 1, 1)
    return out

def op_Mx(poly, N):
    out = [Fraction(0, 1)] * N
    for n in range(N - 1):
        out[n + 1] = poly[n]
    return out

def op_Jq(poly, q, N):
    out = [Fraction(0, 1)] * N
    for n in range(N - 1):
        out[n + 1] = poly[n] * (1 - q) / (1 - q**(n + 1))
    return out

N = 20
one = [Fraction(1 if n == 0 else 0, 1) for n in range(N)]

# Neumann series sum_{k=0}^{N-1} A^k(1)
def neumann(op_fn, seed, N):
    cur = list(seed)
    acc = list(seed)
    for _ in range(N - 1):
        cur = op_fn(cur)
        acc = [acc[i] + cur[i] for i in range(N)]
    return acc

exp_c = neumann(lambda p: op_J(p, N), one, N)
geom_c = neumann(lambda p: op_Mx(p, N), one, N)
eq_c = neumann(lambda p: op_Jq(p, Fraction(1, 2), N), one, N)

assert all(exp_c[n] == Fraction(1, factorial(n)) for n in range(N))
assert all(geom_c[n] == Fraction(1, 1) for n in range(N))
# q-exponential: c_n = (1-q)^n / prod_{k=1}^n (1-q^k)
q = Fraction(1, 2)
denom = Fraction(1, 1)
for n in range(N):
    if n > 0:
        denom *= (1 - q**n)
    assert eq_c[n] == ((1 - q)**n) / denom
print(f"Neumann resolvents verified identically to N={N}:")
print(f"  Fix(1; Mx) = (I-Mx)^(-1)(1): c_0..c_5 = {[str(x) for x in geom_c[:6]]}")
print(f"  Fix(1; J)  = (I-J)^(-1)(1) : c_0..c_5 = {[str(x) for x in exp_c[:6]]}")
print(f"  Fix(1; J_1/2)              : c_0..c_5 = {[str(x) for x in eq_c[:6]]}")

print("\n=== 7. Continued fraction / Pade convergents for e^x need unbounded (2n-1) clock ===")
# For e^x: standard Padé [n/n] denominators/numerators satisfy:
# P_n(x) = (2n-1) P_{n-1}(x) + (x^2/4) P_{n-2}(x) ... wait check exact recurrence for e^x Pade [n/n]:
# Actually for tanh(x/2) = (e^x - 1)/(e^x + 1), Lambert's CF is x/2 / (1 + (x/2)^2 / (3 + (x/2)^2 / (5 + ...)))
# So A_n = (2n-1) A_{n-1} + (x^2/4) A_{n-2}, B_n = (2n-1) B_{n-1} + (x^2/4) B_{n-2}, and e^x ~ (B_n + A_n)/(B_n - A_n)!
A_prev2, A_prev1 = sp.Integer(0), x / 2
B_prev2, B_prev1 = sp.Integer(1), sp.Integer(1)
for n in range(2, 7):
    A_cur = sp.expand((2*n - 1) * A_prev1 + (x**2 / 4) * A_prev2)
    B_cur = sp.expand((2*n - 1) * B_prev1 + (x**2 / 4) * B_prev2)
    approx = sp.series((B_cur + A_cur) / (B_cur - A_cur), x, 0, 2*n + 1).removeO()
    exp_s = sum(x**k / sp.factorial(k) for k in range(2*n + 1))
    assert sp.simplify(approx - exp_s) == 0, f"Pade mismatch at n={n}"
    A_prev2, A_prev1 = A_prev1, A_cur
    B_prev2, B_prev1 = B_prev1, B_cur
print("Lambert CF / diagonal [n/n] Pade recurrence for e^x verified identically through n=6 (matches e^x to x^{12}).")
print("ALL CHECKS PASSED.")
