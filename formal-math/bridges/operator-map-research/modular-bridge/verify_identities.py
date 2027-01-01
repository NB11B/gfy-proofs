#!/usr/bin/env python3
"""Part 1: Exact Hauptmodul linearization for modular forms and quasimodular E2.
All arithmetic is exact (Python Fractions / SymPy Rationals). Zero decimals."""
import sys
import time
from fractions import Fraction
import sympy as sp

# --- Fast exact power series arithmetic over Q (lists of Fraction) ---
def ps_add(a, b, N):
    return [a[i] + b[i] for i in range(N)]

def ps_sub(a, b, N):
    return [a[i] - b[i] for i in range(N)]

def ps_scale(a, c, N):
    return [a[i] * c for i in range(N)]

def ps_mul(a, b, N):
    out = [Fraction(0)] * N
    for i in range(N):
        ai = a[i]
        if ai:
            for j in range(N - i):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
    return out

def ps_inv(a, N):
    assert a[0] != 0
    inv0 = Fraction(1) / a[0]
    out = [Fraction(0)] * N
    out[0] = inv0
    for n in range(1, N):
        s = Fraction(0)
        for k in range(1, n + 1):
            if a[k]:
                s += a[k] * out[n - k]
        out[n] = -s * inv0
    return out

def ps_deriv(a, N):
    return [a[i + 1] * (i + 1) if i + 1 < len(a) else Fraction(0) for i in range(N)]

def ps_theta(a, N):
    """q * d/dq"""
    return [a[i] * i for i in range(N)]

def ps_compose(f, g, N):
    """Compute f(g(t)) mod t^N where g[0] == 0."""
    assert g[0] == 0
    # Horner's method
    res = [Fraction(0)] * N
    res[0] = f[N - 1]
    for k in range(N - 2, -1, -1):
        res = ps_mul(res, g, N)
        res[0] += f[k]
    return res

def ps_revert(g, N):
    """Compute h(t) such that g(h(t)) = t mod t^N, where g[0] = 0, g[1] != 0."""
    assert g[0] == 0 and g[1] != 0
    # Newton's method or term-by-term
    # Term-by-term: h[1] = 1/g[1]. Maintain powers of h.
    h = [Fraction(0)] * N
    inv1 = Fraction(1) / g[1]
    h[1] = inv1
    # Maintain h_pows[k] = h^k mod t^N incrementally? Even simpler: Newton's method!
    # Actually for N ~ 80-120, Newton's method is O(N^2 log N) vs O(N^3).
    # Let's use Newton: h_{k+1} = h_k - (g(h_k) - t) / g'(h_k)
    gp = ps_deriv(g, N)
    m = 2
    while m < N:
        m2 = min(2 * m, N)
        gh = ps_compose(g[:m2], h[:m2], m2)
        diff = gh[:]
        diff[1] -= Fraction(1)
        gph = ps_compose(gp[:m2], h[:m2], m2)
        step = ps_mul(diff, ps_inv(gph, m2), m2)
        for i in range(m2):
            h[i] -= step[i]
        m = m2
    return h

def make_eisenstein(k, N):
    """E_2, E_4, E_6 as exact Fraction lists of length N."""
    coeffs = {2: Fraction(-24), 4: Fraction(240), 6: Fraction(-504)}
    c = coeffs[k]
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for d in range(1, N):
        dk = d ** (k - 1)
        for m in range(d, N, d):
            out[m] += c * dk
    return out

def make_2F1(a, b, c, N):
    """2F1(a, b; c; t) as exact Fraction list of length N."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (a + n - 1) * (b + n - 1) / ((c + n - 1) * n)
    return out

def make_binomial_series(alpha, N):
    """(1 - t)^alpha as exact Fraction list of length N."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (alpha - n + 1) * Fraction(-1, n)
    return out

t0 = time.time()
N = 65  # fast initial check on 65 terms
E2 = make_eisenstein(2, N)
E4 = make_eisenstein(4, N)
E6 = make_eisenstein(6, N)
E4_3 = ps_mul(ps_mul(E4, E4, N), E4, N)
E6_2 = ps_mul(E6, E6, N)
Delta = [Fraction(E4_3[i] - E6_2[i], 1728) for i in range(N)]

# t(q) = 1728 * Delta / E4^3 = 1 - E6^2 / E4^3
t_of_q = ps_mul([Fraction(1728) * d for d in Delta], ps_inv(E4_3, N), N)
print(f"t(q) first 6 coeffs: {t_of_q[:6]}")

# Revert t(q) -> q(t)
q_of_t = ps_revert(t_of_q, N)
print(f"q(t) first 6 coeffs: {q_of_t[:6]}")

# Verify t(q(t)) == t
check_rev = ps_compose(t_of_q, q_of_t, N)
assert check_rev[1] == 1 and all(check_rev[i] == 0 for i in range(N) if i != 1), "Reversion failed!"
print(f"Series reversion verified on N={N} terms in {time.time()-t0:.2f}s")

# Express E4(t), E6(t), Delta(t), E2(t) via q(t)
E4_t = ps_compose(E4, q_of_t, N)
E6_t = ps_compose(E6, q_of_t, N)
Delta_t = ps_compose(Delta, q_of_t, N)
E2_t = ps_compose(E2, q_of_t, N)

# Check theoretical formulas via y(t) = 2F1(1/12, 5/12; 1; t)
y = make_2F1(Fraction(1, 12), Fraction(5, 12), Fraction(1), N)
y2 = ps_mul(y, y, N)
y4 = ps_mul(y2, y2, N)
y6 = ps_mul(y4, y2, N)
y12 = ps_mul(y6, y6, N)
sqrt_1mt = make_binomial_series(Fraction(1, 2), N)

assert E4_t == y4, "E4(t) != y^4"
print(f"[VERIFIED N={N}] E4(t) == 2F1(1/12, 5/12; 1; t)^4")

E6_theory = ps_mul(sqrt_1mt, y6, N)
assert E6_t == E6_theory, "E6(t) != (1-t)^(1/2) y^6"
print(f"[VERIFIED N={N}] E6(t) == (1-t)^(1/2) * 2F1(1/12, 5/12; 1; t)^6")

Delta_theory = [Fraction(0)] + [y12[i - 1] * Fraction(1, 1728) for i in range(1, N)]
assert Delta_t == Delta_theory, "Delta(t) != (t/1728) y^12"
print(f"[VERIFIED N={N}] Delta(t) == (t/1728) * 2F1(1/12, 5/12; 1; t)^12")

# E2(t) = (1-t)^(1/2) * (12 t y y' + y^2)
yp = ps_deriv(y, N)
yyp = ps_mul(y, yp, N)
tyyp = [Fraction(0)] + [yyp[i - 1] * 12 for i in range(1, N)]
E2_theory = ps_mul(sqrt_1mt, ps_add(tyyp, y2, N), N)
assert E2_t == E2_theory, "E2(t) != (1-t)^(1/2) * (12 t y y' + y^2)"
print(f"[VERIFIED N={N}] E2(t) == (1-t)^(1/2) * (12 t y y' + y^2)")

# Verify theta_q(t) = t * E6 / E4
theta_t_q = ps_theta(t_of_q, N)
rhs_theta_t = ps_mul(t_of_q, ps_mul(E6, ps_inv(E4, N), N), N)
assert theta_t_q == rhs_theta_t, "theta_q(t) != t E6 / E4"
print(f"[VERIFIED N={N}] theta_q(t) == t * E6 / E4")

# Now check level-4 Hauptmodul lambda(q_J) where q_J = e^(pi i tau) = q^(1/2)
# theta3(q_J) = 1 + 2 sum_{n>=1} q_J^(n^2)
# theta4(q_J) = 1 + 2 sum_{n>=1} (-1)^n q_J^(n^2)
# theta2(q_J)^4 = theta3^4 - theta4^4
th3 = [Fraction(0)] * N
th4 = [Fraction(0)] * N
th3[0] = Fraction(1)
th4[0] = Fraction(1)
n = 1
while n * n < N:
    th3[n * n] = Fraction(2)
    th4[n * n] = Fraction(2 if n % 2 == 0 else -2)
    n += 1
th3_2 = ps_mul(th3, th3, N)
th3_4 = ps_mul(th3_2, th3_2, N)
th4_2 = ps_mul(th4, th4, N)
th4_4 = ps_mul(th4_2, th4_2, N)
th2_4 = ps_sub(th3_4, th4_4, N)
lam_of_qJ = ps_mul(th2_4, ps_inv(th3_4, N), N)
print(f"lambda(q_J) first 6 coeffs: {lam_of_qJ[:6]}")
qJ_of_lam = ps_revert(lam_of_qJ, N)
print(f"q_J(lambda) first 6 coeffs: {qJ_of_lam[:6]}")

th3_2_lam = ps_compose(th3_2, qJ_of_lam, N)
y_lam = make_2F1(Fraction(1, 2), Fraction(1, 2), Fraction(1), N)
assert th3_2_lam == y_lam, "theta3^2(lambda) != 2F1(1/2, 1/2; 1; lambda)"
print(f"[VERIFIED N={N}] theta3^2(lambda) == 2F1(1/2, 1/2; 1; lambda)")

# Verify theta_{q_J}(lambda) = lambda(1-lambda) theta3^4
# Wait: theta_{q_J} = q_J d/dq_J = 2 q d/dq = 2 theta_q.
theta_lam_qJ = ps_theta(lam_of_qJ, N)
one_m_lam = [Fraction(1) - lam_of_qJ[0]] + [-lam_of_qJ[i] for i in range(1, N)]
rhs_lam = ps_mul(ps_mul(lam_of_qJ, one_m_lam, N), th3_4, N)
assert theta_lam_qJ == rhs_lam, f"theta_qJ(lam) mismatch: {theta_lam_qJ[:5]} vs {rhs_lam[:5]}"
print(f"[VERIFIED N={N}] theta_{{q_J}}(lambda) == lambda*(1-lambda)*theta3^4  (i.e. theta_q(lambda) = (1/2)*lambda*(1-lambda)*theta3^4)")

# Verify eta^2(lambda): in q = q_J^2, Delta(q) = q * prod (1 - q^n)^24 = (1/256) * lambda^2 * (1-lambda)^2 * theta3^24
# So (eta(q)^2 / q_J^(1/6))? Wait: eta(tau) = q^(1/24) prod (1-q^n) = q_J^(1/12) prod (1-q_J^(2n)).
# So eta(tau)^2 = q_J^(1/6) prod (1 - q_J^(2n))^2.
# And (lambda/16)^(1/6) = q_J^(1/6) * (lambda / (16 q_J))^(1/6)!
# Check: (1/16) * (lambda / q_J) * (1 - lambda) * (theta3^2)^6 == prod (1 - q_J^(2n))^12!
# Let's check prod (1 - q_J^(2n))^12:
prod12 = [Fraction(0)] * N
prod12[0] = Fraction(1)
for k in range(1, N):
    if 2 * k >= N:
        break
    # multiply by (1 - q_J^(2k))^12
    # do 12 times (1 - q_J^(2k))
    for _ in range(12):
        for i in range(N - 1, 2 * k - 1, -1):
            prod12[i] -= prod12[i - 2 * k]
lam_div_16qJ = [lam_of_qJ[i + 1] * Fraction(1, 16) for i in range(N - 1)] + [Fraction(0)]
th3_12 = ps_mul(th3_4, ps_mul(th3_4, th3_4, N), N)
lhs_eta12 = ps_mul(ps_mul(lam_div_16qJ, one_m_lam, N), th3_12, N)
assert lhs_eta12[:N - 1] == prod12[:N - 1], "eta^12 identity failed!"
print(f"[VERIFIED N={N-1}] (lambda/(16 q_J)) * (1-lambda) * theta3^12 == prod(1 - q^n)^12, i.e., eta^2(lambda) == 2^(-2/3) * (lambda*(1-lambda))^(1/6) * 2F1(1/2,1/2;1;lambda)")
print(f"Done in {time.time()-t0:.2f}s")
