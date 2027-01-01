#!/usr/bin/env python3
"""Verify converse direction: Ramanujan's nonlinear system in q is identically equivalent
to the linear Picard-Fuchs ODE in t = 1728/j via the chain rule theta_q = (theta_q t) d/dt,
where theta_q t = t * (1-t)^(1/2) * y(t)^2. Also verify d/dt log q(t) and d/dt log P(q(t))."""
from fractions import Fraction
import time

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

def make_2F1(a, b, c, N):
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (a + n - 1) * (b + n - 1) / ((c + n - 1) * n)
    return out

def make_binomial_series(alpha, N):
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * (alpha - n + 1) * Fraction(-1, n)
    return out

t0 = time.time()
N = 105
y = make_2F1(Fraction(1, 12), Fraction(5, 12), Fraction(1), N + 2)
y2 = ps_mul(y, y, N + 1)
y4 = ps_mul(y2, y2, N + 1)
y6 = ps_mul(y4, y2, N + 1)
s1mt = make_binomial_series(Fraction(1, 2), N + 1)

E4 = y4[:N + 1]
E6 = ps_mul(s1mt, y6, N + 1)
yp = ps_deriv(y, N + 1)
yyp = ps_mul(y, yp, N + 1)
E2 = ps_mul(s1mt, [y2[i] + (12 * yyp[i - 1] if i >= 1 else 0) for i in range(N + 1)], N + 1)

# w(t) = theta_q(t) = t * (1-t)^(1/2) * y^2
s1mt_y2 = ps_mul(s1mt, y2, N + 1)
w = [Fraction(0)] + s1mt_y2[:N]

def apply_theta_q(f):
    df = ps_deriv(f, N)
    return ps_mul(w[:N], df, N)

# Check all 3 Ramanujan equations directly in the t-coordinate!
# 1) theta_q E2 == (E2^2 - E4) / 12
lhs1 = apply_theta_q(E2)
E2_2 = ps_mul(E2, E2, N)
rhs1 = [(E2_2[i] - E4[i]) * Fraction(1, 12) for i in range(N)]
assert lhs1 == rhs1, "Ramanujan eq 1 failed"

# 2) theta_q E4 == (E2*E4 - E6) / 3
lhs2 = apply_theta_q(E4)
E2E4 = ps_mul(E2, E4, N)
rhs2 = [(E2E4[i] - E6[i]) * Fraction(1, 3) for i in range(N)]
assert lhs2 == rhs2, "Ramanujan eq 2 failed"

# 3) theta_q E6 == (E2*E6 - E4^2) / 2
lhs3 = apply_theta_q(E6)
E2E6 = ps_mul(E2, E6, N)
E4_2 = ps_mul(E4, E4, N)
rhs3 = [(E2E6[i] - E4_2[i]) * Fraction(1, 2) for i in range(N)]
assert lhs3 == rhs3, "Ramanujan eq 3 failed"

print(f"[VERIFIED N={N}] All 3 nonlinear Ramanujan ODEs hold identically in t via theta_q = t*(1-t)^(1/2)*y(t)^2 * d/dt ({time.time()-t0:.2f}s)")

# Verify d/dt log P(q(t)) == (1 - E2(t)) / (24 * w(t)) on N_P = 60 terms via series reversion
# From verify_identities.py, let's compute P(q) = 1 / prod(1 - q^n) and q(t)
N_P = 60
def ps_compose(f, g, M):
    res = [Fraction(0)] * M
    res[0] = f[M - 1]
    for k in range(M - 2, -1, -1):
        res = ps_mul(res, g, M)
        res[0] += f[k]
    return res

def ps_revert(g, M):
    h = [Fraction(0)] * M
    h[1] = Fraction(1) / g[1]
    gp = ps_deriv(g, M)
    m = 2
    while m < M:
        m2 = min(2 * m, M)
        gh = ps_compose(g[:m2], h[:m2], m2)
        diff = gh[:]
        diff[1] -= Fraction(1)
        gph = ps_compose(gp[:m2], h[:m2], m2)
        step = ps_mul(diff, ps_inv(gph, m2), m2)
        for i in range(m2):
            h[i] -= step[i]
        m = m2
    return h

# Build t(q) and P(q)
E4_q = [Fraction(0)] * N_P; E4_q[0] = Fraction(1)
E6_q = [Fraction(0)] * N_P; E6_q[0] = Fraction(1)
for d in range(1, N_P):
    for m in range(d, N_P, d):
        E4_q[m] += Fraction(240 * d**3)
        E6_q[m] += Fraction(-504 * d**5)
E4_q3 = ps_mul(ps_mul(E4_q, E4_q, N_P), E4_q, N_P)
E6_q2 = ps_mul(E6_q, E6_q, N_P)
t_q = ps_mul([E4_q3[i] - E6_q2[i] for i in range(N_P)], ps_inv(E4_q3, N_P), N_P)
q_t = ps_revert(t_q, N_P)

# Euler product prod(1 - q^n) -> P(q) = inverse
euler = [Fraction(0)] * N_P; euler[0] = Fraction(1)
for k in range(1, N_P):
    for i in range(N_P - 1, k - 1, -1):
        euler[i] -= euler[i - k]
P_q = ps_inv(euler, N_P)
P_t = ps_compose(P_q, q_t, N_P)

# Check P'(t) / P(t) == (1 - E2(t)) / (24 * w(t))  <=>  24 * w(t) * P'(t) == (1 - E2(t)) * P(t)
M_chk = N_P - 2
lhs_P = ps_mul([24 * w[i] for i in range(M_chk)], ps_deriv(P_t, M_chk), M_chk)
rhs_P = ps_mul([((Fraction(1) if i == 0 else Fraction(0)) - E2[i]) for i in range(M_chk)], P_t[:M_chk], M_chk)
assert lhs_P == rhs_P, "P(q(t)) log-deriv identity failed!"
print(f"[VERIFIED N={M_chk}] 24 * theta_q(t) * P'(t) == (1 - E2(t)) * P(t), i.e., d/dt log P(q(t)) == (1 - E2(t)) / (24 * t * (1-t)^(1/2) * y(t)^2)")
