#!/usr/bin/env python3
"""Part 2 & Part 3 exact verification script for P(q), eta, P_k, M_3, and overpartitions.
Exact rationals/integers only. No floats."""
import json, time
from fractions import Fraction
import sympy as sp

t0 = time.time()

# 1. Exact q-series up to N = 220
N = 220

def poly_mul(a, b, n):
    res = [0] * n
    for i in range(n):
        ai = a[i]
        if ai == 0:
            continue
        lim = n - i
        for j in range(lim):
            res[i + j] += ai * b[j]
    return res

def poly_inv(a, n):
    # a[0] must be 1 (or Fraction)
    assert a[0] == 1
    res = [0] * n
    res[0] = 1
    for k in range(1, n):
        s = 0
        for j in range(1, k + 1):
            if a[j] != 0:
                s += a[j] * res[k - j]
        res[k] = -s
    return res

# sigma_k(n)
def sigma_k(k, n):
    s = [0] * n
    for d in range(1, n):
        dk = d ** k
        for m in range(d, n, d):
            s[m] += dk
    return s

sig1 = sigma_k(1, N)
sig3 = sigma_k(3, N)
sig5 = sigma_k(5, N)

E2 = [1] + [-24 * sig1[n] for n in range(1, N)]
E4 = [1] + [240 * sig3[n] for n in range(1, N)]
E6 = [1] + [-504 * sig5[n] for n in range(1, N)]

# P(q) = prod_{n>=1} (1 - q^n)^{-1} via Euler pentagonal recurrence
P = [0] * N
P[0] = 1
for n in range(1, N):
    total = 0
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > n:
            break
        sign = 1 if (k % 2 == 1) else -1
        total += sign * P[n - g1]
        if g2 <= n:
            total += sign * P[n - g2]
        k += 1
    P[n] = total

# Verify theta_q P = Sigma1 * P on all N=220 coefficients
for n in range(N):
    lhs = n * P[n]
    rhs = sum(sig1[j] * P[n - j] for j in range(1, n + 1))
    assert lhs == rhs, f"Mismatch at n={n}: {lhs} != {rhs}"

print(f"[OK] P(q) and (theta_q - Sigma1)P = 0 verified on N={N} exact integer terms ({time.time()-t0:.2f}s)")
print(f"     p(0..10) = {P[:11]}, p(200) = {P[200]}")

# Verify Ramanujan system on N=220 terms:
# 12 theta E2 = E2^2 - E4, 3 theta E4 = E2*E4 - E6, 2 theta E6 = E2*E6 - E4^2
E2_2 = poly_mul(E2, E2, N)
E2_E4 = poly_mul(E2, E4, N)
E2_E6 = poly_mul(E2, E6, N)
E4_2 = poly_mul(E4, E4, N)
for n in range(N):
    assert 12 * n * E2[n] == E2_2[n] - E4[n]
    assert 3 * n * E4[n] == E2_E4[n] - E6[n]
    assert 2 * n * E6[n] == E2_E6[n] - E4_2[n]
print(f"[OK] Ramanujan differential field F_q = Q(q, E2, E4, E6) verified on N={N} terms ({time.time()-t0:.2f}s)")

# 2. Compute u(q) = t(q)/1728 = Delta(q)/E4(q)^3 = (E4^3 - E6^2) / (1728 * E4^3)
# Note u(q) = q - 744 q^2 + ... in Z[[q]]
E4_3 = poly_mul(E4_2, E4, N)
E6_2 = poly_mul(E6, E6, N)
Delta = [(E4_3[n] - E6_2[n]) // 1728 for n in range(N)]
for n in range(N):
    assert (E4_3[n] - E6_2[n]) % 1728 == 0
inv_E4_3 = poly_inv(E4_3, N)
u_of_q = poly_mul(Delta, inv_E4_3, N)
assert u_of_q[0] == 0 and u_of_q[1] == 1 and u_of_q[2] == -744
print(f"[OK] u(q) = 1/j(q) computed to N={N}: u[1..5] = {u_of_q[1:6]} ({time.time()-t0:.2f}s)")

# Reversion q(u) in Z[[u]] up to M = 205? Let's test M = 60 first to see timing
M = 60
# Fast reversion: q(u) = sum_{k=1}^{M-1} c_k u^k such that u(q(u)) = u
# Let's use Newton or direct power composition
def poly_comp_int(f, g, m):
    # f(g(u)) mod u^m, g[0]=0
    res = [0] * m
    res[0] = f[0]
    gpow = [0] * m
    gpow[0] = 1
    for k in range(1, m):
        gpow = poly_mul(gpow, g, m)
        fk = f[k]
        if fk != 0:
            for j in range(k, m):
                res[j] += fk * gpow[j]
    return res

def revert_monic_int(f, m):
    # f[0]=0, f[1]=1, returns g with f(g(u)) = u mod u^m
    g = [0] * m
    g[1] = 1
    # Build iteratively using powers of g? Or Newton: g <- g - (f(g) - u) / f'(g)
    # Wait: Newton doubles precision each step!
    # Start with deg 2
    cur = 2
    while cur < m:
        nxt = min(m, cur * 2)
        g_pad = g[:cur] + [0] * (nxt - cur)
        fg = poly_comp_int(f, g_pad, nxt)
        # residual r = fg - u
        r = fg[:]
        r[1] -= 1
        # f'(g)
        fp = [k * f[k] for k in range(1, nxt)] + [0]
        fpg = poly_comp_int(fp, g_pad, nxt)
        inv_fpg = poly_inv(fpg, nxt)
        corr = poly_mul(r, inv_fpg, nxt)
        for j in range(nxt):
            g[j] = g_pad[j] - corr[j]
        cur = nxt
    return g

t1 = time.time()
q_of_u = revert_monic_int(u_of_q, M)
print(f"[OK] q(u) reverted to M={M} in {time.time()-t1:.2f}s: q[1..5] = {q_of_u[1:6]}")
