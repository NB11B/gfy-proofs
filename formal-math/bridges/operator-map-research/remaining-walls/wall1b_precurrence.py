#!/usr/bin/env python3
"""Wall 1 (Part B): P-recurrence search on high-accuracy exact rational moments
(K=28 vs K=32 error bound) and verification of Alkauskas's rational series H_n(z)."""

import json, time
from fractions import Fraction
from math import comb
import sympy as sp

t0 = time.time()

def build_central_moment_matrix(K):
    M = [[Fraction(0, 1) for _ in range(K)] for _ in range(K)]
    M[0][0] = Fraction(1, 1)
    for r in range(1, K):
        n = 2 * r
        max_deg = 2 * (K - 1)
        p = [Fraction((-2) ** a * comb(n, a), 1) for a in range(min(n, max_deg) + 1)]
        three_n = Fraction(1, 3 ** n)
        q = [three_n * Fraction((-2) ** b * comb(n + b - 1, b), 3 ** b) for b in range(max_deg + 1)]
        scale = Fraction(1, 4 ** r)
        for j in range(K):
            deg = 2 * j
            s = Fraction(0, 1)
            for a in range(min(n, deg) + 1):
                s += p[a] * q[deg - a]
            M[r][j] = scale * s
    return M

def solve_central_moments(K):
    M = build_central_moment_matrix(K)
    A = sp.Matrix(K - 1, K - 1, lambda r, j:
        sp.Integer(1 if r == j else 0) - sp.Rational(M[r + 1][j + 1].numerator, M[r + 1][j + 1].denominator)
    )
    b = sp.Matrix(K - 1, 1, lambda r, _: sp.Rational(M[r + 1][0].numerator, M[r + 1][0].denominator))
    sol = A.LUsolve(b)
    c_even = [Fraction(1, 1)] + [Fraction(int(sol[r].p), int(sol[r].q)) for r in range(K - 1)]
    return c_even

def central_to_raw(c_even, max_n):
    m = []
    for n in range(max_n + 1):
        s = Fraction(0, 1)
        for k in range(n // 2 + 1):
            if k < len(c_even):
                s += comb(n, 2 * k) * Fraction(1, 2 ** (n - 2 * k)) * c_even[k]
        m.append(s)
    return m

c20 = solve_central_moments(20)
c24 = solve_central_moments(24)
m20 = central_to_raw(c20, 30)
m24 = central_to_raw(c24, 30)

# Exact discrepancy between K=20 and K=24 on m_0..m_20
max_diff = max(abs(m24[n] - m20[n]) for n in range(21))
p_acc = 0
while max_diff * (10 ** (p_acc + 1)) < 1:
    p_acc += 1
print(f"[1] Max |m_n^(K=24) - m_n^(K=20)| for n=0..20 is < 10^(-{p_acc})")

# Test for ANY finite P-recursive recurrence sum_{i=0}^r (sum_{j=0}^d c_{i,j} n^j) m_{n+i} = 0
# Strategy: for each (r, d) with (r+1)*(d+1) <= 16, form the square matrix of equations
# for n = 0, 1, ..., L-1 (where L = (r+1)*(d+1)) using m24 (exact rational), and also using m20.
# If a true exact recurrence with rational coefficients existed, the nullspace (or ratio of
# last-row residual to coefficient norm) would be < 10^(-p_acc) and CONSISTENT between K=20 and K=24!
# Specifically, solve for the monic/normalized vector from the first L-1 rows (using exact Q arithmetic),
# then evaluate the residual on rows L-1, L, L+1, L+2.
# Wait: since m24 has exact rational entries with huge denominators, let's check both:
# (a) Exact integer-height / rational check via exact LU on K=12 vs K=16 (fast, ~10 digits),
#     comparing the unique candidate vector from rows 0..L-2 on row L-1 and between K=12 and K=16!
c12 = solve_central_moments(12)
c16 = solve_central_moments(16)
m12 = central_to_raw(c12, 24)
m16 = central_to_raw(c16, 24)

def check_precurrence(m_seq, r, d):
    # Unknowns: c_{i, j} for 0 <= i <= r, 0 <= j <= d, fix c_{r, d} = 1 (or try each leading coeff = 1)
    # Better: build (L) x L square matrix for n = 1, ..., L (skip n=0 since m_0=1 can be special)
    # and compute exact determinant / check if candidate from rows 1..L-1 fits row L.
    cols = [(i, j) for i in range(r + 1) for j in range(d + 1)]
    L = len(cols)
    # Fix last unknown = 1, solve (L-1)x(L-1) for rows n = 1..L-1, evaluate residual at n = L
    M_sys = sp.Matrix(L - 1, L - 1, lambda row, col:
        sp.Integer((row + 1) ** cols[col][1]) * sp.Rational(m_seq[row + 1 + cols[col][0]].numerator, m_seq[row + 1 + cols[col][0]].denominator)
    )
    rhs = sp.Matrix(L - 1, 1, lambda row, _:
        -sp.Integer((row + 1) ** cols[-1][1]) * sp.Rational(m_seq[row + 1 + cols[-1][0]].numerator, m_seq[row + 1 + cols[-1][0]].denominator)
    )
    if M_sys.det() == 0:
        return {"singular": True}
    sol = M_sys.LUsolve(rhs)
    # Evaluate residual at n = L and n = L + 1
    res_L = sp.Integer(L ** cols[-1][1]) * sp.Rational(m_seq[L + cols[-1][0]].numerator, m_seq[L + cols[-1][0]].denominator)
    for col in range(L - 1):
        res_L += sol[col] * sp.Integer(L ** cols[col][1]) * sp.Rational(m_seq[L + cols[col][0]].numerator, m_seq[L + cols[col][0]].denominator)
    # Normalized residual: |res_L| / max(1, max |sol|)
    max_c = max([abs(sol[col]) for col in range(L - 1)] + [sp.Integer(1)])
    rel = abs(res_L) / max_c
    # Bound rel as >= 10^(-p)
    p = 0
    while rel * (10 ** p) < 1 and p < 30:
        p += 1
    return {"singular": False, "rel_ge_10_neg": p, "sol0": sol[0]}

print("[2] Testing finite P-recurrences (order r, poly degree d) on m_n (K=16 vs K=12):")
prec_results = []
for r, d in [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]:
    r16 = check_precurrence(m16, r, d)
    r12 = check_precurrence(m12, r, d)
    # Also check if sol0 agrees between K=12 and K=16
    agree_p = 0
    if not r16["singular"] and not r12["singular"]:
        diff = abs(r16["sol0"] - r12["sol0"])
        if diff == 0:
            agree_p = 99
        else:
            while diff * (10 ** (agree_p + 1)) < 1 and agree_p < 30:
                agree_p += 1
    print(f"    (r={r}, d={d}): rel_residual(K=16) >= 10^(-{r16.get('rel_ge_10_neg')}), sol0 K=12 vs K=16 agree < 10^(-{agree_p})")
    prec_results.append({"r": r, "d": d, "rel_ge_10_neg": r16.get("rel_ge_10_neg"), "agree_p": agree_p})

# [3] Verify Alkauskas's Theorem 1.2 rational series G(z) = sum_{n=0}^7 (-1)^n B_n(z)/(z-2)^{n+1}
# at z = 0 (where G(0) = m_1 = 1/2!) and z = -1/2 (against our K=24 power series sum m_n z^{n-1})
z = sp.Symbol('z')
B = {
    0: sp.Integer(-1),
    1: sp.Integer(0),
    2: -sp.Rational(1, 6) * z,
    3: sp.Rational(1, 9) * z**2 - sp.Rational(2, 9) * z,
    4: -sp.Rational(2, 27) * z**3 + sp.Rational(53, 270) * z**2 - sp.Rational(53, 270) * z,
    5: sp.Rational(4, 81) * z**4 - sp.Rational(104, 675) * z**3 + sp.Rational(112, 675) * z**2 - sp.Rational(224, 2025) * z,
    6: -sp.Rational(8, 243) * z**5 + sp.Rational(47029, 425250) * z**4 - sp.Rational(1384, 14175) * z**3 - sp.Rational(787, 30375) * z**2 + sp.Rational(787, 60750) * z,
}
G_alk6 = sum(((-1) ** n) * B[n] / (z - 2) ** (n + 1) for n in range(7))
# Check at z = 0: G(0) = m_1 = 1/2 (EXACT! Because B_n(0) = 0 for all n >= 1, so G_alk(0) = (-1)/(-2) = 1/2!)
g0 = G_alk6.subs(z, 0)
# Check derivative at z = 0: G'(0) = m_2!
g1 = sp.diff(G_alk6, z).subs(z, 0)
diff_m2 = abs(Fraction(int(g1.p), int(g1.q)) - m24[2])
p_m2 = 0
while diff_m2 * (10 ** (p_m2 + 1)) < 1:
    p_m2 += 1
# Check at z = -1/2: compare G_alk6(-1/2) with sum_{n=1}^{30} m24[n] * (-1/2)^{n-1}
g_alk_mhalf = G_alk6.subs(z, -sp.Rational(1, 2))
g_ser_mhalf = sum(m24[n] * Fraction(-1, 2) ** (n - 1) for n in range(1, 31))
diff_mh = abs(Fraction(int(g_alk_mhalf.p), int(g_alk_mhalf.q)) - g_ser_mhalf)
p_mh = 0
while diff_mh * (10 ** (p_mh + 1)) < 1:
    p_mh += 1

print(f"[3] Alkauskas Thm 1.2 series (n=0..6): G(0) = {g0} (exact m_1=1/2: {g0 == sp.Rational(1, 2)})")
print(f"    G'_alk6(0) = {g1}, |G'_alk6(0) - m_2^(K=24)| < 10^(-{p_m2})")
print(f"    |G_alk6(-1/2) - G_series(-1/2)| < 10^(-{p_mh})")

# Verify Alkauskas reciprocity B_n(z+1) = (-1)^n z^{n-1} B_n(1/z + 1) for n = 1..6!
recip_ok = all(sp.simplify(B[n].subs(z, z + 1) - ((-1)**n) * z**(n - 1) * B[n].subs(z, 1/z + 1)) == 0 for n in range(1, 7))
print(f"[4] Alkauskas reciprocity B_n(z+1) = (-1)^n z^(n-1) B_n(1/z+1) for n=1..6: {recip_ok}")

with open("/workspace/research/remaining-walls/results.jsonl", "a") as f:
    f.write(json.dumps({
        "wall": "1b",
        "max_diff_K24_K20_lt_10_neg": p_acc,
        "precurrence_tests": prec_results,
        "alkauskas_G0_exact_half": (g0 == sp.Rational(1, 2)),
        "alkauskas_Gprime0_vs_m2_lt_10_neg": p_m2,
        "alkauskas_mhalf_lt_10_neg": p_mh,
        "alkauskas_reciprocity_n1_6": recip_ok,
        "elapsed_s": round(time.time() - t0, 2),
    }) + "\n")
print(f"Wall 1b complete in {time.time() - t0:.2f}s.")
