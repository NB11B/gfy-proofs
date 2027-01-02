
import sympy as sp
from fractions import Fraction

print("=== 1. Verify Chazy ODE for E2 and D-algebraic ODEs for P(q) ===")
N = 60

# Exact divisor sums
def sigma_k(n, k):
    return sum(d**k for d in range(1, n+1) if n % d == 0)

# Power series as lists of Fraction, index 0..N
def series_mul(a, b, N):
    c = [Fraction(0)] * (N + 1)
    for i in range(N + 1):
        if a[i] == 0: continue
        ai = a[i]
        for j in range(N + 1 - i):
            if b[j] != 0:
                c[i + j] += ai * b[j]
    return c

def series_add(a, b, scale_b=Fraction(1)):
    return [a[i] + scale_b * b[i] for i in range(len(a))]

def theta(a):
    return [a[i] * i for i in range(len(a))]

def series_pow(a, e, N):
    res = [Fraction(0)] * (N + 1)
    res[0] = Fraction(1)
    base = list(a)
    while e > 0:
        if e & 1:
            res = series_mul(res, base, N)
        base = series_mul(base, base, N)
        e >>= 1
    return res

E2 = [Fraction(1)] + [Fraction(-24 * sigma_k(n, 1)) for n in range(1, N + 1)]
E4 = [Fraction(1)] + [Fraction(240 * sigma_k(n, 3)) for n in range(1, N + 1)]
E6 = [Fraction(1)] + [Fraction(-504 * sigma_k(n, 5)) for n in range(1, N + 1)]

# Check Ramanujan system
tE2 = theta(E2)
rE2 = [(series_mul(E2, E2, N)[i] - E4[i]) / 12 for i in range(N + 1)]
assert tE2 == rE2, "Ramanujan E2 failed"

tE4 = theta(E4)
rE4 = [(series_mul(E2, E4, N)[i] - E6[i]) / 3 for i in range(N + 1)]
assert tE4 == rE4, "Ramanujan E4 failed"

tE6 = theta(E6)
rE6 = [(series_mul(E2, E6, N)[i] - series_mul(E4, E4, N)[i]) / 2 for i in range(N + 1)]
assert tE6 == rE6, "Ramanujan E6 failed"
print(f"Ramanujan system verified exactly on N={N} terms.")

# Check Chazy equation: 2 theta^3 E2 - 2 E2 theta^2 E2 + 3 (theta E2)^2 = 0
t2E2 = theta(tE2)
t3E2 = theta(t2E2)
chazy = [2*t3E2[i] - 2*series_mul(E2, t2E2, N)[i] + 3*series_mul(tE2, tE2, N)[i] for i in range(N + 1)]
assert all(x == 0 for x in chazy), f"Chazy failed: {chazy[:10]}"
print(f"Chazy ODE 2*theta^3(E2) - 2*E2*theta^2(E2) + 3*(theta E2)^2 = 0 verified on N={N} terms.")

# Compute P(q) = prod_{n>=1} (1 - q^n)^{-1}
P = [Fraction(0)] * (N + 1)
P[0] = Fraction(1)
for n in range(1, N + 1):
    # multiply by 1/(1 - q^n)
    for k in range(n, N + 1):
        P[k] += P[k - n]

# Check (theta_q + (E2 - 1)/24) P = 0
E2_m1_div24 = [(E2[i] - (1 if i == 0 else 0)) / 24 for i in range(N + 1)]
lhs_P = series_add(theta(P), series_mul(E2_m1_div24, P, N))
assert all(x == 0 for x in lhs_P), "P ODE failed"
print(f"(theta_q + (E2 - 1)/24) P = 0 verified on N={N} terms.")

# Check P(q)^24 * (E4^3 - E6^2) = 1728 * q
P24 = series_pow(P, 24, N)
Delta1728 = series_add(series_pow(E4, 3, N), series_pow(E6, 2, N), Fraction(-1))
prod_P24_D = series_mul(P24, Delta1728, N)
expected_1728q = [Fraction(1728) if i == 1 else Fraction(0) for i in range(N + 1)]
assert prod_P24_D == expected_1728q, f"P^24 * (E4^3 - E6^2) != 1728q: {prod_P24_D[:5]}"
print(f"P(q)^24 * (E4^3 - E6^2) = 1728*q verified on N={N} terms.")

# Derive symbolic order-3 ODE for L = theta P / P from Chazy, and order-4 ODE for P
L0, L1, L2, L3 = sp.symbols('L L1 L2 L3')
# E2 = 1 - 24 L0, theta E2 = -24 L1, theta^2 E2 = -24 L2, theta^3 E2 = -24 L3
chazy_L = sp.expand(2*(-24*L3) - 2*(1 - 24*L0)*(-24*L2) + 3*(-24*L1)**2)
chazy_L_reduced = sp.cancel(chazy_L / 48)
print("Order-3 autonomous ODE for L = theta_q(P)/P (normalized /48):", chazy_L_reduced, "= 0")

# Express in terms of P, P1, P2, P3, P4 where Pk = theta_q^k P
P0, P1, P2, P3, P4 = sp.symbols('P P1 P2 P3 P4')
# L = P1/P0
# L1 = (P2*P0 - P1^2)/P0^2
# L2 = theta(L1) = (P3*P0^2 - 3*P2*P1*P0 + 2*P1^3)/P0^3
# L3 = theta(L2) = (P4*P0^3 - 4*P3*P1*P0^2 - 3*P2^2*P0^2 + 12*P2*P1^2*P0 - 6*P1^4)/P0^4
L0_expr = P1 / P0
L1_expr = (P2*P0 - P1**2) / P0**2
L2_expr = (P3*P0**2 - 3*P2*P1*P0 + 2*P1**3) / P0**3
L3_expr = (P4*P0**3 - 4*P3*P1*P0**2 - 3*P2**2*P0**2 + 12*P2*P1**2*P0 - 6*P1**4) / P0**4
ode_P4 = sp.expand(sp.together(chazy_L_reduced.subs({L0: L0_expr, L1: L1_expr, L2: L2_expr, L3: L3_expr})) * P0**4)
print("Order-4 autonomous ODE for P(q):", ode_P4, "= 0")

# Verify order-4 ODE on P(q) series!
tP = theta(P)
t2P = theta(tP)
t3P = theta(t2P)
t4P = theta(t3P)
# Evaluate polynomial in series
def eval_poly_series(expr, sym_map, N):
    poly = sp.Poly(expr, *sym_map.keys())
    res = [Fraction(0)] * (N + 1)
    syms = list(sym_map.keys())
    for monom, coeff in poly.terms():
        term = [Fraction(int(coeff))] + [Fraction(0)] * N
        for s, exp in zip(syms, monom):
            if exp > 0:
                term = series_mul(term, series_pow(sym_map[s], exp, N), N)
        res = series_add(res, term)
    return res

res_ode4 = eval_poly_series(ode_P4, {P0: P, P1: tP, P2: t2P, P3: t3P, P4: t4P}, N)
assert all(x == 0 for x in res_ode4), f"Order-4 ODE failed: {res_ode4[:5]}"
print(f"Order-4 autonomous ODE for P(q) verified on N={N} terms!")

# Also derive order-3 non-autonomous ODE for P(q) over Q(q) from E4^3 - E6^2 = 1728*q*P^-24
# E2 = 1 - 24 L0, E4 = E2^2 - 12*(-24 L1), E6 = E2*E4 - 3*theta(E4)
E2_s = 1 - 24*L0
E4_s = sp.expand(E2_s**2 + 288*L1)
# theta(E4_s) = 2*E2_s*(-24*L1) + 288*L2
dE4_s = sp.expand(-48*E2_s*L1 + 288*L2)
E6_s = sp.expand(E2_s*E4_s - 3*dE4_s)
Delta_L = sp.expand(E4_s**3 - E6_s**2)
print("Delta(L, L1, L2) = E4^3 - E6^2 degree in (L, L1, L2):", sp.Poly(Delta_L, L0, L1, L2).total_degree(), "terms:", len(sp.Poly(Delta_L, L0, L1, L2).terms()))

print("\n=== 2. Verify Bivariate q-Difference Identities for P(x;q), M(x;q), Sigma_k(x;q) ===")
x, q = sp.symbols('x q')
# Check (S_{x,q} - 1)^{k+1} Sigma_k(x;q) for k = 0, 1, 2, 3
# Using truncated power series in x up to x^XMAX and q up to q^QMAX
XMAX = 25
QMAX = 25

def sigma_biv(k, xmax, qmax):
    # Sigma_k(x;q) = sum_{n>=1} n^k x q^n / (1 - x q^n) = sum_{m=1}^{xmax} x^m sum_{n>=1} n^k q^{nm}
    # Return dict (m, j) -> Fraction for coeff of x^m q^j
    res = {}
    for m in range(1, xmax + 1):
        for n in range(1, qmax // m + 1):
            j = n * m
            res[(m, j)] = res.get((m, j), Fraction(0)) + Fraction(n**k)
    return res

def apply_S_minus_1(series, xmax, qmax):
    # (S_{x,q} - 1) sum c_{m,j} x^m q^j = sum c_{m,j} x^m (q^{j+m} - q^j)
    res = {}
    for (m, j), c in series.items():
        if j + m <= qmax:
            res[(m, j + m)] = res.get((m, j + m), Fraction(0)) + c
        res[(m, j)] = res.get((m, j), Fraction(0)) - c
    return {k: v for k, v in res.items() if v != 0}

def rat_series(num_expr, den_expr, xmax, qmax):
    # expand rational function in x, q around x=0, q=0
    f = sp.series(num_expr / den_expr, x, 0, xmax + 1).removeO()
    res = {}
    for m in range(0, xmax + 1):
        cm = sp.Poly(f, x).nth(m)
        if cm == 0: continue
        cm_s = sp.series(cm, q, 0, qmax + 1).removeO()
        p = sp.Poly(cm_s, q)
        for j in range(0, qmax + 1):
            val = p.nth(j)
            if val != 0:
                res[(m, j)] = Fraction(int(val.p), int(val.q)) if hasattr(val, 'p') else Fraction(int(val))
    return res

# k = 0: (S - 1) Sigma_0 = - x q / (1 - x q)
S0 = sigma_biv(0, XMAX, QMAX)
d1S0 = apply_S_minus_1(S0, XMAX, QMAX)
rhs0 = rat_series(-x*q, 1 - x*q, XMAX, QMAX)
assert d1S0 == rhs0, "k=0 bivariate failed"
print("k=0: (S_{x,q} - 1) Sigma_0(x;q) = -xq/(1-xq) verified!")

# k = 1: (S - 1)^2 Sigma_1 = x q / (1 - x q)
S1 = sigma_biv(1, XMAX, QMAX)
d2S1 = apply_S_minus_1(apply_S_minus_1(S1, XMAX, QMAX), XMAX, QMAX)
rhs1 = rat_series(x*q, 1 - x*q, XMAX, QMAX)
assert d2S1 == rhs1, "k=1 bivariate failed"
print("k=1: (S_{x,q} - 1)^2 Sigma_1(x;q) = xq/(1-xq) verified!")

# k = 2: (S - 1)^3 Sigma_2 = -(S - 1)(xq/(1-xq)) - 2 xq/(1-xq)
# Wait: let's compute exact closed form!
# (S - 1) Sigma_2 = -2 Sigma_1 + Sigma_0
# (S - 1)^2 Sigma_2 = -2 (S - 1) Sigma_1 + (S - 1) Sigma_0 = 2 Sigma_0 - xq/(1-xq)
# (S - 1)^3 Sigma_2 = 2 (-xq/(1-xq)) - (xq^2/(1-xq^2) - xq/(1-xq)) = -xq/(1-xq) - xq^2/(1-xq^2)
rhs2_expr = sp.together(-x*q/(1 - x*q) - x*q**2/(1 - x*q**2))
print("k=2 exact RHS:", rhs2_expr)
S2 = sigma_biv(2, XMAX, QMAX)
d3S2 = apply_S_minus_1(apply_S_minus_1(apply_S_minus_1(S2, XMAX, QMAX), XMAX, QMAX), XMAX, QMAX)
rhs2 = rat_series(sp.numer(rhs2_expr), sp.denom(rhs2_expr), XMAX, QMAX)
assert d3S2 == rhs2, "k=2 bivariate failed"
print("k=2: (S_{x,q} - 1)^3 Sigma_2(x;q) = -xq(1 + q - 2xq^2)/((1-xq)(1-xq^2)) verified!")

# Verify M(x;q) coefficient recurrence c_k(q) and specialization x=1 to M(q)
Q_TEST = 40
# Direct M(q) = prod_{n>=1} (1 - q^n)^{-n}
M_direct = [Fraction(0)] * (Q_TEST + 1)
M_direct[0] = Fraction(1)
for n in range(1, Q_TEST + 1):
    for _ in range(n):
        for k in range(n, Q_TEST + 1):
            M_direct[k] += M_direct[k - n]

# Compute b_j(q) = q^j / (q;q)_j as q-series up to Q_TEST
def inv_one_minus_qm(series, m, qmax):
    res = list(series)
    for k in range(m, qmax + 1):
        res[k] += res[k - m]
    return res

b = []
b0 = [Fraction(0)] * (Q_TEST + 1); b0[0] = Fraction(1)
b.append(b0)
for j in range(1, Q_TEST + 1):
    # b_j = q * b_{j-1} / (1 - q^j)
    shifted = [Fraction(0)] + b[j - 1][:Q_TEST]
    b.append(inv_one_minus_qm(shifted, j, Q_TEST))

# Check sum_j b_j(q) == P(q)
P_from_b = [sum(b[j][n] for j in range(Q_TEST + 1)) for n in range(Q_TEST + 1)]
assert P_from_b == P[:Q_TEST + 1], "P(1;q) != P(q)"
print(f"P(1;q) = sum_{{j>=0}} q^j/(q;q)_j == P(q) verified on N={Q_TEST} terms!")

# Compute c_k(q) from recurrence: c_k(q) = (1/(1-q^k)) sum_{m=0}^{k-1} c_m(q) * q^m * b_{k-m}(q)
c = [b0]
for k in range(1, Q_TEST + 1):
    acc = [Fraction(0)] * (Q_TEST + 1)
    for m in range(k):
        # q^m * c_m(q)
        cm_shift = [Fraction(0)] * m + c[m][:Q_TEST + 1 - m] if m <= Q_TEST else [Fraction(0)] * (Q_TEST + 1)
        prod = series_mul(cm_shift, b[k - m], Q_TEST)
        acc = series_add(acc, prod)
    c.append(inv_one_minus_qm(acc, k, Q_TEST))

M_from_c = [sum(c[k][n] for k in range(Q_TEST + 1)) for n in range(Q_TEST + 1)]
assert M_from_c == M_direct, "M(1;q) != M(q)"
print(f"M(1;q) = sum_{{k>=0}} c_k(q) == M(q) verified on N={Q_TEST} terms! M_direct[:12] = {[int(v) for v in M_direct[:12]]}")
