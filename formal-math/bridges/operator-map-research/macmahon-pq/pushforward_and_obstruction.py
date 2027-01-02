
import json
from fractions import Fraction

# --- Helpers for univariate q-series ---
def sigma_k(n, k):
    return sum(d**k for d in range(1, n+1) if n % d == 0)

def s_mul(a, b, N):
    c = [Fraction(0)] * (N + 1)
    for i in range(N + 1):
        ai = a[i]
        if ai == 0: continue
        for j in range(N + 1 - i):
            bj = b[j]
            if bj != 0:
                c[i + j] += ai * bj
    return c

def s_add(a, b, sc=Fraction(1)):
    return [a[i] + sc * b[i] for i in range(len(a))]

def s_theta(a):
    return [a[i] * i for i in range(len(a))]

def s_inv(a, N):
    assert a[0] != 0
    inv0 = Fraction(1) / a[0]
    res = [Fraction(0)] * (N + 1)
    res[0] = inv0
    for n in range(1, N + 1):
        acc = Fraction(0)
        for k in range(1, n + 1):
            if a[k] != 0 and res[n - k] != 0:
                acc += a[k] * res[n - k]
        res[n] = -acc * inv0
    return res

# --- 1. 15/15 Pushforward in F_Ram<theta_q> for P(q) on N = 80 terms ---
N = 80
E2 = [Fraction(1)] + [Fraction(-24 * sigma_k(n, 1)) for n in range(1, N + 1)]
E4 = [Fraction(1)] + [Fraction(240 * sigma_k(n, 3)) for n in range(1, N + 1)]
E6 = [Fraction(1)] + [Fraction(-504 * sigma_k(n, 5)) for n in range(1, N + 1)]

P = [Fraction(0)] * (N + 1)
P[0] = Fraction(1)
for n in range(1, N + 1):
    for k in range(n, N + 1):
        P[k] += P[k - n]

# In F_Ram<theta_q>, theta_q(P) = a * P where a = (1 - E2)/24 in F_Ram.
# Therefore for ANY word W in F_Ram<theta_q>, W(P) = c_W * P with c_W in F_Ram,
# and W(P) satisfies the exact order-1 linear ODE: (c_W * theta_q - (theta_q(c_W) + c_W * a)) (W(P)) = 0!
a_Ram = [(Fraction(1 if i == 0 else 0) - E2[i]) / 24 for i in range(N + 1)]
one_s = [Fraction(1)] + [Fraction(0)] * N

# Compute c_W inductively from operator words:
# theta_q(c * P) = (theta_q(c) + c * a_Ram) * P
def apply_theta_c(c):
    return s_add(s_theta(c), s_mul(c, a_Ram, N))

words_Ram = [
    ("I", one_s),
    ("theta", apply_theta_c(one_s)),
    ("theta^2", apply_theta_c(apply_theta_c(one_s))),
    ("theta^3", apply_theta_c(apply_theta_c(apply_theta_c(one_s)))),
    ("E2", E2),
    ("E4", E4),
    ("E6", E6),
    ("E2*theta", s_mul(E2, apply_theta_c(one_s), N)),
    ("theta*E2", apply_theta_c(E2)),
    ("E4*theta", s_mul(E4, apply_theta_c(one_s), N)),
    ("theta*E4", apply_theta_c(E4)),
    ("E6*theta", s_mul(E6, apply_theta_c(one_s), N)),
    ("theta*E6", apply_theta_c(E6)),
    ("(theta+E2)*theta", s_add(apply_theta_c(apply_theta_c(one_s)), s_mul(E2, apply_theta_c(one_s), N))),
    ("E2*E4*theta - E6", s_add(s_mul(s_mul(E2, E4, N), apply_theta_c(one_s), N), E6, Fraction(-1))),
]

ram_passed = 0
for name, cW in words_Ram:
    # Actual W(P) = cW * P
    WP = s_mul(cW, P, N)
    # Check pushed-forward order-1 ODE: cW * theta(WP) - (theta(cW) + cW * a_Ram) * WP == 0
    lhs = s_mul(cW, s_theta(WP), N)
    rhs = s_mul(s_add(s_theta(cW), s_mul(cW, a_Ram, N)), WP, N)
    assert lhs == rhs, f"F_Ram pushforward failed on {name}"
    ram_passed += 1
print(f"F_Ram<theta_q> pushforward on P(q) (N={N}): {ram_passed}/{len(words_Ram)} PASS")

# --- 2. Bivariate Pushforward in Q(q,x)<S_{x,q}> for P(x;q) and F_P<S_{x,q}> for M(x;q) ---
X2, Q2 = 10, 15
def b_mul(a, b):
    res = {}
    for (m1, j1), c1 in a.items():
        for (m2, j2), c2 in b.items():
            if m1 + m2 <= X2 and j1 + j2 <= Q2:
                res[(m1 + m2, j1 + j2)] = res.get((m1 + m2, j1 + j2), Fraction(0)) + c1 * c2
    return {k: v for k, v in res.items() if v != 0}

def b_add(a, b, sc=Fraction(1)):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, Fraction(0)) + sc * v
    return {k: v for k, v in res.items() if v != 0}

def b_S(a, r=1):
    return {(m, j + r*m): c for (m, j), c in a.items() if j + r*m <= Q2}

def b_inv_fac(n, pwr):
    res = {(0, 0): Fraction(1)}
    if pwr > 0:
        for _ in range(pwr):
            fac = {(t, n*t): Fraction(1) for t in range(0, min(X2, Q2 // n) + 1)}
            res = b_mul(res, fac)
    elif pwr < 0:
        for _ in range(-pwr):
            fac = {(0, 0): Fraction(1), (1, n): Fraction(-1)} if n <= Q2 else {(0, 0): Fraction(1)}
            res = b_mul(res, fac)
    return res

P_biv = {(0, 0): Fraction(1)}
Pinv_biv = {(0, 0): Fraction(1)}
M_biv = {(0, 0): Fraction(1)}
for n in range(1, Q2 + 1):
    P_biv = b_mul(P_biv, b_inv_fac(n, 1))
    Pinv_biv = b_mul(Pinv_biv, b_inv_fac(n, -1))
    M_biv = b_mul(M_biv, b_inv_fac(n, n))

b_one = {(0, 0): Fraction(1)}
b_x = {(1, 0): Fraction(1)}
b_q = {(0, 1): Fraction(1)}
b_1mqx = {(0, 0): Fraction(1), (1, 1): Fraction(-1)}

# For any word W in F_P<S_{x,q}>, W(M) = c_W * M with c_W in F_P,
# and pushed-forward order-1 Ore annihilator: c_W * S_{x,q}(W(M)) - S_{x,q}(c_W) * P^{-1} * W(M) = 0!
def apply_S_cM(c):
    return b_mul(b_S(c, 1), Pinv_biv)

words_M = [
    ("I", b_one),
    ("S", apply_S_cM(b_one)),
    ("S^2", apply_S_cM(apply_S_cM(b_one))),
    ("S^3", apply_S_cM(apply_S_cM(apply_S_cM(b_one)))),
    ("M_x", b_x),
    ("M_q", b_q),
    ("S*M_x", apply_S_cM(b_x)),
    ("M_x*S", b_mul(b_x, apply_S_cM(b_one))),
    ("M_P", P_biv),
    ("S*M_P", apply_S_cM(P_biv)),
    ("M_P*S", b_mul(P_biv, apply_S_cM(b_one))),
    ("(S - 1)", b_add(apply_S_cM(b_one), b_one, Fraction(-1))),
    ("(S - 1)^2", b_add(apply_S_cM(b_add(apply_S_cM(b_one), b_one, Fraction(-1))), b_add(apply_S_cM(b_one), b_one, Fraction(-1)), Fraction(-1))),
    ("(1-qx)*S + x", b_add(b_mul(b_1mqx, apply_S_cM(b_one)), b_x)),
    ("S^2 + P*S + 1", b_add(b_add(apply_S_cM(apply_S_cM(b_one)), b_mul(P_biv, apply_S_cM(b_one))), b_one)),
]

m_passed = 0
for name, cW in words_M:
    WM = b_mul(cW, M_biv)
    lhs = b_mul(cW, b_S(WM, 1))
    rhs = b_mul(b_mul(b_S(cW, 1), Pinv_biv), WM)
    assert lhs == rhs, f"F_P<S_{{x,q}}> pushforward failed on {name}"
    m_passed += 1
print(f"F_P<S_{{x,q}}> pushforward on M(x;q) (x^{X2} q^{Q2}): {m_passed}/{len(words_M)} PASS")

# Same for P(x;q) in Q(q,x)<S_{x,q}>: S_{x,q}(P) = (1-qx)*P
def apply_S_cP(c):
    return b_mul(b_S(c, 1), b_1mqx)

words_P = [
    ("I", b_one),
    ("S", apply_S_cP(b_one)),
    ("S^2", apply_S_cP(apply_S_cP(b_one))),
    ("S^3", apply_S_cP(apply_S_cP(apply_S_cP(b_one)))),
    ("M_x", b_x),
    ("M_q", b_q),
    ("S*M_x", apply_S_cP(b_x)),
    ("M_x*S", b_mul(b_x, apply_S_cP(b_one))),
    ("(S - 1)", b_add(apply_S_cP(b_one), b_one, Fraction(-1))),
    ("(S - 1)^2", b_add(apply_S_cP(b_add(apply_S_cP(b_one), b_one, Fraction(-1))), b_add(apply_S_cP(b_one), b_one, Fraction(-1)), Fraction(-1))),
    ("S*M_x*S", apply_S_cP(b_mul(b_x, apply_S_cP(b_one)))),
    ("(1+x)*S - q", b_add(b_mul(b_add(b_one, b_x), apply_S_cP(b_one)), b_q, Fraction(-1))),
]

p_passed = 0
for name, cW in words_P:
    WP = b_mul(cW, P_biv)
    lhs = b_mul(cW, b_S(WP, 1))
    rhs = b_mul(b_mul(b_S(cW, 1), b_1mqx), WP)
    assert lhs == rhs, f"Q(q,x)<S_{{x,q}}> pushforward failed on {name}"
    p_passed += 1
print(f"Q(q,x)<S_{{x,q}}> pushforward on P(x;q) (x^{X2} q^{Q2}): {p_passed}/{len(words_P)} PASS")

# --- 3. Exact mod-p full-rank non-existence check for Sigma_2^(3 mod 4) over Q(lambda) ---
# On Gamma_0(4), lambda = theta_2^4 / theta_3^4 = 16 q prod_{n>=1} ((1+q^{2n})/(1+q^{2n-1}))^8 ...
# Easier exact formula: theta_3(q) = sum q^{k^2}, theta_4(q) = sum (-1)^k q^{k^2}, lambda = 1 - theta_4^4 / theta_3^4!
MOD = 1000003
def m_mul(a, b, N):
    c = [0] * (N + 1)
    for i in range(N + 1):
        ai = a[i]
        if ai == 0: continue
        for j in range(N + 1 - i):
            c[i + j] = (c[i + j] + ai * b[j]) % MOD
    return c

def m_inv(a, N):
    inv0 = pow(a[0], MOD - 2, MOD)
    res = [0] * (N + 1)
    res[0] = inv0
    for n in range(1, N + 1):
        acc = 0
        for k in range(1, n + 1):
            acc = (acc + a[k] * res[n - k]) % MOD
        res[n] = (-acc * inv0) % MOD
    return res

def m_pow(a, e, N):
    res = [0] * (N + 1); res[0] = 1
    base = list(a)
    while e > 0:
        if e & 1: res = m_mul(res, base, N)
        base = m_mul(base, base, N)
        e >>= 1
    return res

def m_deriv_q(a, N):
    # d/dq
    return [(a[i + 1] * (i + 1)) % MOD for i in range(N)] + [0]

N_L = 130
th3 = [0] * (N_L + 1); th4 = [0] * (N_L + 1)
th3[0] = 1; th4[0] = 1
k = 1
while k * k <= N_L:
    th3[k * k] = 2
    th4[k * k] = 2 if k % 2 == 0 else MOD - 2
    k += 1

th3_4 = m_pow(th3, 4, N_L)
th4_4 = m_pow(th4, 4, N_L)
ratio_4 = m_mul(th4_4, m_inv(th3_4, N_L), N_L)
lam = [((1 if i == 0 else 0) - ratio_4[i]) % MOD for i in range(N_L + 1)]
# d/d(lambda) = (1 / (d(lambda)/dq)) * d/dq
dlam_dq = m_deriv_q(lam, N_L)
# note dlam_dq[0] = 16 != 0 mod MOD!
inv_dlam_dq = m_inv(dlam_dq, N_L - 1)

def D_lam(f, max_n):
    df = [(f[i + 1] * (i + 1)) % MOD for i in range(max_n)]
    res = [0] * max_n
    for i in range(max_n):
        ai = df[i]
        if ai == 0: continue
        for j in range(max_n - i):
            res[i + j] = (res[i + j] + ai * inv_dlam_dq[j]) % MOD
    return res

def rank_mod_p(rows, ncols):
    # Gaussian elimination mod MOD
    mat = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i; break
        if piv is None: continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv_p = pow(mat[r][c], MOD - 2, MOD)
        mat[r] = [(x * inv_p) % MOD for x in mat[r]]
        for i in range(r + 1, len(mat)):
            fac = mat[i][c]
            if fac != 0:
                mat[i] = [(mat[i][j] - fac * mat[r][j]) % MOD for j in range(ncols)]
        r += 1
    return r

def test_ode_lam(series, order, deg, n_eqs=90):
    # Test sum_{r=0}^{order} sum_{d=0}^{deg} c_{r,d} lam^d D_lam^r(series) = 0
    derivs = [list(series[:N_L])]
    for r in range(1, order + 1):
        derivs.append(D_lam(derivs[-1], N_L - r))
    lam_pows = [[1] + [0] * (N_L - 1)]
    for d in range(1, deg + 1):
        lam_pows.append(m_mul(lam_pows[-1], lam[:N_L], N_L - 1))
    cols = []
    for r in range(order + 1):
        for d in range(deg + 1):
            prod = m_mul(lam_pows[d], derivs[r], n_eqs - 1)
            cols.append(prod[:n_eqs])
    # Transpose to n_eqs rows x n_cols cols
    ncols = len(cols)
    rows = [[cols[c][i] for c in range(ncols)] for i in range(n_eqs)]
    rk = rank_mod_p(rows, ncols)
    return rk, ncols

S2_chi_m = [0] + [sum((0 if d%2==0 else (1 if d%4==1 else -1)) * d**2 for d in range(1, n+1) if n%d==0) % MOD for n in range(1, N_L + 1)]
S2_mod3_m = [0] + [sum(d**2 for d in range(1, n+1) if n%d==0 and d%4==3) % MOD for n in range(1, N_L + 1)]

S2_chi_hom = [((1 if i == 0 else 0) - 4 * S2_chi_m[i]) % MOD for i in range(N_L + 1)]
rk_chi4, nc_chi4 = test_ode_lam(S2_chi_hom, order=4, deg=7, n_eqs=90)
rk_chi5, nc_chi5 = test_ode_lam(S2_chi_m, order=5, deg=10, n_eqs=110)
rk_mod3, nc_mod3 = test_ode_lam(S2_mod3_m, order=6, deg=10, n_eqs=115)
print(f"Control 1 - 4*Sigma_2^(chi_-4) = (1-lam)*u^3 over Q(lambda) (ord<=4, deg<=7): rank={rk_chi4}/{nc_chi4} (nullity={nc_chi4 - rk_chi4})")
print(f"Control Sigma_2^(chi_-4) over Q(lambda) (ord<=5, deg<=10): rank={rk_chi5}/{nc_chi5} (nullity={nc_chi5 - rk_chi5})")
print(f"Untwisting correction Sigma_2^(3 mod 4) over Q(lambda) (ord<=6, deg<=10): rank={rk_mod3}/{nc_mod3} (nullity={nc_mod3 - rk_mod3})")
assert nc_chi4 - rk_chi4 > 0
assert nc_chi5 - rk_chi5 > 0
assert rk_mod3 == nc_mod3
