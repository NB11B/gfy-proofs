#!/usr/bin/env python3
"""
Exact computations for the [M1, M2] commutator, sigma_k classification (k=1..6),
and character-twist / level-4 repair tests.
All arithmetic is exact integers, exact Fractions, or exact finite-field rank certificates
(full rank mod p proves zero kernel over Q). Zero floats/decimals.
"""
from fractions import Fraction
import json

N = 210  # number of q-series terms (>= 200)
PRIME = 2305843009213693951  # 2^61 - 1, Mersenne prime

# ---------------------------------------------------------------------------
# 1. Exact integer q-series helpers (series represented as list of length N+1)
# ---------------------------------------------------------------------------
def sigma_k_list(k, nmax=N):
    s = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        dk = d ** k
        for m in range(d, nmax + 1, d):
            s[m] += dk
    return s

def chi_m4(n):
    r = n & 3
    if r == 1: return 1
    if r == 3: return -1
    return 0

def sigma_k_chi_list(k, nmax=N, twist_divisor=True):
    """If twist_divisor: sum_{d|n} chi_{-4}(d) d^k. Else: sum_{d|n} chi_{-4}(n/d) d^k."""
    s = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        dk = d ** k
        cd = chi_m4(d)
        for q_quot in range(1, nmax // d + 1):
            m = d * q_quot
            c = cd if twist_divisor else chi_m4(q_quot)
            if c:
                s[m] += c * dk
    return s

def poly_mul_int(a, b, nmax=N):
    res = [0] * (nmax + 1)
    for i in range(nmax + 1):
        ai = a[i]
        if ai == 0: continue
        for j in range(nmax + 1 - i):
            res[i + j] += ai * b[j]
    return res

def poly_inv_unit_int(a, nmax=N):
    """Invert a(q) in Z[[q]] assuming a[0] == 1."""
    assert a[0] == 1
    inv = [0] * (nmax + 1)
    inv[0] = 1
    for n in range(1, nmax + 1):
        s = 0
        for j in range(1, n + 1):
            s += a[j] * inv[n - j]
        inv[n] = -s
    return inv

def poly_mul_mod(a, b, p=PRIME, nmax=N):
    res = [0] * (nmax + 1)
    for i in range(nmax + 1):
        ai = a[i] % p
        if ai == 0: continue
        for j in range(nmax + 1 - i):
            res[i + j] = (res[i + j] + ai * b[j]) % p
    return res

def poly_inv_mod(a, p=PRIME, nmax=N):
    inv0 = pow(a[0] % p, p - 2, p)
    inv = [0] * (nmax + 1)
    inv[0] = inv0
    for n in range(1, nmax + 1):
        s = 0
        for j in range(1, n + 1):
            s = (s + a[j] * inv[n - j]) % p
        inv[n] = (-s * inv0) % p
    return inv

def theta_q_int(a):
    return [i * a[i] for i in range(len(a))]

def theta_q_mod(a, p=PRIME):
    return [(i * a[i]) % p for i in range(len(a))]

# ---------------------------------------------------------------------------
# 2. Build E2, E4, E6, Delta, t = 1728/j, and theta_3, theta_4, lambda
# ---------------------------------------------------------------------------
sig = {k: sigma_k_list(k, N) for k in range(1, 7)}
E2 = [1] + [-24 * sig[1][n] for n in range(1, N + 1)]
E4 = [1] + [240 * sig[3][n] for n in range(1, N + 1)]
E6 = [1] + [-504 * sig[5][n] for n in range(1, N + 1)]

E4_2 = poly_mul_int(E4, E4, N)
E4_3 = poly_mul_int(E4_2, E4, N)
E6_2 = poly_mul_int(E6, E6, N)
Delta_1728 = [E4_3[n] - E6_2[n] for n in range(N + 1)]
assert all(x % 1728 == 0 for x in Delta_1728)
Delta = [x // 1728 for x in Delta_1728]
assert Delta[0] == 0 and Delta[1] == 1 and Delta[2] == -24

inv_E4_3 = poly_inv_unit_int(E4_3, N)
t_q = poly_mul_int(Delta_1728, inv_E4_3, N)
assert t_q[0] == 0 and t_q[1] == 1728

# Verify theta_q(t) = (E6 / E4) * t, i.e. E4 * theta_q(t) == E6 * t
lhs_dt = poly_mul_int(E4, theta_q_int(t_q), N)
rhs_dt = poly_mul_int(E6, t_q, N)
assert lhs_dt == rhs_dt, "theta_q(t) != (E6/E4)*t!"

# Exact ratio E4 / E6 = theta_t / theta_q in Z[[q]]
E4_over_E6 = poly_mul_int(E4, poly_inv_unit_int(E6, N), N)

print("=== BASIC SL2(Z) IDENTITIES VERIFIED ON N =", N, "===")
print("t(q) first 8 coeffs:", t_q[:8])
print("E4/E6 (= theta_t/theta_q) first 8 coeffs:", E4_over_E6[:8])

# Verify Ramanujan system on N terms:
# theta_q E2 = (E2^2 - E4)/12, theta_q E4 = (E2*E4 - E6)/3, theta_q E6 = (E2*E6 - E4^2)/2
assert [12 * x for x in theta_q_int(E2)] == [poly_mul_int(E2, E2, N)[n] - E4[n] for n in range(N + 1)]
assert [3 * x for x in theta_q_int(E4)] == [poly_mul_int(E2, E4, N)[n] - E6[n] for n in range(N + 1)]
assert [2 * x for x in theta_q_int(E6)] == [poly_mul_int(E2, E6, N)[n] - E4_2[n] for n in range(N + 1)]
print("Ramanujan ODE system verified exactly on N =", N)

# Compute Bell / composition matrix C_{n,r} = [q^n] t(q)^r for r = 1..6, n = 1..6
t_pow = [None] * 7
t_pow[1] = t_q[:10]
for r in range(2, 7):
    t_pow[r] = poly_mul_int(t_pow[r-1] + [0]*(N+1-10), t_q, 9)[:10]
print("\n=== Composition kernel C_{n,r} = [q^n] t(q)^r (1<=n,r<=5) ===")
for n in range(1, 6):
    print(f"n={n}:", [t_pow[r][n] for r in range(1, 6)])

# ---------------------------------------------------------------------------
# 3. Gamma(2) / Gamma_0(4) theta series (in q_2 = q^{1/2} or in q directly!)
# Note: theta_3(q) = sum_{m in Z} q^{m^2}, theta_4(q) = sum_{m in Z} (-1)^m q^{m^2}
# theta_2(q)^4 = theta_3(q)^4 - theta_4(q)^4 = 16 q + 64 q^2 + ... (in Z[[q]]!)
# Hauptmodul for Gamma(2) / Gamma_0(4): lambda(q) = theta_2(q)^4 / theta_3(q)^4 = 16 q - 128 q^2 + ...
# ---------------------------------------------------------------------------
th3 = [0] * (N + 1)
th4 = [0] * (N + 1)
th3[0] = 1
th4[0] = 1
m = 1
while m * m <= N:
    th3[m * m] = 2
    th4[m * m] = 2 if (m % 2 == 0) else -2
    m += 1

th3_2 = poly_mul_int(th3, th3, N)
th4_2 = poly_mul_int(th4, th4, N)
th3_4 = poly_mul_int(th3_2, th3_2, N)
th4_4 = poly_mul_int(th4_2, th4_2, N)
th2_4 = [th3_4[n] - th4_4[n] for n in range(N + 1)]
assert th2_4[0] == 0 and th2_4[1] == 16

lam_q = poly_mul_int(th2_4, poly_inv_unit_int(th3_4, N), N)
assert lam_q[0] == 0 and lam_q[1] == 16
print("\n=== Gamma(2) / Gamma_0(4) ===")
print("lambda(q) = theta_2^4/theta_3^4 first 8 coeffs:", lam_q[:8])
# Check theta_q(lambda) = (1/2) * lambda * (1 - lambda) * theta_3^4  (Wait: let's check exact factor!)
# Recall: theta_q = q d/dq; with q = exp(i pi tau), q d/dq = (1/(i pi)) d/dtau.
# Wait: for q = e^{i pi tau} (Jacobi nome), lambda = 16 q - 128 q^2 + ..., and theta_3(q)^2 = 1 + 4q + 4q^2 + ...
# Let's check ratio theta_q(lambda) / (lambda * (1 - lambda) * th3_4)
one_minus_lam = [1 - lam_q[0]] + [-lam_q[n] for n in range(1, N + 1)]
prod_lam = poly_mul_int(poly_mul_int(lam_q, one_minus_lam, N), th3_4, N)
dlam = theta_q_int(lam_q)
# Find rational ratio dlam[1] / prod_lam[1]
ratio_lam = Fraction(dlam[1], prod_lam[1])
assert all(dlam[n] * ratio_lam.denominator == prod_lam[n] * ratio_lam.numerator for n in range(N + 1))
print(f"VERIFIED on N={N}: theta_q(lambda) = ({ratio_lam}) * lambda * (1 - lambda) * theta_3^4")

# Check chi_{-4}-twisted divisor sums against theta_3^2, theta_4^2, theta_2^4!
# Weight 1: th3^2 = 1 + 4 * sum_{n>=1} (sum_{d|n} chi_{-4}(d)) q^n
sig0_chi = sigma_k_chi_list(0, N, twist_divisor=True)
assert th3_2 == [1] + [4 * sig0_chi[n] for n in range(1, N + 1)]
print(f"VERIFIED on N={N}: theta_3(q)^2 = 1 + 4 * Sigma_0^(chi_-4)(q)")

# Weight 3, 5, 7: check Sigma_k^(chi_-4) and tilde_Sigma_k^(chi_-4) for k = 2, 4, 6
# In M_{2m+1}(Gamma_0(4), chi_{-4}), a basis is { th3^{2(2m+1-2j)} * th4^{4j} : j=0..m } (dim m+1)!
# Wait: let's check using exact Fraction linear algebra!
def solve_linear_fraction(rows, rhs):
    """Solve A x = rhs over Fraction; return x or None."""
    m_rows = len(rows)
    n_cols = len(rows[0])
    M = [[Fraction(rows[i][j]) for j in range(n_cols)] + [Fraction(rhs[i])] for i in range(m_rows)]
    piv_cols = []
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, m_rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(m_rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n_cols + 1)]
        piv_cols.append(c)
        r += 1
    for i in range(r, m_rows):
        if M[i][n_cols] != 0:
            return None
    if len(piv_cols) < n_cols:
        # return particular solution
        x = [Fraction(0)] * n_cols
        for idx, c in enumerate(piv_cols):
            x[c] = M[idx][n_cols]
        return x
    return [M[idx][n_cols] for idx in range(n_cols)]

print("\n=== EVEN-k TWISTED DIVISOR SUMS ON GAMMA_0(4) (chi_-4) ===")
# Build powers of th3^2 and th4^4
th3_2_pows = [[1] + [0]*N]
for e in range(1, 10):
    th3_2_pows.append(poly_mul_int(th3_2_pows[-1], th3_2, N))
th4_4_pows = [[1] + [0]*N]
for e in range(1, 6):
    th4_4_pows.append(poly_mul_int(th4_4_pows[-1], th4_4, N))

for k in [2, 4, 6]:
    w = k + 1  # weight 3, 5, 7
    # Basis of M_w(Gamma_0(4), chi_-4): th3^{2*(w - 2j)} * th4^{4j} for j = 0 .. (w-1)//2
    # Wait: dim M_w(Gamma_0(4), chi_-4) = (w+1)//2 = k//2 + 1
    basis = []
    labels = []
    for j in range(k // 2 + 1):
        b = poly_mul_int(th3_2_pows[w - 2*j], th4_4_pows[j], N)
        basis.append(b)
        labels.append(f"th3^{2*(w-2*j)}*th4^{4*j}")
    for name, twist_d in [(f"Sigma_{k}^(chi_-4) (sum chi(d) d^{k})", True),
                          (f"tilde_Sigma_{k}^(chi_-4) (sum chi(n/d) d^{k})", False)]:
        s_chi = sigma_k_chi_list(k, N, twist_divisor=twist_d)
        # Solve on n = 1 .. 30 (constant term c0 free, so include [1,0,...] or solve for c0 + s_chi!)
        # Actually, Eisenstein series has constant term c0! So include c0 = -basis_const:
        # i.e. find coeffs a_j such that sum a_j basis[j][n] == s_chi[n] for all n >= 1!
        rows = [[basis[j][n] for j in range(len(basis))] for n in range(1, 35)]
        rhs = [s_chi[n] for n in range(1, 35)]
        sol = solve_linear_fraction(rows, rhs)
        if sol is not None:
            # Verify on ALL N terms!
            ok = True
            c0 = sum(sol[j] * basis[j][0] for j in range(len(basis)))
            for n in range(1, N + 1):
                val = sum(sol[j] * basis[j][n] for j in range(len(basis)))
                if val != s_chi[n]:
                    ok = False
                    break
            expr = " + ".join(f"({sol[j]})*{labels[j]}" for j in range(len(basis)) if sol[j] != 0)
            print(f"  {name}: MATCH={ok} (N={N}), const={c0}, expr = {expr}")
        else:
            print(f"  {name}: NO MATCH in M_{w}(Gamma_0(4), chi_-4)")

# ---------------------------------------------------------------------------
# 4. Exact mod-p rank engine for ODE searches over Q(t), Q(t, sqrt(1-t)), Q(lambda), Q(q, E2, E4, E6)
# ---------------------------------------------------------------------------
def rank_mod_p(cols, n_rows, p=PRIME):
    """cols is a list of columns, each of length n_rows. Returns (rank, kernel_basis_vectors)."""
    n_cols = len(cols)
    # Build row-major matrix
    M = [[cols[c][r] % p for c in range(n_cols)] for r in range(n_rows)]
    piv_cols = []
    piv_rows = []
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, n_rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_pv = pow(M[r][c], p - 2, p)
        row_r = M[r]
        for j in range(c, n_cols):
            row_r[j] = (row_r[j] * inv_pv) % p
        for i in range(n_rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                row_i = M[i]
                for j in range(c, n_cols):
                    row_i[j] = (row_i[j] - fac * row_r[j]) % p
        piv_cols.append(c)
        piv_rows.append(r)
        r += 1
    free_cols = [c for c in range(n_cols) if c not in set(piv_cols)]
    ker = []
    for fc in free_cols:
        v = [0] * n_cols
        v[fc] = 1
        for idx, pc in enumerate(piv_cols):
            v[pc] = (-M[idx][fc]) % p
        ker.append(v)
    return r, ker

def search_ode_in_coord_mod_p(f_q, coord_q, dcoord_q, max_order, max_deg, n_terms=200, p=PRIME, extra_q=None):
    """
    Search for homogeneous linear ODE sum_{i=0}^{ord} p_i(coord) D_coord^i f = 0
    where D_coord = (1 / theta_q(coord)) * theta_q.
    To avoid poles at q=0 (since coord = c*q + ...), use theta_coord = coord * D_coord = (coord / theta_q(coord)) * theta_q!
    Notice: coord / theta_q(coord) is a UNIT in F_p[[q]] (constant term 1)!
    And an ODE in theta_coord of order r and degree d is equivalent to an ODE in D_coord of order r and degree <= d + r!
    If extra_q is provided (e.g. sqrt(1-t)), allow p_i(coord) + extra_q * q_i(coord).
    """
    # Compute u = coord / theta_q(coord) mod p (shift out factor of q)
    # coord_q[0] == 0, coord_q[1] != 0
    c_shift = coord_q[1:n_terms+1]
    dc_shift = dcoord_q[1:n_terms+1]
    u_q = poly_mul_mod(c_shift, poly_inv_mod(dc_shift, p, n_terms - 1), p, n_terms - 1)
    # u_q has length n_terms (indices 0..n_terms-1)
    # Build derivatives D^i f where D = theta_coord = u_q * theta_q
    f_mod = [x % p for x in f_q[:n_terms]]
    derivs = [f_mod]
    for i in range(1, max_order + 1):
        th = theta_q_mod(derivs[-1], p)
        derivs.append(poly_mul_mod(u_q, th, p, n_terms - 1))
    # Build powers of coord_q mod p
    c_mod = [x % p for x in coord_q[:n_terms]]
    c_pows = [[1] + [0] * (n_terms - 1)]
    for d in range(1, max_deg + 1):
        c_pows.append(poly_mul_mod(c_pows[-1], c_mod, p, n_terms - 1))
    ex_mod = [x % p for x in extra_q[:n_terms]] if extra_q is not None else None

    # Search increasing order r = 1..max_order
    for r in range(1, max_order + 1):
        cols = []
        for i in range(r + 1):
            for d in range(max_deg + 1):
                cols.append(poly_mul_mod(c_pows[d], derivs[i], p, n_terms - 1))
                if ex_mod is not None:
                    cols.append(poly_mul_mod(ex_mod, cols[-1], p, n_terms - 1))
        # Use rows 0..n_terms-1
        rk, ker = rank_mod_p(cols, n_terms, p)
        if len(ker) > 0:
            return (r, max_deg, len(ker), len(cols))
    return None

print("\n=== ODE SEARCHES ON N = 200 TERMS (EXACT MOD-p RANK CERTIFICATES) ===")
# Precompute sqrt(1-t) = E6 / E4^{3/2} mod p (actually s^2 = 1-t, s[0]=1)
# Compute s(q) = sqrt(1 - t(q)) mod p via Newton/binomial
one_minus_t_mod = [(1 - t_q[0]) % PRIME] + [(-t_q[n]) % PRIME for n in range(1, N + 1)]
# s[0] = 1, 2*s[0]*s[n] = (1-t)[n] - sum_{j=1}^{n-1} s[j]*s[n-j]
s_mod = [0] * (N + 1)
s_mod[0] = 1
inv2 = (PRIME + 1) // 2
for n in range(1, N + 1):
    acc = one_minus_t_mod[n]
    for j in range(1, n):
        acc = (acc - s_mod[j] * s_mod[n - j]) % PRIME
    s_mod[n] = (acc * inv2) % PRIME

dt_q = theta_q_int(t_q)
dlam_q = theta_q_int(lam_q)

print("--- Over Q(t) [order <= 8, deg <= 10, N=200] ---")
for k in range(1, 7):
    res = search_ode_in_coord_mod_p(sig[k], t_q, dt_q, max_order=8, max_deg=10, n_terms=200)
    print(f"  Sigma_{k}(q) over Q(t): {res}")

print("--- Over Q(t, sqrt(1-t)) [order <= 6, deg <= 8, N=200] ---")
for k in [2, 4, 6]:
    res = search_ode_in_coord_mod_p(sig[k], t_q, dt_q, max_order=6, max_deg=8, n_terms=200, extra_q=s_mod)
    print(f"  Sigma_{k}(q) over Q(t, sqrt(1-t)): {res}")

print("--- Over Q(lambda) [order <= 8, deg <= 10, N=200] ---")
for k in range(1, 7):
    res = search_ode_in_coord_mod_p(sig[k], lam_q, dlam_q, max_order=8, max_deg=10, n_terms=200)
    print(f"  untwisted Sigma_{k}(q) over Q(lambda): {res}")

print("--- Twisted Sigma_k^(chi_-4) over Q(lambda) [order <= 8, deg <= 8, N=200] ---")
for k in [2, 4, 6]:
    sk_chi = sigma_k_chi_list(k, N, twist_divisor=True)
    res = search_ode_in_coord_mod_p(sk_chi, lam_q, dlam_q, max_order=8, max_deg=8, n_terms=200)
    print(f"  Sigma_{k}^(chi_-4)(q) over Q(lambda): {res}")

# ---------------------------------------------------------------------------
# 5. Test membership of Sigma_k (k=2,4,6) in Ramanujan field Q(q, E2, E4, E6)
#    Search for P(q, E2, E4, E6) - Sigma_k * Q(q, E2, E4, E6) == 0
#    with deg_q <= 3 and total degree in (E2, E4, E6) <= 3 (20 monomials * 4 = 80 each, 160 cols on 200 rows)
# ---------------------------------------------------------------------------
print("\n--- Rational membership in Ramanujan field Q(q, E2, E4, E6) [deg_q<=2, totdeg(E)<=3, N=200] ---")
n_t = 200
E2_m = [x % PRIME for x in E2[:n_t]]
E4_m = [x % PRIME for x in E4[:n_t]]
E6_m = [x % PRIME for x in E6[:n_t]]
# Precompute monomials E2^a E4^b E6^c with a+b+c <= 3
monoms = []
for a in range(4):
    for b in range(4 - a):
        for c in range(4 - a - b):
            m_ser = [1] + [0] * (n_t - 1)
            for _ in range(a): m_ser = poly_mul_mod(m_ser, E2_m, PRIME, n_t - 1)
            for _ in range(b): m_ser = poly_mul_mod(m_ser, E4_m, PRIME, n_t - 1)
            for _ in range(c): m_ser = poly_mul_mod(m_ser, E6_m, PRIME, n_t - 1)
            for dq in range(3): # q^0, q^1, q^2
                shifted = [0] * dq + m_ser[:n_t - dq]
                monoms.append(shifted)

for k in [2, 4, 6]:
    sk_m = [x % PRIME for x in sig[k][:n_t]]
    cols = list(monoms) + [poly_mul_mod(sk_m, mon, PRIME, n_t - 1) for mon in monoms]
    rk, ker = rank_mod_p(cols, n_t, PRIME)
    print(f"  Sigma_{k} in Q(q, E2, E4, E6) (cols={len(cols)}, rows={n_t}): rank={rk}, nullity={len(ker)}")
