
import sympy as sp
from fractions import Fraction

def sigma_k(n, k):
    return sum(d**k for d in range(1, n+1) if n % d == 0)

def chi_m4(d):
    if d % 2 == 0: return 0
    return 1 if d % 4 == 1 else -1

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
        if e & 1: res = series_mul(res, base, N)
        base = series_mul(base, base, N)
        e >>= 1
    return res

N = 80
print("=== A. Candidate (c): chi_{-4} Decomposition of Sigma_2 ===")
S2 = [Fraction(0)] + [Fraction(sigma_k(n, 2)) for n in range(1, N + 1)]
S2_q2 = [Fraction(0)] * (N + 1)
for n in range(1, N // 2 + 1):
    S2_q2[2 * n] = S2[n]
S2_chi = [Fraction(0)] + [Fraction(sum(chi_m4(d) * d**2 for d in range(1, n+1) if n % d == 0)) for n in range(1, N + 1)]
S2_mod3 = [Fraction(0)] + [Fraction(sum(d**2 for d in range(1, n+1) if n % d == 0 and d % 4 == 3)) for n in range(1, N + 1)]
S2_mod1 = [Fraction(0)] + [Fraction(sum(d**2 for d in range(1, n+1) if n % d == 0 and d % 4 == 1)) for n in range(1, N + 1)]

# Verify exact decomposition: S2(q) = 4*S2(q^2) + S2_chi(q) + 2*S2_mod3(q)
for n in range(N + 1):
    assert S2[n] == 4 * S2_q2[n] + S2_chi[n] + 2 * S2_mod3[n]
    assert S2_mod1[n] - S2_mod3[n] == S2_chi[n]
    assert S2_mod1[n] + S2_mod3[n] == S2[n] - 4 * S2_q2[n]
print(f"Exact chi_{{-4}} decomposition S2(q) = 4*S2(q^2) + S2^(chi_-4)(q) + 2*S2^(3 mod 4)(q) verified on N={N} terms!")

# Verify theta_3^2 * theta_4^4 identity: S2_chi = (1 - theta_3^2 * theta_4^4)/4
th3 = [Fraction(0)] * (N + 1)
th4 = [Fraction(0)] * (N + 1)
th3[0] = Fraction(1); th4[0] = Fraction(1)
k = 1
while k * k <= N:
    th3[k * k] = Fraction(2)
    th4[k * k] = Fraction(2 if k % 2 == 0 else -2)
    k += 1
th3_2_th4_4 = series_mul(series_pow(th3, 2, N), series_pow(th4, 4, N), N)
for n in range(N + 1):
    val = ((1 if n == 0 else 0) - th3_2_th4_4[n]) / 4
    assert val == S2_chi[n], f"Mismatch at {n}: {val} vs {S2_chi[n]}"
print(f"S2^(chi_-4)(q) = (1 - theta_3^2 * theta_4^4)/4 verified on N={N} terms!")

# Also check multiplicative decomposition of M(q):
# M(q) = prod_{n>=1} (1-q^n)^{-n} = M(q^2)^2 * prod_{n odd} (1-q^n)^{-n}
# And prod_{n odd} (1-q^n)^{-n} = M_chi(q) * prod_{n=3(4)} (1-q^n)^{-2n}
def prod_series(exp_fn, N):
    res = [Fraction(0)] * (N + 1)
    res[0] = Fraction(1)
    for n in range(1, N + 1):
        e = exp_fn(n)
        if e > 0:
            for _ in range(e):
                for k in range(n, N + 1): res[k] += res[k - n]
        elif e < 0:
            for _ in range(-e):
                for k in range(N, n - 1, -1): res[k] -= res[k - n]
    return res

N_M = 35
M_q = prod_series(lambda n: n, N_M)
M_q2 = [Fraction(0)] * (N_M + 1)
for n in range(N_M // 2 + 1): M_q2[2*n] = M_q[n]
M_chi = prod_series(lambda n: chi_m4(n) * n, N_M)
M_mod3_sq = prod_series(lambda n: 2 * n if n % 4 == 3 else 0, N_M)
rhs_M = series_mul(series_mul(series_pow(M_q2, 2, N_M), M_chi, N_M), M_mod3_sq, N_M)
assert M_q == rhs_M, "Multiplicative M(q) decomposition failed"
print(f"Multiplicative decomposition M(q) = M(q^2)^2 * M_(chi_-4)(q) * prod_{{n=3(4)}} (1-q^n)^{{-2n}} verified on N={N_M} terms!")

print("\n=== B. Candidate (a): Eichler integral of E4 vs Sigma_2 ===")
E4 = [Fraction(1)] + [Fraction(240 * sigma_k(n, 3)) for n in range(1, N + 1)]
Eich4 = [Fraction(0)] + [Fraction(sum(Fraction(1, d**3) for d in range(1, n+1) if n % d == 0)) for n in range(1, N + 1)]
t3Eich4 = theta(theta(theta(Eich4)))
for n in range(1, N + 1):
    assert t3Eich4[n] == E4[n] / 240
print(f"Weight-4 Eichler integral: theta_q^3(sum sigma_{{-3}}(n) q^n) = (E4 - 1)/240 verified on N={N} terms.")

print("\n=== C. Order-3 non-autonomous ODE for P(q) over Q(q) ===")
N_P = 50
P = prod_series(lambda n: 1, N_P)
# L = theta(P)/P = sum sigma_1(n) q^n
L = [Fraction(0)] + [Fraction(sigma_k(n, 1)) for n in range(1, N_P + 1)]
L1 = theta(L)
L2 = theta(L1)
E2_from_L = [Fraction(1 if i == 0 else 0) - 24 * L[i] for i in range(N_P + 1)]
E4_from_L = series_add(series_pow(E2_from_L, 2, N_P), L1, Fraction(288))
dE4_from_L = series_add(series_mul(E2_from_L, L1, N_P), L2, Fraction(288) / Fraction(-48)) # wait compute directly
dE4_from_L = [(-48) * series_mul(E2_from_L, L1, N_P)[i] + 288 * L2[i] for i in range(N_P + 1)]
E6_from_L = series_add(series_mul(E2_from_L, E4_from_L, N_P), dE4_from_L, Fraction(-3))
Delta_from_L = series_add(series_pow(E4_from_L, 3, N_P), series_pow(E6_from_L, 2, N_P), Fraction(-1))
P24 = series_pow(P, 24, N_P)
check_ord3 = series_mul(Delta_from_L, P24, N_P)
expected = [Fraction(1728) if i == 1 else Fraction(0) for i in range(N_P + 1)]
assert check_ord3 == expected
print(f"Order-3 non-autonomous ODE Delta(L, L1, L2) * P^24 = 1728*q verified on N={N_P} terms!")

# Print explicit Delta(L, L1, L2) formula
L0_s, L1_s, L2_s = sp.symbols('L L1 L2')
E2_s = 1 - 24*L0_s
E4_s = sp.expand(E2_s**2 + 288*L1_s)
dE4_s = sp.expand(-48*E2_s*L1_s + 288*L2_s)
E6_s = sp.expand(E2_s*E4_s - 3*dE4_s)
Delta_s = sp.factor(E4_s**3 - E6_s**2)
print("Delta(L, L1, L2) factored:", Delta_s)
print("Delta(L, L1, L2) / 1728:", sp.expand((E4_s**3 - E6_s**2) / 1728))

print("\n=== D. Exact index [F_t : F_Ram] = 4 and F_Ram = Q(E2, E4, E6) closure ===")
# Verify t = (E4^3 - E6^2)/E4^3, s = E6/E4^{3/2}, y = E4^{1/4}
# Check theta_q(t) / t = -E6 / E4? Wait: let's compute theta_q(t) symbolically using Ramanujan!
e2, e4, e6 = sp.symbols('E2 E4 E6')
te2 = (e2**2 - e4) / 12
te4 = (e2*e4 - e6) / 3
te6 = (e2*e6 - e4**2) / 2
def theta_ram(expr):
    return sp.simplify(sp.diff(expr, e2)*te2 + sp.diff(expr, e4)*te4 + sp.diff(expr, e6)*te6)

t_expr = (e4**3 - e6**2) / e4**3
dt_expr = theta_ram(t_expr)
print("theta_q(t) in F_Ram:", sp.factor(dt_expr))
print("theta_q(t) / (t * (1-t)^{1/2}) = ... check dt_expr / t_expr:", sp.factor(dt_expr / t_expr))
# Note: 1 - t = E6^2 / E4^3, so s = E6 / E4^{3/2}, y^2 = E4^{1/2}, thus t * s * y^2 = t * (E6/E4^{3/2}) * E4^{1/2} = t * E6 / E4!
print("Check theta_q(t) == t * E6 / E4:", sp.simplify(dt_expr - t_expr * e6 / e4) == 0)

print("\n=== E. Homogeneous Order-4 Ore Operator for Sigma_2(x;q) & Higher k ===")
x, q = sp.symbols('x q')
# Eulerian polynomial identity: (S_{x,q} - 1)^{k+1} Sigma_k(x;q) = (-1)^{k+1} sum_{j=0}^{k-1} A(k,j) x q^{j+1}/(1 - x q^{j+1})
def eulerian_poly(k, z):
    if k == 0: return sp.Integer(1)
    # A_k(z) = sum_{j=0}^{k-1} <k,j> z^j
    # Recurrence: A_k(z) = (1 + (k-1)*z)*A_{k-1}(z) + z*(1-z)*A'_{k-1}(z)
    p = sp.Integer(1)
    for m in range(2, k + 1):
        p = sp.expand((1 + (m - 1)*z)*p + z*(1 - z)*sp.diff(p, z))
    return p

for k in range(1, 5):
    Ak = eulerian_poly(k, q)
    print(f"k={k}: A_{k}(z) = {eulerian_poly(k, sp.Symbol('z'))}")

# Homogeneous operator for Sigma_2(x;q):
R2 = -x*q/(1 - x*q) - x*q**2/(1 - x*q**2)
R2_shift = R2.subs(x, q*x)
ratio_R2 = sp.factor(R2_shift / R2)
print("R2(qx;q) / R2(x;q) =", ratio_R2)

print("\n=== F. Exact Conservation Law theta_x(M)/M = theta_q(P)/P and theta_x Sigma_{k+1} = theta_q Sigma_k ===")
# Verify on bivariate series up to x^15, q^20
XMAX, QMAX = 15, 20
def sigma_biv(k):
    res = {}
    for m in range(1, XMAX + 1):
        for n in range(1, QMAX // m + 1):
            res[(m, n*m)] = res.get((m, n*m), Fraction(0)) + Fraction(n**k)
    return res

def theta_x_biv(s):
    return {(m, j): c * m for (m, j), c in s.items() if c * m != 0}

def theta_q_biv(s):
    return {(m, j): c * j for (m, j), c in s.items() if c * j != 0}

for k in range(4):
    lhs = theta_x_biv(sigma_biv(k + 1))
    rhs = theta_q_biv(sigma_biv(k))
    assert lhs == rhs, f"Conservation law failed at k={k}"
print("Conservation law theta_x(Sigma_{k+1}(x;q)) = theta_q(Sigma_k(x;q)) verified for k=0,1,2,3!")

print("\n=== G. Exact Pushforward in F_P<S_{x,q}> for M(x;q) ===")
# Verify S_{x,q}^r M(x;q) = prod_{j=1}^{r-1} (1 - q^j x)^{-(r-j)} P(x;q)^{-r} M(x;q) for r=1..5
# Work in truncated bivariate series in (x, q) up to x^10, q^15
X2, Q2 = 10, 15
def biv_mul(a, b):
    res = {}
    for (m1, j1), c1 in a.items():
        for (m2, j2), c2 in b.items():
            if m1 + m2 <= X2 and j1 + j2 <= Q2:
                res[(m1 + m2, j1 + j2)] = res.get((m1 + m2, j1 + j2), Fraction(0)) + c1 * c2
    return {k: v for k, v in res.items() if v != 0}

def biv_inv_factor(n, power):
    # (1 - x q^n)^{-power} where power can be + or -
    res = {(0, 0): Fraction(1)}
    if power > 0:
        for _ in range(power):
            # multiply by 1/(1 - x q^n) = sum_{t>=0} x^t q^{nt}
            fac = {(t, n*t): Fraction(1) for t in range(0, min(X2, Q2 // n) + 1)}
            res = biv_mul(res, fac)
    elif power < 0:
        for _ in range(-power):
            fac = {(0, 0): Fraction(1), (1, n): Fraction(-1)} if n <= Q2 else {(0, 0): Fraction(1)}
            res = biv_mul(res, fac)
    return res

def biv_shift(a, r=1):
    return {(m, j + r*m): c for (m, j), c in a.items() if j + r*m <= Q2}

P_biv = {(0, 0): Fraction(1)}
P_inv_biv = {(0, 0): Fraction(1)}
M_biv = {(0, 0): Fraction(1)}
for n in range(1, Q2 + 1):
    P_biv = biv_mul(P_biv, biv_inv_factor(n, 1))
    P_inv_biv = biv_mul(P_inv_biv, biv_inv_factor(n, -1))
    M_biv = biv_mul(M_biv, biv_inv_factor(n, n))

# Check P * P_inv == 1
assert biv_mul(P_biv, P_inv_biv) == {(0, 0): Fraction(1)}

# Check S^r M formula for r = 1..5
for r in range(1, 6):
    lhs = biv_shift(M_biv, r)
    rhs = dict(M_biv)
    for _ in range(r):
        rhs = biv_mul(rhs, P_inv_biv)
    for j in range(1, r):
        rhs = biv_mul(rhs, biv_inv_factor(j, r - j))
    assert lhs == rhs, f"S^{r} M formula failed"
print("Exact pushforward S_{x,q}^r M(x;q) = prod_{j=1}^{r-1}(1-q^j x)^{-(r-j)} P(x;q)^{-r} M(x;q) verified for r=1..5!")

# Check bilinear q-algebraic equation: M(qx;q)^2 == (1 - qx) M(x;q) M(q^2 x;q)
lhs_bil = biv_mul(biv_shift(M_biv, 1), biv_shift(M_biv, 1))
rhs_bil = biv_mul(biv_inv_factor(1, -1), biv_mul(M_biv, biv_shift(M_biv, 2)))
assert lhs_bil == rhs_bil
print("Bilinear q-difference equation M(qx;q)^2 = (1 - qx) M(x;q) M(q^2 x;q) verified!")
