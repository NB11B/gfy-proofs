
import sympy as sp
from sympy import Rational, symbols, factor, simplify, Matrix, diff, cancel, expand, denom

N = 90

def theta_bin(A, B, C, N):
    D = 4*A*C - B*B
    res = [0] * N
    bmax = int((4*A*N / D)**0.5) + 2
    for b in range(-bmax, bmax + 1):
        rem = 4*A*N - D*b*b
        if rem < 0: continue
        s = int(rem**0.5) + 2
        amin = (-B*b - s) // (2*A) - 1
        amax = (-B*b + s) // (2*A) + 1
        for a in range(amin, amax + 1):
            val = A*a*a + B*a*b + C*b*b
            if 0 <= val < N: res[val] += 1
    return [Rational(v) for v in res]

def mul_s(a, b, M):
    res = [Rational(0)] * M
    for i in range(M):
        if a[i] == 0: continue
        for j in range(M - i):
            if b[j] != 0: res[i+j] += a[i] * b[j]
    return res

def inv_s(a, M):
    inv0 = Rational(1, a[0])
    res = [Rational(0)] * M
    res[0] = inv0
    for n in range(1, M):
        s = Rational(0)
        for k in range(1, n + 1):
            if a[k] != 0 and res[n-k] != 0: s += a[k] * res[n-k]
        res[n] = -s * inv0
    return res

def div_laurent(sa, a, sb, b):
    ia = next(i for i, v in enumerate(a) if v != 0)
    ib = next(i for i, v in enumerate(b) if v != 0)
    M = min(len(a) - ia, len(b) - ib)
    return (sa + ia) - (sb + ib), mul_s(a[ia:ia+M], inv_s(b[ib:ib+M], M), M)

def theta_laurent(s, c):
    return s, [(s + i) * v for i, v in enumerate(c)]

def sigma_k(n, k):
    s = 0
    for d in range(1, n + 1):
        if n % d == 0: s += d**k
    return s

th1 = theta_bin(1, 1, 8, N)
th2 = theta_bin(2, 1, 4, N)
u31 = [(th1[i] - th2[i]) / 2 for i in range(N)]
f2 = mul_s(u31, u31, N)
g = mul_s(th2, u31, N)
f1 = [g[i] - g[2] * f2[i] for i in range(N)]

sx, xc = div_laurent(0, f1, 0, f2)
stx, txc = theta_laurent(sx, xc)
sY, Yc = div_laurent(stx, txc, 0, f2)
stf2, tf2c = theta_laurent(0, f2)
sP, Pc = div_laurent(stf2, tf2c, 0, f2)

E2 = [Rational(1)] + [Rational(-24 * sigma_k(n, 1)) for n in range(1, N)]
E4 = [Rational(1)] + [Rational(240 * sigma_k(n, 3)) for n in range(1, N)]
E6 = [Rational(1)] + [Rational(-504 * sigma_k(n, 5)) for n in range(1, N)]
E2_31 = [Rational(0)] * N
for i in range(N):
    if 31*i < N: E2_31[31*i] = E2[i]

# Find relation between P31, E2, E2(31tau), and f2!
# Note: P31 = 2 + ... and E2 = 1 - 24q + ...; (E2 + 31 E2_31)/16 = 2 + ...
# Wait: P31 - (E2 + 31 E2_31)/16 is a MODULAR form of weight 2 for Gamma_0(31)!
# Let's check (P31 - (E2 + 31 E2_31)/16) / f2!
P_diff = [Pc[i] - Rational(1, 16) * (E2[i] + 31 * E2_31[i]) for i in range(N - 5)]
# Wait: Pc has shift 0 (length N-2).
s_pd, c_pd = div_laurent(0, P_diff, 0, f2)
print("P31 - (E2 + 31 E2_31)/16 divided by f2: shift =", s_pd, "first 6:", c_pd[:6])

# Express E2 - 6 P31? Wait: E2 - (1/12)*something? No: weight-2 modular form is E2 - 31 E2_31,
# AND P31 - (1/16)*(E2 + 31 E2_31)? Wait: P31 is quasimodular of weight 2 with anomaly 2*1/(4pi i) = 2 * (1/12)?
# Wait: u31 has weight 1, so theta_q(u31)/u31 has weight 2 with same anomaly as (1/12) E2(tau)!
# Wait: f2 = u31^2 has weight 2, so P31 = theta_q(f2)/f2 = 2 theta_q(u31)/u31 has anomaly 2*(1/12) = 1/6 of E2(tau)!
# Therefore: E2(tau) - 6 P31 is MODULAR of weight 2 for Gamma_0(31)! Let's check!
E2_m_6P = [E2[i] - 6 * Pc[i] for i in range(len(Pc))]
s_e2p, c_e2p = div_laurent(0, E2_m_6P, 0, f2)
print("(E2 - 6 P31) / f2: shift =", s_e2p, "first 8:", c_e2p[:8])

x = symbols('x')
H31 = x**6 - 8*x**5 + 6*x**4 + 18*x**3 - 11*x**2 - 14*x - 3
R31 = -2*(x**6 - 9*x**5 + 25*x**4 - 22*x**3 - 9*x**2 + 14*x + 2)/(x - 2)**2

# Express (E2 - 6 P31)/f2 as rational function in Q(x) + Y Q(x) with denominator (x-2)^d!
def find_in_K_rat(s, c, deg_a, deg_b, den_poly_x, M=50):
    # multiply series by den_poly_x(x)
    # Build den_poly_x as Laurent series
    p = sp.Poly(den_poly_x, x)
    d_deg = p.degree()
    d_coeffs = p.all_coeffs()[::-1]  # c_0, c_1, ...
    cur = [Rational(1)] + [Rational(0)]*(M - 1)
    x_list = []
    for k in range(max(deg_a, deg_b, d_deg) + 1):
        x_list.append(cur)
        cur = mul_s(cur, xc[:M], M)
    # Build den series at shift -d_deg
    den_s = [Rational(0)] * M
    for k, ck in enumerate(d_coeffs):
        if ck == 0: continue
        pad = d_deg - k
        for i in range(M - pad):
            den_s[pad + i] += Rational(ck) * x_list[k][i]
    # Target = den * series, shift = s - d_deg
    tgt = mul_s(den_s[:M], c[:M], M)
    s_tgt = s - d_deg

    min_s = min(s_tgt, -deg_a, -3 - deg_b)
    cols = []
    for k in range(deg_a + 1):
        pad = -k - min_s
        cols.append([Rational(0)]*pad + x_list[k][:M - pad])
    curY = Yc[:M]
    for k in range(deg_b + 1):
        pad = (-3 - k) - min_s
        cols.append([Rational(0)]*pad + curY[:M - pad])
        curY = mul_s(curY, xc[:M], M)
    rhs = [Rational(0)]*(s_tgt - min_s) + tgt[:M - (s_tgt - min_s)]
    ncols = len(cols)
    A = Matrix([[cols[j][i] for j in range(ncols)] for i in range(ncols)])
    b = Matrix([rhs[i] for i in range(ncols)])
    sol = A.LUsolve(b)
    ok = all(sum(sol[j] * cols[j][i] for j in range(ncols)) == rhs[i] for i in range(M - 5))
    a_p = sum(sol[k] * x**k for k in range(deg_a + 1))
    b_p = sum(sol[deg_a + 1 + k] * x**k for k in range(deg_b + 1))
    return ok, cancel(a_p / den_poly_x), cancel(b_p / den_poly_x)

ok_e2, a_e2, b_e2 = find_in_K_rat(s_e2p, c_e2p, 3, 1, x - 2, 50)
print("(E2 - 6 P31)/f2 with denom (x-2): ok =", ok_e2)
print("  a(x) =", factor(a_e2))
print("  b(x) =", factor(b_e2))

# Also find E6 / f2^3!
f2_sq = mul_s(f2, f2, N)
f2_cu = mul_s(f2_sq, f2, N)
s_e6, c_e6 = div_laurent(0, E6, 0, f2_cu)
ok_e6, a_e6, b_e6 = find_in_K_rat(s_e6, c_e6, 9, 6, (x - 2)**3, 60)
print("E6 / f2^3 with denom (x-2)^3: ok =", ok_e6)
print("  a6 =", factor(a_e6))
print("  b6 =", factor(b_e6))

# Compute Wronskian of E2 in Sym^2 over K31<delta>!
Hp31 = diff(H31, x)
def k_add(u, v): return (cancel(u[0] + v[0]), cancel(u[1] + v[1]))
def k_sub(u, v): return (cancel(u[0] - v[0]), cancel(u[1] - v[1]))
def k_mul(u, v): return (cancel(u[0]*v[0] + H31*u[1]*v[1]), cancel(u[0]*v[1] + u[1]*v[0]))
def k_inv(u):
    n = cancel(u[0]**2 - H31*u[1]**2)
    return (cancel(u[0]/n), cancel(-u[1]/n))
def k_div(u, v): return k_mul(u, k_inv(v))
def k_delta(u):
    a, b = u
    return (cancel(diff(b, x) * H31 + Rational(1, 2) * b * Hp31), cancel(diff(a, x)))
def sym2_delta(v, R_k):
    res = [(Rational(0), Rational(0)) for _ in range(3)]
    half_R = (cancel(R_k[0]/2), cancel(R_k[1]/2))
    for m in range(3):
        res[m] = k_add(res[m], k_delta(v[m]))
        if m + 1 <= 2:
            res[m + 1] = k_add(res[m + 1], (cancel((2 - m) * v[m][0]), cancel((2 - m) * v[m][1])))
        if m - 1 >= 0:
            res[m - 1] = k_add(res[m - 1], k_mul(v[m], (cancel(m * half_R[0]), cancel(m * half_R[1]))))
    return res
def det3_k(c0, c1, c2):
    def sub2(a, b, c, d): return k_sub(k_mul(a, d), k_mul(b, c))
    t0 = k_mul(c0[0], sub2(c1[1], c2[1], c1[2], c2[2]))
    t1 = k_mul(c1[0], sub2(c0[1], c2[1], c0[2], c2[2]))
    t2 = k_mul(c2[0], sub2(c0[1], c1[1], c0[2], c1[2]))
    return k_add(k_sub(t0, t1), t2)

v0 = [(a_e2, b_e2), (Rational(12), Rational(0)), (Rational(0), Rational(0))]
R31_k = (R31, Rational(0))
v1 = sym2_delta(v0, R31_k)
v2 = sym2_delta(v1, R31_k)
W_E2_31 = det3_k(v0, v1, v2)
ratio = k_div(W_E2_31, (a_e6, b_e6))
print("X0(31): W_delta(E2) / (E6 / f2^3) =", ratio)
