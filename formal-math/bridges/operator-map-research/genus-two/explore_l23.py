
import sympy as sp
from sympy import Rational, Poly, symbols, factor, simplify, Matrix, diff, together, cancel, gcd

N = 100

def eta_prod(N):
    e1 = [0] * N
    k = 0
    while True:
        g1 = k * (3*k - 1) // 2
        g2 = k * (3*k + 1) // 2
        sgn = 1 if k % 2 == 0 else -1
        if g1 >= N and g2 >= N: break
        if g1 < N: e1[g1] += sgn
        if k > 0 and g2 < N: e1[g2] += sgn
        k += 1
    e23 = [0] * N
    for i in range(N):
        if 23 * i < N: e23[23 * i] = e1[i]
    res = [0] * N
    for i in range(N):
        if e1[i] == 0: continue
        for j in range(N - 1 - i):
            if e23[j] != 0: res[i + j + 1] += e1[i] * e23[j]
    return [Rational(v) for v in res]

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
    # strip leading zeros
    ia = next(i for i, v in enumerate(a) if v != 0)
    ib = next(i for i, v in enumerate(b) if v != 0)
    M = min(len(a) - ia, len(b) - ib)
    return (sa + ia) - (sb + ib), mul_s(a[ia:ia+M], inv_s(b[ib:ib+M], M), M)

def theta_laurent(s, c):
    return s, [(s + i) * v for i, v in enumerate(c)]

def add_laurent(s1, c1, s2, c2):
    s = min(s1, s2)
    M = min(s1 + len(c1), s2 + len(c2)) - s
    res = [Rational(0)] * M
    for i in range(M):
        idx1 = s + i - s1
        idx2 = s + i - s2
        if 0 <= idx1 < len(c1): res[i] += c1[idx1]
        if 0 <= idx2 < len(c2): res[i] += c2[idx2]
    return s, res

u = eta_prod(N)  # shift 0, starts at q^1
th2 = theta_bin(2, 1, 3, N)
f2 = mul_s(u, u, N)  # starts at q^2
g = mul_s(th2, u, N)
f1 = [g[i] + f2[i] for i in range(N)]

sx, xc = div_laurent(0, f1, 0, f2)
stx, txc = theta_laurent(sx, xc)
sY, Yc = div_laurent(stx, txc, 0, f2)

# delta(u) = theta_q(u) / f2
stu, tuc = theta_laurent(0, u)
sdu, duc = div_laurent(stu, tuc, 0, f2)
# delta^2(u) = theta_q(delta(u)) / f2
stdu, tduc = theta_laurent(sdu, duc)
sd2u, d2uc = div_laurent(stdu, tduc, 0, f2)
# R23 = 2 * delta^2(u) / u
sR, Rc = div_laurent(sd2u, d2uc, 0, u)
Rc = [2 * v for v in Rc]
print("R23 = 2 * delta^2(u) / u: shift =", sR, "first 10 coeffs =", Rc[:10])

# Express R23 as a polynomial in x! Since shift is -4, try deg 4 polynomial in x
M_p = 50
x_pows = []
cur = [Rational(1)] + [Rational(0)]*(M_p - 1)
for k in range(5):
    padded = [Rational(0)]*(4-k) + cur[:M_p - (4-k)]
    x_pows.append(padded)
    cur = mul_s(cur, xc[:M_p], M_p)

A = Matrix([[x_pows[k][i] for k in range(5)] for i in range(5)])
b = Matrix([Rc[i] for i in range(5)])
r_sol = A.LUsolve(b)
ok_R = all(sum(r_sol[k] * x_pows[k][i] for k in range(5)) == Rc[i] for i in range(M_p))
x = symbols('x')
R23_poly = sum(r_sol[k] * x**k for k in range(5))
print("R23(x) polynomial match through", M_p, "terms:", ok_R)
print("R23(x) =", R23_poly)
print("factored R23(x) =", factor(R23_poly))

# Check P23 = theta_q(f2)/f2 = 2 * theta_q(u)/u
# Wait: delta(f2) = theta_q(f2)/f2 = P23? No, theta_q(f2)/f2 = 2 * delta(u)/u * f2?
# Wait: P23 := theta_q(f2)/f2 has weight 2 (quasimodular). Let's check theta_q(P23) - (1/2) P23^2 - R23 * f2^2 == 0!
stf2, tf2c = theta_laurent(0, f2)
sP, Pc = div_laurent(stf2, tf2c, 0, f2)
print("P23 = theta_q(f2)/f2: shift =", sP, "first 10 coeffs =", Pc[:10])
stP, tPc = theta_laurent(sP, Pc)
# (1/2) P^2
P2_c = [Rational(1, 2) * v for v in mul_s(Pc[:M_p], Pc[:M_p], M_p)]
# R23 * f2^2: f2^2 has shift 4, R23 has shift -4 -> product has shift 0!
f2_strip = f2[2:]
f2_sq = mul_s(f2_strip[:M_p], f2_strip[:M_p], M_p)
Rf2sq = mul_s(Rc[:M_p], f2_sq[:M_p], M_p)
# Check tPc[i] == P2_c[i] + Rf2sq[i]
ok_Ric = all(tPc[i] == P2_c[i] + Rf2sq[i] for i in range(M_p))
print("Riccati identity theta_q(P23) = (1/2) P23^2 + R23(x) f2^2 match through", M_p, "terms:", ok_Ric)

# Now let's check E_2(tau), E_4(tau), E_6(tau) in terms of f2, P23, x, Y!
def sigma_k(n, k):
    s = 0
    for d in range(1, n + 1):
        if n % d == 0: s += d**k
    return s

E2 = [Rational(1)] + [Rational(-24 * sigma_k(n, 1)) for n in range(1, N)]
E4 = [Rational(1)] + [Rational(240 * sigma_k(n, 3)) for n in range(1, N)]
E6 = [Rational(1)] + [Rational(-504 * sigma_k(n, 5)) for n in range(1, N)]

# E2 - 23*E2(23tau) is a modular form of weight 2 for Gamma_0(23)!
# Wait: (E2(tau) - 23 E2(23tau)) / (-22) = 1 + (12/11) q + ...
# And E2_mod = E2(tau) - 23 E2(23tau) has weight 2, so E2_mod / f2 is in K = Q(x)[Y]/(Y^2 - H(x))!
E2_23 = [Rational(0)] * N
for i in range(N):
    if 23*i < N: E2_23[23*i] = E2[i]
E2_diff = [E2[i] - 23*E2_23[i] for i in range(N)] # = -22 - 24 q - 72 q^2 ...

# Express a Laurent series (shift s, coeffs c) in K = Q(x)[Y]/(Y^2 - H(x)) with poles only at x=infty (i.e. in Q[x] + Y Q[x])
def find_in_K_poly(s, c, deg_a=6, deg_b=6, M=40):
    # Basis: 1, x, ..., x^deg_a, Y, Yx, ..., Y x^deg_b
    # Shifts: x^k has shift -k; Y x^k has shift -3 - k
    min_s = min(s, -deg_a, -3 - deg_b)
    cols = []
    names = []
    cur = [Rational(1)] + [Rational(0)]*(M - 1)
    for k in range(deg_a + 1):
        pad = -k - min_s
        cols.append([Rational(0)]*pad + cur[:M - pad])
        names.append(f"x^{k}")
        cur = mul_s(cur, xc[:M], M)
    curY = Yc[:M]
    for k in range(deg_b + 1):
        pad = (-3 - k) - min_s
        cols.append([Rational(0)]*pad + curY[:M - pad])
        names.append(f"Y*x^{k}")
        curY = mul_s(curY, xc[:M], M)
    rhs = [Rational(0)]*(s - min_s) + c[:M - (s - min_s)]
    ncols = len(cols)
    # Solve over first ncols+5 rows
    A = Matrix([[cols[j][i] for j in range(ncols)] for i in range(ncols + 5)])
    b = Matrix([rhs[i] for i in range(ncols + 5)])
    # Use rref or LUsolve on square part
    sol = A[:ncols, :].LUsolve(b[:ncols, :])
    ok = all(sum(sol[j] * cols[j][i] for j in range(ncols)) == rhs[i] for i in range(M))
    Y_sym = symbols('Y')
    a_poly = sum(sol[k] * x**k for k in range(deg_a + 1))
    b_poly = sum(sol[deg_a + 1 + k] * x**k for k in range(deg_b + 1))
    return ok, a_poly, b_poly

# Check E2_diff / f2 (shift -2 -> deg_a=2, deg_b=-1? No, E2_diff is -22 + ... so shift is -2, Wait: at cusp 0, E2_diff(0) != 0, so it has pole of order 2 at BOTH cusps, wait: Y has pole of order 3 at both cusps!)
# Let's check E2_diff / f2 with deg_a=3, deg_b=0
s_e2d, c_e2d = div_laurent(0, E2_diff, 0, f2)
ok, a_p, b_p = find_in_K_poly(s_e2d, c_e2d, 3, 1, 45)
print("E2_diff / f2 in Q[x] + Y Q[x]: ok =", ok, "a(x) =", a_p, "b(x) =", b_p)

# Also check (P23 - E2) / f2! Wait: P23 = 2 + ... and E2 = 1 - 24q - ...
# Both P23 and E2 are quasimodular of weight 2, so for some constant c, P23 - c*E2 is MODULAR of weight 2!
# Wait: P23 = 2 * theta_q(u)/u = 2 * (1/24)(E2(tau) + 23 E2(23tau))! Let's check!
P23_from_E2 = [Rational(1, 12) * (E2[i] + 23 * E2_23[i]) for i in range(N)]
print("Check P23 == (E2(tau) + 23 E2(23tau))/12:", all(Pc[i] == P23_from_E2[i] for i in range(60)))

# Now check E4 / f2^2 and E6 / f2^3!
f2_sq_0 = mul_s(f2, f2, N)
f2_cu_0 = mul_s(f2_sq_0, f2, N)
s_e4, c_e4 = div_laurent(0, E4, 0, f2_sq_0)
ok4, a4, b4 = find_in_K_poly(s_e4, c_e4, 6, 3, 50)
print("E4 / f2^2: ok =", ok4)
print("  a4(x) =", a4)
print("  b4(x) =", b4)

s_e6, c_e6 = div_laurent(0, E6, 0, f2_cu_0)
ok6, a6, b6 = find_in_K_poly(s_e6, c_e6, 9, 6, 55)
print("E6 / f2^3: ok =", ok6)
print("  a6(x) =", a6)
print("  b6(x) =", b6)
