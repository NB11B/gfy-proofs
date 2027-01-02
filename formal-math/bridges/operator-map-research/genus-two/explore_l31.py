
import sympy as sp
from sympy import Rational, symbols, factor, simplify, Matrix, diff, cancel, expand, denom

N = 100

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

# Level 31: binary quadratic forms of discriminant -31:
# Q1 = a^2 + ab + 8b^2, Q2 = 2a^2 + ab + 4b^2
th1 = theta_bin(1, 1, 8, N)
th2 = theta_bin(2, 1, 4, N)
u31 = [(th1[i] - th2[i]) / 2 for i in range(N)]
print("u31 = (th1 - th2)/2 =", [int(u31[i]) for i in range(1, 16)])

# Basis of S_2(Gamma_0(31)):
f2 = mul_s(u31, u31, N)  # starts at q^2
g = mul_s(th2, u31, N)   # starts at q^1
# Eliminate q^2 from g to get reduced echelon basis f1 = q + 0*q^2 + ...
f1 = [g[i] - g[2] * f2[i] for i in range(N)]
print("f1 =", [int(f1[i]) for i in range(1, 16)])
print("f2 =", [int(f2[i]) for i in range(1, 16)])

# Verify Hecke T2 on span(f1, f2)!
def hecke_Tp(f, p, M):
    res = [Rational(0)] * M
    for n in range(1, M):
        val = f[p*n]
        if n % p == 0: val += p * f[n // p]
        res[n] = val
    return res

M_h = 30
T2_f1 = hecke_Tp(f1, 2, M_h)
T2_f2 = hecke_Tp(f2, 2, M_h)
c11, c12 = T2_f1[1], T2_f1[2]
c21, c22 = T2_f2[1], T2_f2[2]
ok_T2 = all(T2_f1[n] == c11*f1[n] + c12*f2[n] for n in range(1, M_h)) and \
        all(T2_f2[n] == c21*f1[n] + c22*f2[n] for n in range(1, M_h))
print(f"T2 matrix: [[{c11}, {c12}], [{c21}, {c22}]], ok={ok_T2}, charpoly = t^2 - ({c11+c22})t + ({c11*c22-c12*c21})")

# Canonical hyperelliptic coordinate x = f1/f2, Y = theta_q(x)/f2
sx, xc = div_laurent(0, f1, 0, f2)
stx, txc = theta_laurent(sx, xc)
sY, Yc = div_laurent(stx, txc, 0, f2)
print("x shift =", sx, "first 8:", xc[:8])
print("Y shift =", sY, "first 8:", Yc[:8])

# Find H31(x) such that Y^2 = H31(x)
M_p = 45
Y2_c = mul_s(Yc[:M_p], Yc[:M_p], M_p)
x_pows = []
cur = [Rational(1)] + [Rational(0)]*(M_p - 1)
for k in range(7):
    padded = [Rational(0)]*(6-k) + cur[:M_p - (6-k)]
    x_pows.append(padded)
    cur = mul_s(cur, xc[:M_p], M_p)
A = Matrix([[x_pows[k][i] for k in range(7)] for i in range(7)])
b = Matrix([Y2_c[i] for i in range(7)])
h = A.LUsolve(b)
ok_H = all(sum(h[k] * x_pows[k][i] for k in range(7)) == Y2_c[i] for i in range(M_p))
x = symbols('x')
H31 = sum(h[k] * x**k for k in range(7))
print("Y^2 = H31(x) exact match through", M_p, "terms:", ok_H)
print("H31(x) =", H31)
print("factored H31(x) =", factor(H31))
disc31 = sp.discriminant(H31, x)
print("factorint(disc31) =", sp.factorint(abs(int(disc31))))

# Compute R31 = 2 * delta^2(u31) / u31!
stu, tuc = theta_laurent(0, u31)
sdu, duc = div_laurent(stu, tuc, 0, f2)
stdu, tduc = theta_laurent(sdu, duc)
sd2u, d2uc = div_laurent(stdu, tduc, 0, f2)
sR, Rc = div_laurent(sd2u, d2uc, 0, u31)
Rc = [2 * v for v in Rc]
print("R31 = 2 * delta^2(u31)/u31: shift =", sR, "first 8:", Rc[:8])

# Because X0(31) has 2 elliptic points of order 3, R31(x) should be a RATIONAL function of x
# with poles at the elliptic points (maybe a quadratic or linear denominator in x)!
# Let's solve P(x) - Q(x)*R31 = 0 in Laurent series!
def find_rat_in_x(s_r, c_r, deg_num, deg_den, M=50):
    # sum_{i=0}^{deg_num} p_i x^i - sum_{j=0}^{deg_den} q_j x^j R = 0
    # shifts: x^i has shift -i; x^j R has shift s_r - j
    min_s = min(-deg_num, s_r - deg_den)
    cols = []
    cur = [Rational(1)] + [Rational(0)]*(M - 1)
    x_list = []
    for k in range(max(deg_num, deg_den) + 1):
        x_list.append(cur)
        cur = mul_s(cur, xc[:M], M)
    for i in range(deg_num + 1):
        pad = -i - min_s
        cols.append([Rational(0)]*pad + x_list[i][:M - pad])
    for j in range(deg_den + 1):
        xjR = mul_s(x_list[j][:M], c_r[:M], M)
        pad = (s_r - j) - min_s
        cols.append([Rational(0)]*pad + [-v for v in xjR[:M - pad]])
    ncols = len(cols)
    Mat = Matrix([[cols[col][row] for col in range(ncols)] for row in range(ncols + 10)])
    ns = Mat.nullspace()
    if not ns:
        return None
    v = ns[0]
    P = sum(v[i] * x**i for i in range(deg_num + 1))
    Q = sum(v[deg_num + 1 + j] * x**j for j in range(deg_den + 1))
    # Verify on all M terms
    ok = all(sum(v[col] * cols[col][row] for col in range(ncols)) == 0 for row in range(M))
    return ok, cancel(P / Q)

for dd in range(0, 5):
    res = find_rat_in_x(sR, Rc, dd + 4, dd, 55)
    if res is not None and res[0]:
        print(f"R31(x) rational function (deg_den={dd}): ok={res[0]}")
        print("  R31(x) =", factor(res[1]))
        break
