
import sympy as sp
from sympy import Rational, Poly, symbols, factor, simplify, Matrix

N = 120  # q-expansion precision

# 1. Compute eta(q)*eta(q^23) = q * prod_{n>=1} (1-q^n)(1-q^{23n})
def eta_prod(N):
    # prod (1-q^n) using pentagonal numbers
    e1 = [0] * N
    k = 0
    while True:
        g1 = k * (3*k - 1) // 2
        g2 = k * (3*k + 1) // 2
        sgn = 1 if k % 2 == 0 else -1
        if g1 >= N and g2 >= N:
            break
        if g1 < N:
            e1[g1] += sgn
        if k > 0 and g2 < N:
            e1[g2] += sgn
        k += 1
    e23 = [0] * N
    for i in range(N):
        if 23 * i < N:
            e23[23 * i] = e1[i]
    # Multiply and shift by q^1 (since (1+23)/24 = 1)
    res = [0] * N
    for i in range(N):
        if e1[i] == 0:
            continue
        for j in range(N - 1 - i):
            if e23[j] != 0:
                res[i + j + 1] += e1[i] * e23[j]
    return res

# 2. Compute theta series of Q1 = a^2 + ab + 6b^2 and Q2 = 2a^2 + ab + 3b^2
def theta_bin(A, B, C, N):
    # A a^2 + B a b + C b^2 < N
    # Discriminant D = 4AC - B^2 > 0
    # 4A (A a^2 + B a b + C b^2) = (2Aa + Bb)^2 + D b^2 < 4AN
    D = 4*A*C - B*B
    res = [0] * N
    bmax = int((4*A*N / D)**0.5) + 2
    for b in range(-bmax, bmax + 1):
        # (2Aa + Bb)^2 < 4AN - D b^2
        rem = 4*A*N - D*b*b
        if rem < 0:
            continue
        s = int(rem**0.5) + 2
        amin = (-B*b - s) // (2*A) - 1
        amax = (-B*b + s) // (2*A) + 1
        for a in range(amin, amax + 1):
            val = A*a*a + B*a*b + C*b*b
            if 0 <= val < N:
                res[val] += 1
    return res

def mul_series(a, b, N):
    res = [Rational(0)] * N
    for i in range(N):
        if a[i] == 0: continue
        for j in range(N - i):
            if b[j] != 0:
                res[i+j] += a[i] * b[j]
    return res

def inv_series(a, N):
    # a[0] != 0
    inv0 = Rational(1, a[0])
    res = [Rational(0)] * N
    res[0] = inv0
    for n in range(1, N):
        s = Rational(0)
        for k in range(1, n + 1):
            if a[k] != 0 and res[n-k] != 0:
                s += a[k] * res[n-k]
        res[n] = -s * inv0
    return res

def div_series(a, b, N):
    # returns (shift, coeffs) where a/b = q^shift * sum coeffs[i] q^i
    ia = next(i for i, v in enumerate(a) if v != 0)
    ib = next(i for i, v in enumerate(b) if v != 0)
    M = N - max(ia, ib)
    a_s = a[ia:ia+M]
    b_s = b[ib:ib+M]
    return ia - ib, mul_series(a_s, inv_series(b_s, M), M)

def theta_q_laurent(shift, coeffs):
    return shift, [ (shift + i) * c for i, c in enumerate(coeffs) ]

e1_23 = [Rational(v) for v in eta_prod(N)]
th1 = [Rational(v) for v in theta_bin(1, 1, 6, N)]
th2 = [Rational(v) for v in theta_bin(2, 1, 3, N)]

# Verify (th1 - th2)/2 == e1_23
diff_check = all((th1[i] - th2[i]) / 2 == e1_23[i] for i in range(N))
print("Check (theta_Q1 - theta_Q2)/2 == eta(q)*eta(q^23):", diff_check)

# Basis of S_2(Gamma_0(23)):
# f2 = (eta(q)*eta(q^23))^2 = q^2 - 2q^3 - q^4 + 2q^5 + ...
f2 = mul_series(e1_23, e1_23, N)
# g = th2 * e1_23 = q - q^2 - q^3 + ... ; we want f1 = q + 0*q^2 + ...
g = mul_series(th2, e1_23, N)
# f1 = g + f2 (since g = q - q^2 + ... and f2 = q^2 - ...)
f1 = [g[i] + f2[i] for i in range(N)]

print("f1 =", [int(f1[i]) for i in range(1, 16)])
print("f2 =", [int(f2[i]) for i in range(1, 16)])

# Verify Hecke operators T_2, T_3 on span(f1, f2)!
def hecke_Tp(f, p, M):
    # (T_p f)(n) = a(pn) + p * a(n/p)
    res = [Rational(0)] * M
    for n in range(1, M):
        val = f[p*n]
        if n % p == 0:
            val += p * f[n // p]
        res[n] = val
    return res

M_h = 30
T2_f1 = hecke_Tp(f1, 2, M_h)
T2_f2 = hecke_Tp(f2, 2, M_h)
# T2_f1 = c11 f1 + c12 f2 -> c11 = T2_f1[1], c12 = T2_f1[2]
c11, c12 = T2_f1[1], T2_f1[2]
c21, c22 = T2_f2[1], T2_f2[2]
ok_T2_1 = all(T2_f1[n] == c11*f1[n] + c12*f2[n] for n in range(1, M_h))
ok_T2_2 = all(T2_f2[n] == c21*f1[n] + c22*f2[n] for n in range(1, M_h))
print(f"T2 matrix: [[{c11}, {c12}], [{c21}, {c22}]], ok={ok_T2_1 and ok_T2_2}, charpoly = t^2 - ({c11+c22})t + ({c11*c22-c12*c21})")

# Canonical hyperelliptic coordinate: x = f1 / f2 = q^{-1} + ...
sx, xc = div_series(f1, f2, N)
print("x = f1/f2: shift =", sx, "first 10 coeffs =", xc[:10])

# Y = theta_q(x) / f2
# Wait: theta_q(x) has shift sx = -1, f2 has shift 2, so Y has shift -3!
# Let's check: dx = theta_q(x) dq/q, omega_2 = f2 dq/q, so Y = dx / omega_2 = theta_q(x) / f2
stx, txc = theta_q_laurent(sx, xc)
# shift of f2 is 2
f2_shift = 2
f2_c = f2[2:]
M_y = min(len(txc), len(f2_c))
Y_c = mul_series(txc[:M_y], inv_series(f2_c[:M_y], M_y), M_y)
sY = stx - f2_shift  # -3
print("Y = theta_q(x)/f2: shift =", sY, "first 10 coeffs =", Y_c[:10])

# Since x ~ q^{-1} and Y ~ -q^{-3}, Y^2 ~ q^{-6} is a degree 6 polynomial in x!
# Find H(x) = sum_{k=0}^6 h_k x^k such that Y^2 = H(x)
M_p = 40
Y2_c = mul_series(Y_c[:M_p], Y_c[:M_p], M_p)  # shift -6
# Compute powers x^k shifted to -6: x^k has shift -k, so in q^{-6} basis it starts at index 6-k
x_pows = []
cur = [Rational(1)] + [Rational(0)]*(M_p - 1)
for k in range(7):
    # shift cur right by 6-k
    padded = [Rational(0)]*(6-k) + cur[:M_p - (6-k)]
    x_pows.append(padded)
    cur = mul_series(cur, xc[:M_p], M_p)

# Solve linear system for h_0..h_6 using first 7 terms (indices 0..6)
A = Matrix([[x_pows[k][i] for k in range(7)] for i in range(7)])
b = Matrix([Y2_c[i] for i in range(7)])
h = A.LUsolve(b)
h_list = [h[k] for k in range(7)]
# Verify against all M_p terms!
ok_H = all(sum(h_list[k] * x_pows[k][i] for k in range(7)) == Y2_c[i] for i in range(M_p))
x_sym = symbols('x')
H_poly = sum(h_list[k] * x_sym**k for k in range(7))
print("Y^2 = H(x) exact match through", M_p, "terms:", ok_H)
print("H(x) =", H_poly)
print("factored H(x) =", factor(H_poly))
print("discriminant of H(x) =", factor(sp.discriminant(H_poly, x_sym)))

# Wait: also check x_alt = -x or x+1 or 1/x to see if it matches Galbraith's standard model!
# Galbraith's model for X_0(23) is famously y^2 = (x^3 - x + 1)(x^3 - 8x^2 + 3x - 7) or similar, or y^2 + (x^3+x+1)y = ...
# Let's check the discriminant factorization!
disc_val = sp.discriminant(H_poly, x_sym)
print("factorint(disc) =", sp.factorint(abs(int(disc_val))))
