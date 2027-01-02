
import sympy as sp
from fractions import Fraction

N = 70

def mul_s(a, b, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        ai = a[i]
        if ai == 0: continue
        for j in range(n - i):
            bj = b[j]
            if bj != 0: res[i + j] += ai * bj
    return res

def inv_s(a, n=N):
    res = [Fraction(0)] * n
    inv0 = Fraction(1) / a[0]
    res[0] = inv0
    for i in range(1, n):
        s = Fraction(0)
        for j in range(1, i + 1):
            if a[j] != 0 and res[i - j] != 0: s += a[j] * res[i - j]
        res[i] = -s * inv0
    return res

def eta_prod(mult, exp, n=N):
    res = [Fraction(0)] * n
    res[0] = Fraction(1)
    for m in range(1, n // mult + 1):
        step = mult * m
        for _ in range(exp):
            for i in range(n - 1, step - 1, -1): res[i] -= res[i - step]
    return res

# f15 = q * prod (1-q^n)(1-q^{3n})(1-q^{5n})(1-q^{15n})
p15 = mul_s(mul_s(eta_prod(1, 1, N), eta_prod(3, 1, N), N), mul_s(eta_prod(5, 1, N), eta_prod(15, 1, N), N), N)
f15 = [Fraction(0)] + p15[:N-1]
print("f15 first 15:", [int(f15[i]) for i in range(15)])

# Curve 15a1: y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6
# a1 = 1, a2 = 1, a3 = 1, a4 = -10, a6 = -10
# Tate coordinates: w = t^3 + a1 t w + a2 t^2 w + a3 w^2 + a4 t w^2 + a6 w^3
M = 60
w = [Fraction(0)] * M
for _ in range(M):
    w2 = mul_s(w, w, M)
    w3 = mul_s(w2, w, M)
    nw = [Fraction(0)] * M
    nw[3] = Fraction(1)
    for i in range(M):
        tw = w[i-1] if i >= 1 else Fraction(0)
        t2w = w[i-2] if i >= 2 else Fraction(0)
        tw2 = w2[i-1] if i >= 1 else Fraction(0)
        nw[i] = nw[i] + tw + t2w + w2[i] - 10*tw2 - 10*w3[i]
    w = nw

w_red = w[3:] + [Fraction(0)]*3
inv_w_red = inv_s(w_red, M)
# x = t^{-2} inv_w_red, y = -t^{-3} inv_w_red
# omega = dx / (2y + x + 1)
# dx/dt = t^{-3} sum (m-2) inv_w_red[m] t^m
# 2y + x + 1 = t^{-3} (-2 inv_w_red[m] + inv_w_red[m-1] + (1 if m==3 else 0))
num_omega = [Fraction(m - 2) * inv_w_red[m] for m in range(M - 3)]
den_omega = [-2 * inv_w_red[m] + (inv_w_red[m-1] if m >= 1 else Fraction(0)) + (Fraction(1) if m == 3 else Fraction(0)) for m in range(M - 3)]
omega_t = mul_s(num_omega, inv_s(den_omega, M - 3), M - 3)
L_t = [Fraction(0)] + [omega_t[i] / (i + 1) for i in range(M - 3)]

def compose(f, g, m):
    res = [Fraction(0)] * m
    gpow = [Fraction(0)] * m
    gpow[0] = Fraction(1)
    for k in range(m):
        if f[k] != 0:
            for i in range(m): res[i] += f[k] * gpow[i]
        gpow = mul_s(gpow, g, m)
    return res

m_inv = 55
z = [Fraction(0)] + [f15[i] / i for i in range(1, m_inv)]
t_z = [Fraction(0)] * m_inv
t_z[1] = Fraction(1)
for k in range(2, m_inv):
    val = compose(L_t[:k+1], t_z[:k+1], k+1)
    t_z[k] = -val[k]

t_q = compose(t_z, z[:m_inv], m_inv)
u_q = t_q[1:] + [Fraction(0)]
inv_u_q = inv_s(u_q, m_inv - 1)
inv_u2_q = mul_s(inv_u_q, inv_u_q, m_inv - 1)
inv_u3_q = mul_s(inv_u2_q, inv_u_q, m_inv - 1)
iw_q = compose(inv_w_red[:m_inv-1], t_q[:m_inv-1], m_inv - 1)

x_s = mul_s(inv_u2_q, iw_q, m_inv - 1)
y_s = [-v for v in mul_s(inv_u3_q, iw_q, m_inv - 1)]
print("q^2 * x15(q) first 12:", [str(x_s[i]) for i in range(12)])
print("q^3 * y15(q) first 12:", [str(y_s[i]) for i in range(12)])

def ltrim(v, c):
    i = 0
    while i < len(c) and c[i] == 0: i += 1
    if i == len(c): return (0, [Fraction(0)])
    return (v + i, c[i:])
def ladd(A, B):
    vA, cA = A; vB, cB = B
    v = min(vA, vB); end = min(vA + len(cA), vB + len(cB))
    res = [Fraction(0)] * (end - v)
    for k in range(v, end):
        if vA <= k < vA + len(cA): res[k - v] += cA[k - vA]
        if vB <= k < vB + len(cB): res[k - v] += cB[k - vB]
    return ltrim(v, res)
def lmul(A, B):
    n = min(len(A[1]), len(B[1]))
    return ltrim(A[0] + B[0], mul_s(A[1][:n], B[1][:n], n))
def linv(A): return (-A[0], inv_s(A[1], len(A[1])))
def lscale(A, s): return (A[0], [s * c for c in A[1]])
def ltheta(A): return ltrim(A[0], [(A[0] + i) * A[1][i] for i in range(len(A[1]))])
def lconst(c): return (0, [Fraction(c)] + [Fraction(0)]*(m_inv - 2))

X = (-2, x_s)
Y = (-3, y_s)
F15 = ltrim(0, f15[:m_inv])
# Check theta_q(X) = (2Y + X + 1) F15
Ybig = ladd(lscale(Y, 2), ladd(X, lconst(1)))
r_th = ladd(ltheta(X), lscale(lmul(Ybig, F15), -1))
print("theta_q(X15) - (2Y+X+1)F15 nonzeros:", sum(1 for c in r_th[1] if c != 0))

# Compute P15 = delta_E(f15) = theta_q(f15)/f15
P15 = lmul(ltheta(F15), linv(F15))
# Compute R15 = (theta_q(P15) - (1/2) P15^2) / F15^2
R15 = lmul(ladd(ltheta(P15), lscale(lmul(P15, P15), Fraction(-1, 2))), linv(lmul(F15, F15)))
print("R15 val:", R15[0], "first 8:", [str(c) for c in R15[1][:8]])

# Find R15 in Q(x, y)!
def find_rat_xy(F, deg_num=4, deg_den=4, name=""):
    Xpows = [lconst(1)]
    for d in range(1, max(deg_num, deg_den) + 1): Xpows.append(lmul(Xpows[-1], X))
    cols = []; labels = []
    for i in range(deg_num + 1): cols.append(Xpows[i]); labels.append(f"x^{i}")
    for i in range(deg_num): cols.append(lmul(Xpows[i], Y)); labels.append(f"x^{i}*y")
    for j in range(deg_den + 1): cols.append(lscale(lmul(F, Xpows[j]), -1)); labels.append(f"-F*x^{j}")
    for j in range(deg_den): cols.append(lscale(lmul(F, lmul(Xpows[j], Y)), -1)); labels.append(f"-F*x^{j}*y")
    vmin = min(c[0] for c in cols); vmax = min(c[0] + len(c[1]) for c in cols)
    rows = min(vmax - vmin, len(cols) + 15)
    M_mat = sp.Matrix(rows, len(cols), lambda r, c: sp.Rational(
        cols[c][1][vmin + r - cols[c][0]] if cols[c][0] <= vmin + r < cols[c][0] + len(cols[c][1]) else 0
    ))
    ns = M_mat.nullspace()
    print(f"=== {name} (deg {deg_num}/{deg_den}): nullity={len(ns)} ===")
    if ns:
        v = ns[0]
        lcm_d = sp.ilcm(*[sp.fraction(z_)[1] for z_ in v])
        v = [int(z_ * lcm_d) for z_ in v]
        print(" ", [(labels[i], v[i]) for i in range(len(v)) if v[i] != 0])

for d in [(3,2), (4,3), (5,4)]:
    find_rat_xy(R15, d[0], d[1], f"R15")
