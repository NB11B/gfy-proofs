
import sympy as sp
from fractions import Fraction

N = 100

def mul_series(a, b, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        ai = a[i]
        if ai == 0: continue
        for j in range(n - i):
            bj = b[j]
            if bj != 0: res[i + j] += ai * bj
    return res

def inv_series(a, n=N):
    res = [Fraction(0)] * n
    inv0 = Fraction(1) / a[0]
    res[0] = inv0
    for i in range(1, n):
        s = Fraction(0)
        for j in range(1, i + 1):
            if a[j] != 0 and res[i - j] != 0:
                s += a[j] * res[i - j]
        res[i] = -s * inv0
    return res

def eta_prod(mult, exp, n=N):
    res = [Fraction(0)] * n
    res[0] = Fraction(1)
    for m in range(1, n // mult + 1):
        step = mult * m
        if exp > 0:
            for _ in range(exp):
                for i in range(n - 1, step - 1, -1):
                    res[i] -= res[i - step]
        else:
            for _ in range(-exp):
                for i in range(step, n):
                    res[i] += res[i - step]
    return res

def sigma_k(n, k):
    s = 0
    for d in range(1, n + 1):
        if n % d == 0:
            s += d**k
    return s

# Standard Eisenstein series
E2 = [Fraction(1)] + [Fraction(-24 * sigma_k(n, 1)) for n in range(1, N)]
E4 = [Fraction(1)] + [Fraction(240 * sigma_k(n, 3)) for n in range(1, N)]
E6 = [Fraction(1)] + [Fraction(-504 * sigma_k(n, 5)) for n in range(1, N)]

def scale_q(s, m, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        if i * m < n:
            res[i * m] = s[i]
    return res

E2_11 = scale_q(E2, 11, N)
E4_11 = scale_q(E4, 11, N)
E6_11 = scale_q(E6, 11, N)

# Level 11 weight-2 Eisenstein series: E2^{(11)} = (11 E2(11tau) - E2(tau))/10
E2_L11 = [(11 * E2_11[i] - E2[i]) / 10 for i in range(N)]
# Quasimodular P11 = (E2(tau) + 11 E2(11tau))/12
P11 = [(E2[i] + 11 * E2_11[i]) / 12 for i in range(N)]

# f11
f11 = [Fraction(0)] + mul_series(eta_prod(1, 2, N), eta_prod(11, 2, N), N)[:N-1]

# Compute x(q) and y(q) from formal group to order M = 70
M = 70
z = [Fraction(0)] + [f11[i] / i for i in range(1, M)]

def shift(s, k, m=M):
    return [Fraction(0)]*k + s[:m-k]

w = [Fraction(0)] * M
for _ in range(M):
    w2 = mul_series(w, w, M)
    w3 = mul_series(w2, w, M)
    nw = [Fraction(0)] * M
    if M > 3: nw[3] = Fraction(1)
    t2w = shift(w, 2, M)
    tw2 = shift(w2, 1, M)
    for i in range(M):
        nw[i] = nw[i] - t2w[i] + w2[i] - 10*tw2[i] - 20*w3[i]
    w = nw

w_red = w[3:] + [Fraction(0)]*3
inv_w_red = inv_series(w_red, M)
num_omega = [Fraction(m - 2) * inv_w_red[m] for m in range(M - 3)]
den_omega = [-2 * inv_w_red[m] + (Fraction(1) if m == 3 else Fraction(0)) for m in range(M - 3)]
omega_t = mul_series(num_omega, inv_series(den_omega, M - 3), M - 3)
L_t = [Fraction(0)] + [omega_t[i] / (i + 1) for i in range(M - 3)]

def compose(f, g, m):
    res = [Fraction(0)] * m
    gpow = [Fraction(0)] * m
    gpow[0] = Fraction(1)
    for k in range(m):
        if f[k] != 0:
            for i in range(m):
                res[i] += f[k] * gpow[i]
        gpow = mul_series(gpow, g, m)
    return res

m_inv = 65
t_z = [Fraction(0)] * m_inv
t_z[1] = Fraction(1)
for k in range(2, m_inv):
    val = compose(L_t[:k+1], t_z[:k+1], k+1)
    t_z[k] = -val[k]

t_q = compose(t_z, z[:m_inv], m_inv)
u_q = t_q[1:] + [Fraction(0)]
inv_u_q = inv_series(u_q, m_inv - 1)
inv_u2_q = mul_series(inv_u_q, inv_u_q, m_inv - 1)
inv_u3_q = mul_series(inv_u2_q, inv_u_q, m_inv - 1)
iw_q = compose(inv_w_red[:m_inv-1], t_q[:m_inv-1], m_inv - 1)

# Laurent series representation: (val, coeffs) meaning q^val * sum coeffs[i] q^i
def laurent_trim(val, c):
    i = 0
    while i < len(c) and c[i] == 0:
        i += 1
    if i == len(c):
        return (0, [Fraction(0)])
    return (val + i, c[i:])

def laurent_add(A, B):
    vA, cA = A; vB, cB = B
    v = min(vA, vB)
    end = min(vA + len(cA), vB + len(cB))
    res = [Fraction(0)] * (end - v)
    for k in range(v, end):
        if vA <= k < vA + len(cA): res[k - v] += cA[k - vA]
        if vB <= k < vB + len(cB): res[k - v] += cB[k - vB]
    return laurent_trim(v, res)

def laurent_mul(A, B):
    vA, cA = A; vB, cB = B
    n = min(len(cA), len(cB))
    return laurent_trim(vA + vB, mul_series(cA[:n], cB[:n], n))

def laurent_inv(A):
    vA, cA = A
    return (-vA, inv_series(cA, len(cA)))

def laurent_scale(A, s):
    return (A[0], [s * c for c in A[1]])

def laurent_theta(A):
    vA, cA = A
    return laurent_trim(vA, [(vA + i) * cA[i] for i in range(len(cA))])

X = (-2, mul_series(inv_u2_q, iw_q, m_inv - 1))
Y = (-3, [-v for v in mul_series(inv_u3_q, iw_q, m_inv - 1)])
F11 = laurent_trim(0, f11[:m_inv])
E2_11_L = (0, E2_L11[:m_inv])
P11_L = (0, P11[:m_inv])
E4_L = (0, E4[:m_inv])
E4_11_L = (0, E4_11[:m_inv])

# Verify curve: Y^2 + Y - (X^3 - X^2 - 10X - 20) == 0
X2 = laurent_mul(X, X)
X3 = laurent_mul(X2, X)
Y2 = laurent_mul(Y, Y)
curve_res = laurent_add(laurent_add(Y2, Y), laurent_scale(
    laurent_add(laurent_add(X3, laurent_scale(X2, -1)), laurent_add(laurent_scale(X, -10), (0, [Fraction(-20)] + [Fraction(0)]*(m_inv-1)))), -1))
print("Curve residual nonzeros:", sum(1 for c in curve_res[1] if c != 0), "length:", len(curve_res[1]))

# Verify theta_q(X) == (2Y + 1) * F11
twoY1 = laurent_add(laurent_scale(Y, 2), (0, [Fraction(1)] + [Fraction(0)]*(m_inv-1)))
thX = laurent_theta(X)
rhs_thX = laurent_mul(twoY1, F11)
diff_thX = laurent_add(thX, laurent_scale(rhs_thX, -1))
print("theta_q(X) - (2Y+1)F11 nonzeros:", sum(1 for c in diff_thX[1] if c != 0), "len:", len(diff_thX[1]))

# Verify theta_q(F11)/F11 == P11
thF = laurent_theta(F11)
diff_P = laurent_add(laurent_mul(thF, laurent_inv(F11)), laurent_scale(P11_L, -1))
print("theta_q(F11)/F11 - P11 nonzeros:", sum(1 for c in diff_P[1] if c != 0), "len:", len(diff_P[1]))

# Now find rational function expressions in Q(x,y) for:
# 1) G = E2^{(11)} / F11
# 2) R11 = (50*(E2^{(11)})^2 - E4 - 121*E4_11) / (144 * F11^2)
# Helper: search for A(x) + B(x)*y - F*(C(x) + D(x)*y) = 0 with small degrees
def find_rat_xy(F, deg_num=4, deg_den=4, name=""):
    # basis: x^i (0..deg_num), x^i * y (0..deg_num-1), -F*x^j (0..deg_den), -F*x^j*y (0..deg_den-1)
    # Build powers of X
    Xpows = [(0, [Fraction(1)] + [Fraction(0)]*(m_inv-1))]
    for d in range(1, max(deg_num, deg_den) + 1):
        Xpows.append(laurent_mul(Xpows[-1], X))
    cols = []
    labels = []
    for i in range(deg_num + 1):
        cols.append(Xpows[i]); labels.append(f"x^{i}")
    for i in range(deg_num):
        cols.append(laurent_mul(Xpows[i], Y)); labels.append(f"x^{i}*y")
    for j in range(deg_den + 1):
        cols.append(laurent_scale(laurent_mul(F, Xpows[j]), -1)); labels.append(f"-F*x^{j}")
    for j in range(deg_den):
        cols.append(laurent_scale(laurent_mul(F, laurent_mul(Xpows[j], Y)), -1)); labels.append(f"-F*x^{j}*y")
    vmin = min(c[0] for c in cols)
    vmax = min(c[0] + len(c[1]) for c in cols)
    rows = min(vmax - vmin, len(cols) + 15)
    M_mat = sp.Matrix(rows, len(cols), lambda r, c: sp.Rational(
        cols[c][1][vmin + r - cols[c][0]] if cols[c][0] <= vmin + r < cols[c][0] + len(cols[c][1]) else 0
    ))
    ns = M_mat.nullspace()
    print(f"=== {name} (deg_num={deg_num}, deg_den={deg_den}): nullity={len(ns)}, rows={rows}, cols={len(cols)} ===")
    if ns:
        v = ns[0]
        # clear denominators
        lcm_d = sp.ilcm(*[sp.fraction(x)[1] for x in v])
        v = [int(x * lcm_d) for x in v]
        # print nonzero
        terms = [(labels[i], v[i]) for i in range(len(v)) if v[i] != 0]
        print("  relation:", terms)
        return terms
    return None

G = laurent_mul(E2_11_L, laurent_inv(F11))
find_rat_xy(G, deg_num=2, deg_den=2, name="E2^{(11)}/F11")

# Compute R11 = (50*(E2^{(11)})^2 - E4 - 121*E4_11) / (144 * F11^2)
num_R11 = laurent_add(
    laurent_scale(laurent_mul(E2_11_L, E2_11_L), 50),
    laurent_add(laurent_scale(E4_L, -1), laurent_scale(E4_11_L, -121))
)
R11 = laurent_scale(laurent_mul(num_R11, laurent_inv(laurent_mul(F11, F11))), Fraction(1, 144))
print("R11 val:", R11[0], "first 8:", [str(c) for c in R11[1][:8]])
find_rat_xy(R11, deg_num=3, deg_den=3, name="R11")
find_rat_xy(R11, deg_num=2, deg_den=2, name="R11 (deg 2)")
find_rat_xy(R11, deg_num=1, deg_den=1, name="R11 (deg 1)")
