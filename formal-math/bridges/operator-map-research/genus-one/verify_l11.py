
import sympy as sp
from fractions import Fraction

# Part 1: High-order exact q-series verification (N = 90)
N = 90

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
    return sum(d**k for d in range(1, n + 1) if n % d == 0)

def scale_q(s, m, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        if i * m < n: res[i * m] = s[i]
    return res

E2 = [Fraction(1)] + [Fraction(-24 * sigma_k(n, 1)) for n in range(1, N)]
E4 = [Fraction(1)] + [Fraction(240 * sigma_k(n, 3)) for n in range(1, N)]
E6 = [Fraction(1)] + [Fraction(-504 * sigma_k(n, 5)) for n in range(1, N)]
E2_11 = scale_q(E2, 11, N)
E4_11 = scale_q(E4, 11, N)
E2_L11 = [(11 * E2_11[i] - E2[i]) / 10 for i in range(N)]
P11 = [(E2[i] + 11 * E2_11[i]) / 12 for i in range(N)]
f11 = [Fraction(0)] + mul_s(eta_prod(1, 2, N), eta_prod(11, 2, N), N)[:N-1]
# u = f11^{1/2} = q^{1/2} * eta(tau) * eta(11tau) / q^{1/2}... wait:
# f11 = q * prod(1-q^n)^2 (1-q^{11n})^2, so u_part = prod(1-q^n)(1-q^{11n}), u = q^{1/2} * u_part
u_part = mul_s(eta_prod(1, 1, N), eta_prod(11, 1, N), N)

# Compute x(q), y(q) up to M = 80
M = 80
z = [Fraction(0)] + [f11[i] / i for i in range(1, M)]
w = [Fraction(0)] * M
for _ in range(M):
    w2 = mul_s(w, w, M)
    w3 = mul_s(w2, w, M)
    nw = [Fraction(0)] * M
    nw[3] = Fraction(1)
    for i in range(M):
        t2w = w[i-2] if i >= 2 else Fraction(0)
        tw2 = w2[i-1] if i >= 1 else Fraction(0)
        nw[i] = nw[i] - t2w + w2[i] - 10*tw2 - 20*w3[i]
    w = nw

w_red = w[3:] + [Fraction(0)]*3
inv_w_red = inv_s(w_red, M)
num_omega = [Fraction(m - 2) * inv_w_red[m] for m in range(M - 3)]
den_omega = [-2 * inv_w_red[m] + (Fraction(1) if m == 3 else Fraction(0)) for m in range(M - 3)]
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

m_inv = 75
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
    vA, cA = A; vB, cB = B
    n = min(len(cA), len(cB))
    return ltrim(vA + vB, mul_s(cA[:n], cB[:n], n))

def linv(A):
    return (-A[0], inv_s(A[1], len(A[1])))

def lscale(A, s):
    return (A[0], [s * c for c in A[1]])

def ltheta(A):
    vA, cA = A
    return ltrim(vA, [(vA + i) * cA[i] for i in range(len(cA))])

def lconst(c):
    return (0, [Fraction(c)] + [Fraction(0)]*(m_inv - 2))

X = (-2, mul_s(inv_u2_q, iw_q, m_inv - 1))
Y = (-3, [-v for v in mul_s(inv_u3_q, iw_q, m_inv - 1)])
F11 = ltrim(0, f11[:m_inv])
E2_11_L = (0, E2_L11[:m_inv])
P11_L = (0, P11[:m_inv])
E4_L = (0, E4[:m_inv])
E4_11_L = (0, E4_11[:m_inv])
E6_L = (0, E6[:m_inv])

# Verify 4-equation Ramanujan system up to ~70 terms:
# (1) theta_q(X) = (2Y+1) F11
# (2) theta_q(Y) = (3X^2 - 2X - 10) F11
# (3) theta_q(F11) = F11 * P11
# (4) theta_q(P11) = (1/2) P11^2 + R11(X, Y) F11^2
X2 = lmul(X, X); X3 = lmul(X2, X)
Xm16 = ladd(X, lconst(-16))
Xm16_2 = lmul(Xm16, Xm16)
num_R11 = ladd(
    ladd(ladd(lscale(X3, -1), lscale(X2, 8)), ladd(lscale(X, -334), lconst(132))),
    lmul(ladd(lscale(X, 2), lconst(89)), Y)
)
R11_L = lmul(num_R11, linv(lscale(Xm16_2, 2)))

r1 = ladd(ltheta(X), lscale(lmul(ladd(lscale(Y, 2), lconst(1)), F11), -1))
r2 = ladd(ltheta(Y), lscale(lmul(ladd(ladd(lscale(X2, 3), lscale(X, -2)), lconst(-10)), F11), -1))
r3 = ladd(ltheta(F11), lscale(lmul(F11, P11_L), -1))
r4 = ladd(ltheta(P11_L), lscale(ladd(lscale(lmul(P11_L, P11_L), Fraction(1, 2)), lmul(R11_L, lmul(F11, F11))), -1))
rG = ladd(lmul(lscale(Xm16, 5), E2_11_L), lscale(lmul(ladd(ladd(lscale(X, 17), lconst(28)), lscale(Y, -5)), F11), -1))

print("Ramanujan system residuals (all should be 0):")
for name, r in [("theta(x)", r1), ("theta(y)", r2), ("theta(f11)", r3), ("theta(P11)", r4), ("E2^(11)/f11", rG)]:
    print(f"  {name}: nonzeros={sum(1 for c in r[1] if c != 0)} (checked ~{m_inv-5} terms)")

# Verify 3rd-order ODE for f11 in delta_E:
# delta_E(h) = theta_q(h) / F11
def ldelta(h):
    return lmul(ltheta(h), linv(F11))

d1F = ldelta(F11)
d2F = ldelta(d1F)
d3F = ldelta(d2F)
dR11_L = ldelta(R11_L)
ode_f11 = ladd(d3F, ladd(lscale(lmul(R11_L, d1F), -2), lscale(lmul(dR11_L, F11), -1)))
print("3rd-order ODE for f11 in delta_E nonzeros:", sum(1 for c in ode_f11[1] if c != 0))

# Verify 2nd-order ODE for u = q^{1/2} u_part in delta_E:
# theta_q(q^{1/2} g) = q^{1/2} (theta_q(g) + (1/2) g)
def ltheta_half(A):
    vA, cA = A
    return ltrim(vA, [(vA + i + Fraction(1, 2)) * cA[i] for i in range(len(cA))])
def ldelta_half(A):
    return lmul(ltheta_half(A), linv(F11))

U_part = (0, u_part[:m_inv])
d1U = ldelta_half(U_part)
d2U = ldelta_half(d1U)
ode_u = ladd(d2U, lscale(lmul(R11_L, U_part), Fraction(-1, 2)))
print("2nd-order ODE for u = f11^{1/2} in delta_E nonzeros:", sum(1 for c in ode_u[1] if c != 0))

# Find E4/F11^2 and E4(11tau)/F11^2 in Q(x,y)
def find_rat_xy(F, deg_num=4, deg_den=4, name=""):
    Xpows = [lconst(1)]
    for d in range(1, max(deg_num, deg_den) + 1):
        Xpows.append(lmul(Xpows[-1], X))
    cols = []; labels = []
    for i in range(deg_num + 1): cols.append(Xpows[i]); labels.append(f"x^{i}")
    for i in range(deg_num): cols.append(lmul(Xpows[i], Y)); labels.append(f"x^{i}*y")
    for j in range(deg_den + 1): cols.append(lscale(lmul(F, Xpows[j]), -1)); labels.append(f"-F*x^{j}")
    for j in range(deg_den): cols.append(lscale(lmul(F, lmul(Xpows[j], Y)), -1)); labels.append(f"-F*x^{j}*y")
    vmin = min(c[0] for c in cols)
    vmax = min(c[0] + len(c[1]) for c in cols)
    rows = min(vmax - vmin, len(cols) + 20)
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

F11_2 = lmul(F11, F11)
find_rat_xy(lmul(E4_L, linv(F11_2)), 3, 2, "E4 / f11^2")
find_rat_xy(lmul(E4_11_L, linv(F11_2)), 3, 2, "E4(11tau) / f11^2")

# Also check local exponents of L4 (4th-order ODE for u over Q(x)) at x = -89/2, x = 16, x = inf, and Q(x)=0!
x = sp.Symbol('x')
Q = 4*x**3 - 4*x**2 - 40*x - 79
Qp = sp.diff(Q, x)
r0 = -(2*x**3 - 16*x**2 + 670*x - 175)/(4*(x - 16)**2)
r1 = (2*x + 89)/(4*(x - 16)**2)
c = r1 / 2
a0 = -r0 / 2

def op_apply_D(op):
    m = len(op) - 1
    res = [sp.Integer(0)] * (m + 2)
    for k in range(m + 1):
        res[k] = sp.cancel(res[k] + sp.diff(op[k], x))
        res[k + 1] = sp.cancel(res[k + 1] + op[k])
    return res
def op_mul_fn(f, op): return [sp.cancel(f * ci) for ci in op]
def op_add(op1, op2):
    m = max(len(op1), len(op2))
    return [sp.cancel((op1[k] if k < len(op1) else 0) + (op2[k] if k < len(op2) else 0)) for k in range(m)]
def op_compose_DY(op): return op_add(op_apply_D(op), op_mul_fn(-Qp / (2*Q), op))

L0 = [a0, Qp / 2, Q]
W = op_mul_fn(1 / c, L0)
W1 = op_compose_DY(W)
W2 = op_compose_DY(W1)
L4 = op_add(op_add(op_mul_fn(Q, W2), op_mul_fn(Qp / 2, W1)), op_add(op_mul_fn(a0, W), [-c*Q]))
# Normalize monic: L4_monic[k] = L4[k] / L4[4]
L4m = [sp.cancel(L4[k] / L4[4]) for k in range(5)]

def indicial_at(pt):
    rho = sp.Symbol('rho')
    # For regular singular point x = pt: sum_{k=0}^4 p_k * (rho)_k = 0 where p_k = lim_{x->pt} (x-pt)^{4-k} L4m[k]
    poly = sp.Integer(0)
    for k in range(5):
        pk = sp.limit((x - pt)**(4 - k) * L4m[k], x, pt)
        ff = sp.Integer(1)
        for j in range(k): ff *= (rho - j)
        poly += pk * ff
    return sp.factor(poly), sp.solve(poly, rho)

print("\n=== Indicial polynomials of 4th-order ODE L4(u)=0 over Q(x) ===")
for name, pt in [("x = -89/2 (apparent?)", sp.Rational(-89, 2)), ("x = 16 (cusp 0)", sp.Integer(16))]:
    poly, roots = indicial_at(pt)
    print(f"  {name}: {poly}  -->  roots = {roots}")

# Indicial at x = infinity: substitute x = 1/t, or use lim_{x->inf} x^{4-k} L4m[k] with (-rho)_k
rho = sp.Symbol('rho')
poly_inf = sp.Integer(0)
for k in range(5):
    pk = sp.limit(x**(4 - k) * L4m[k], x, sp.oo)
    ff = sp.Integer(1)
    for j in range(k): ff *= (-rho - j)
    poly_inf += pk * ff
print("  x = infinity (cusp inf):", sp.factor(poly_inf), " --> roots =", sp.solve(poly_inf, rho))

# Also check if x = -89/2 is genuinely apparent (no log solutions):
# At x = -89/2, roots should be distinct non-negative integers like {0, 1, 2, 4} or {0, 1, 3, 4}!
# Let's check for log terms if needed.
