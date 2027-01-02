
import sympy as sp
from fractions import Fraction

# Compute exact q-series for X0(11) up to 16 terms
N = 25
def mul_s(a, b, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        if a[i] == 0: continue
        for j in range(n - i):
            if b[j] != 0: res[i + j] += a[i] * b[j]
    return res
def inv_s(a, n=N):
    res = [Fraction(0)] * n
    inv0 = Fraction(1) / a[0]
    res[0] = inv0
    for i in range(1, n):
        s = sum(a[j] * res[i - j] for j in range(1, i + 1) if a[j] != 0 and res[i - j] != 0)
        res[i] = -s * inv0
    return res
def eta_prod(mult, exp, n=N):
    res = [Fraction(0)] * n; res[0] = Fraction(1)
    for m in range(1, n // mult + 1):
        step = mult * m
        for _ in range(exp):
            for i in range(n - 1, step - 1, -1): res[i] -= res[i - step]
    return res
def sigma1(n): return sum(d for d in range(1, n + 1) if n % d == 0)

f11 = [Fraction(0)] + mul_s(eta_prod(1, 2, N), eta_prod(11, 2, N), N)[:N-1]
E2 = [Fraction(1)] + [Fraction(-24 * sigma1(n)) for n in range(1, N)]
E2_11 = [Fraction(0)] * N
for i in range(N):
    if 11 * i < N: E2_11[11 * i] = E2[i]
P11 = [(E2[i] + 11 * E2_11[i]) / 12 for i in range(N)]
E2_L11 = [(11 * E2_11[i] - E2[i]) / 10 for i in range(N)]

M = 25
z = [Fraction(0)] + [f11[i] / i for i in range(1, M)]
w = [Fraction(0)] * M
for _ in range(M):
    w2 = mul_s(w, w, M); w3 = mul_s(w2, w, M)
    nw = [Fraction(0)] * M; nw[3] = Fraction(1)
    for i in range(M):
        nw[i] += -(w[i-2] if i>=2 else 0) + w2[i] - 10*(w2[i-1] if i>=1 else 0) - 20*w3[i]
    w = nw
w_red = w[3:] + [Fraction(0)]*3
inv_w_red = inv_s(w_red, M)
num_om = [Fraction(m - 2) * inv_w_red[m] for m in range(M - 3)]
den_om = [-2 * inv_w_red[m] + (Fraction(1) if m == 3 else 0) for m in range(M - 3)]
om_t = mul_s(num_om, inv_s(den_om, M - 3), M - 3)
L_t = [Fraction(0)] + [om_t[i] / (i + 1) for i in range(M - 3)]
def compose(f, g, m):
    res = [Fraction(0)] * m; gp = [Fraction(0)] * m; gp[0] = Fraction(1)
    for k in range(m):
        if f[k] != 0:
            for i in range(m): res[i] += f[k] * gp[i]
        gp = mul_s(gp, g, m)
    return res
m_inv = 20
t_z = [Fraction(0)] * m_inv; t_z[1] = Fraction(1)
for k in range(2, m_inv): t_z[k] = -compose(L_t[:k+1], t_z[:k+1], k+1)[k]
t_q = compose(t_z, z[:m_inv], m_inv)
u_q = t_q[1:] + [Fraction(0)]
iu = inv_s(u_q, m_inv - 1)
iu2 = mul_s(iu, iu, m_inv - 1)
iu3 = mul_s(iu2, iu, m_inv - 1)
iw = compose(inv_w_red[:m_inv-1], t_q[:m_inv-1], m_inv - 1)
xs = mul_s(iu2, iw, m_inv - 1)  # q^2 x(q)
ys = [-v for v in mul_s(iu3, iw, m_inv - 1)]  # q^3 y(q)

# Check which sheet of R15 at x=8 and x=-2 is the non-cusp (numerator vanishes)!
x, Y = sp.symbols('x Y')
r15_num = -(2*x**6 - x**5 + 185*x**4 + 1140*x**3 + 290*x**2 - 3136*x - 3932) + (x**2 + 2*x + 10)*(x**2 + 44*x + 34)*Y
for xv, yv in [(8, 45), (8, -45), (-2, 5), (-2, -5)]:
    print(f"R15 num at (x={xv}, Y={yv}): {r15_num.subs({x: xv, Y: yv})}")

K = 16
print("f11[1..15]:", [int(f11[i]) for i in range(1, K)])
print("P11[0..15]:", [int(P11[i]) for i in range(K)])
print("5*E2_L11[0..15]:", [int(5*E2_L11[i]) for i in range(K)])
print("xs[0..15]:", [int(xs[i]) for i in range(K)])
print("ys[0..15]:", [int(ys[i]) for i in range(K)])
