
import sympy as sp
from fractions import Fraction

N = 80

def mul_series(a, b, n=N):
    res = [Fraction(0)] * n
    for i in range(n):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(n - i):
            bj = b[j]
            if bj != 0:
                res[i + j] += ai * bj
    return res

def pow_series(a, k, n=N):
    res = [Fraction(0)] * n
    res[0] = Fraction(1)
    base = a[:n]
    while k > 0:
        if k & 1:
            res = mul_series(res, base, n)
        base = mul_series(base, base, n)
        k >>= 1
    return res

def inv_series(a, n=N):
    assert a[0] != 0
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
    # prod_{m>=1} (1 - q^{mult*m})^exp, ignoring q^{mult*exp/24}
    # Use Euler pentagonal or direct multiplication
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

# f11(q) = q * prod (1-q^n)^2 (1-q^{11n})^2
e1 = eta_prod(1, 2, N)
e11 = eta_prod(11, 2, N)
p = mul_series(e1, e11, N)
f11 = [Fraction(0)] + p[:N-1]
print("f11 first 15:", [int(f11[i]) for i in range(15)])

# Formal logarithm z(q) = int f11(q) dq/q = sum_{n>=1} (f11[n]/n) q^n
z = [Fraction(0)] * N
for i in range(1, N):
    z[i] = f11[i] / i
print("z first 8:", [str(z[i]) for i in range(8)])

# Formal group of E: y^2 + y = x^3 - x^2 - 10x - 20
# Standard Tate coordinates: t = -x/y, w = -1/y, so x = t/w, y = -1/w
# Curve equation: w = t^3 + a1*t*w + a2*t^2*w + a3*w^2 + a4*t*w^2 + a6*w^3
# Here a1=0, a2=-1, a3=1, a4=-10, a6=-20
# w(t) = t^3 - t^2 w + w^2 - 10 t w^2 - 20 w^3
# And invariant differential omega = dx/(2y+1) = dt / (1 + a1*t + a3*w + ... ) wait:
# Actually omega = dt / (1 - a1*t - 2*a2*t^2 ...)? Let's compute dx/(2y+1) directly in terms of t!
# Let's first solve for w(t) as a power series in t up to t^M.
M = 60
w = [Fraction(0)] * M
# Iterate fixed point: w = t^3 - t^2*w + w^2 - 10*t*w^2 - 20*w^3
def shift(s, k, m=M):
    return [Fraction(0)]*k + s[:m-k]

for _ in range(M):
    w2 = mul_series(w, w, M)
    w3 = mul_series(w2, w, M)
    nw = [Fraction(0)] * M
    if M > 3:
        nw[3] = Fraction(1)
    t2w = shift(w, 2, M)
    tw2 = shift(w2, 1, M)
    for i in range(M):
        nw[i] = nw[i] - t2w[i] + w2[i] - 10*tw2[i] - 20*w3[i]
    w = nw

print("w(t) first 12:", [str(w[i]) for i in range(12)])

# x(t) = t / w(t) = t^{-2} * (1 / (w(t)/t^3))
# y(t) = -1 / w(t) = -t^{-3} * (1 / (w(t)/t^3))
w_red = w[3:] + [Fraction(0)]*3  # w(t)/t^3, starts with 1
inv_w_red = inv_series(w_red, M)
# So x(t) = sum_{k>=-2} inv_w_red[k+2] t^k
# y(t) = -sum_{k>=-3} inv_w_red[k+3] t^k

# Check dx/(2y+1) in terms of t:
# dx/dt = sum_{k>=-2} k * inv_w_red[k+2] t^{k-1} = t^{-3} * sum_{m>=0} (m-2) inv_w_red[m] t^m
# 2y+1 = t^{-3} * (-2 * inv_w_red[m] + (1 if m==3 else 0))
num_omega = [Fraction(m - 2) * inv_w_red[m] for m in range(M - 3)]
den_omega = [-2 * inv_w_red[m] + (Fraction(1) if m == 3 else Fraction(0)) for m in range(M - 3)]
omega_t = mul_series(num_omega, inv_series(den_omega, M - 3), M - 3)
print("omega(t)/dt first 12:", [str(omega_t[i]) for i in range(12)])

# Formal log L(t) = int omega(t) dt = t + ...
L_t = [Fraction(0)] * (M - 2)
for i in range(M - 3):
    L_t[i + 1] = omega_t[i] / (i + 1)

# Invert L(t) to get t(z) where z = L(t)
def compose(f, g, m):
    # f(g(u)), g[0] == 0
    res = [Fraction(0)] * m
    gpow = [Fraction(0)] * m
    gpow[0] = Fraction(1)
    for k in range(m):
        if f[k] != 0:
            for i in range(m):
                res[i] += f[k] * gpow[i]
        gpow = mul_series(gpow, g, m)
    return res

# Invert L_t: t(z) such that L_t(t(z)) = z
# Since L_t[1] = 1, solve coeff by coeff
m_inv = 45
t_z = [Fraction(0)] * m_inv
t_z[1] = Fraction(1)
for k in range(2, m_inv):
    # compute L_t(t_z) up to k+1
    val = compose(L_t[:k+1], t_z[:k+1], k+1)
    t_z[k] = -val[k]

# Compose t_z with z(q) to get t(q)!
t_q = compose(t_z, z[:m_inv], m_inv)
print("t(q) first 12:", [str(t_q[i]) for i in range(12)])

# Now compute x(q) and y(q) as Laurent series in q!
# x(q) = t(q)^{-2} * inv_w_red(t(q))
# Let u(q) = t(q)/q = 1 + ...
u_q = t_q[1:] + [Fraction(0)]
inv_u_q = inv_series(u_q, m_inv - 1)
inv_u2_q = mul_series(inv_u_q, inv_u_q, m_inv - 1)
inv_u3_q = mul_series(inv_u2_q, inv_u_q, m_inv - 1)

iw_q = compose(inv_w_red[:m_inv-1], t_q[:m_inv-1], m_inv - 1)
x_shifted = mul_series(inv_u2_q, iw_q, m_inv - 1)  # q^2 * x(q)
y_shifted = [-v for v in mul_series(inv_u3_q, iw_q, m_inv - 1)]  # q^3 * y(q)

print("q^2 * x(q) first 15:", [str(x_shifted[i]) for i in range(15)])
print("q^3 * y(q) first 15:", [str(y_shifted[i]) for i in range(15)])
