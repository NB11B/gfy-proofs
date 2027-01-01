#!/usr/bin/env python3
"""Verify exact algebraic reductions for Target 4:
  4A: Level-1 (E4, E6, Delta, E2) from Ramanujan system -> hypergeometric ODE for y(t) = E4^{1/4}
  4B: Level-4 (theta3^2, eta^2) from Jacobi-Halphen system -> hypergeometric ODE for y_lam(lam) = theta3^2
"""
import sympy as sp

A, B, C = sp.symbols('A B C')
# Ramanujan derivation theta = q d/dq
def theta_ram(expr):
    return sp.diff(expr, A) * (A**2 - B) / 12 + sp.diff(expr, B) * (A*B - C) / 3 + sp.diff(expr, C) * (A*C - B**2) / 2

t = (B**3 - C**2) / B**3
dt = sp.cancel(theta_ram(t))
print("4A: theta(t) - (C/B)*t =", sp.cancel(dt - (C/B)*t))

# y = B^{1/4} => theta(y)/y = theta(B)/(4*B)
# y'/y = (theta(y)/y) / theta(t)
yp_over_y = sp.cancel((theta_ram(B) / (4*B)) / dt)
print("4A: y'/y =", sp.factor(yp_over_y))
print("4A: E2 check: (C/B)*(1 + 12*t*y'/y) - A =", sp.cancel((C/B)*(1 + 12*t*yp_over_y) - A))

# y''/y = (1/dt)*theta(y'/y) + (y'/y)^2
ypp_over_y = sp.cancel(theta_ram(yp_over_y) / dt + yp_over_y**2)
pf_ode = sp.cancel(t * (1 - t) * ypp_over_y + (1 - sp.Rational(3, 2)*t) * yp_over_y - sp.Rational(5, 144))
print("4A: Picard-Fuchs hypergeometric ODE residual =", pf_ode)

# Now 4B: check Jacobi-Halphen system in q-series first!
# q-series with h = q^{1/2}:
# theta3(q) = 1 + 2*sum_{n>=1} q^{n^2} = 1 + 2*h^2 + 2*h^8 + ...
# theta2(q) = 2*q^{1/4}*sum_{n>=0} q^{n(n+1)} -> theta2^4 = 16*q*(sum q^{n(n+1)})^4
# Wait: in terms of Q = q^{1/2} (so q = Q^2, theta_q = q d/dq = (1/2) Q d/dQ):
# Let's use q directly with theta_3^4, theta_2^4, theta_4^4 in Q = q^{1/2} (wait: theta_2^4 has integer powers of q! No, theta_2 = 2*q^{1/8}*... wait: in nome q = e^{pi i tau} vs q = e^{2 pi i tau}!)
# In BRIDGE.md: lambda = 16*q^{1/2} - 128*q + ... so q = e^{2 pi i tau}, nome is h = q^{1/2} = e^{pi i tau}!
h = sp.Symbol('h') # h = q^{1/2}, so q d/dq = (1/2) h d/dh
N = 20
th3 = 1 + 2 * sum(h**(n*n) for n in range(1, 6))
th4 = 1 + 2 * sum((-1)**n * h**(n*n) for n in range(1, 6))
th2_4 = sp.expand((th3**4 - th4**4)).as_poly(h).trunc(10**30)
# Truncate series in h up to h^N
def trunc(expr, N=20):
    p = sp.Poly(sp.expand(expr), h)
    return sum(p.nth(k) * h**k for k in range(N+1))

th3_4 = trunc(th3**4, N)
th4_4 = trunc(th4**4, N)
th2_4 = trunc(th3_4 - th4_4, N)
# Let's compute E2(h^2) = 1 - 24*sum sigma_1(n) h^{2n} and E2(h) = 1 - 24*sum sigma_1(n) h^n
def sigma1(n):
    return sum(d for d in range(1, n+1) if n % d == 0)
E2_q = 1 - 24 * sum(sigma1(n) * h**(2*n) for n in range(1, N//2 + 1))
E2_h = 1 - 24 * sum(sigma1(n) * h**n for n in range(1, N + 1))

# Check theta_h = h d/dh (= 2 q d/dq) on a = th2^4, b = th3^4, c = th4^4
# Classical Glaisher/Ramanujan/Halphen identities for x = th3^4, y = th4^4, z = th2^4 (x = y + z):
# Let's find u = (2*theta_h(th3^2)/th3^2) or check theta_h(lam)
# Note lam = th2_4 / th3_4
lam = sp.series(th2_4 / th3_4, h, 0, 12).removeO()
dlam = h * sp.diff(lam, h)
ratio_dlam = sp.series(dlam / (lam * th4_4), h, 0, 10).removeO()
print("4B: (h d/dh lam) / (lam * th4^4) =", ratio_dlam)

# Also check what L = (h d/dh th3^2) / th3^2 is!
th3_2 = trunc(th3**2, N)
dth3_2 = h * sp.diff(th3_2, h)
# Let's express L in terms of E2(q), th3^4, th4^4!
# Recall: (h d/dh)(th3^4) = (1/3)*th3^4*(E2(q) + ...) or (1/6)*...
# Let's solve linearly for alpha, beta, gamma in:
# h d/dh (th3^4) = alpha * E2_q * th3^4 + beta * th3^8 + gamma * th3^4 * th4^4
dth3_4 = h * sp.diff(th3_4, h)
a1, a2, a3 = sp.symbols('a1 a2 a3')
eqs = []
diff_expr = trunc(dth3_4 - (a1 * E2_q * th3_4 + a2 * th3_4**2 + a3 * th3_4 * th4_4), 10)
p = sp.Poly(diff_expr, h)
for k in range(11):
    eqs.append(p.nth(k))
sol = sp.solve(eqs, [a1, a2, a3])
print("4B: h d/dh (th3^4) = (a1*E2(q) + a2*th3^4 + a3*th4^4) * th3^4 ->", sol)

# Check h d/dh (th4^4) similarly:
dth4_4 = h * sp.diff(th4_4, h)
diff_expr2 = trunc(dth4_4 - (a1 * E2_q * th4_4 + a2 * th3_4 * th4_4 + a3 * th4_4**2), 10)
p2 = sp.Poly(diff_expr2, h)
sol2 = sp.solve([p2.nth(k) for k in range(11)], [a1, a2, a3])
print("4B: h d/dh (th4^4) = (a1*E2(q) + a2*th3^4 + a3*th4^4) * th4^4 ->", sol2)

# Check E4(q) in terms of th3^4, th4^4:
E4_q = 1 + 240 * sum(sum(d**3 for d in range(1, n+1) if n % d == 0) * h**(2*n) for n in range(1, N//2 + 1))
# E4 = th3^8 - th3^4*th4^4 + th4^8
print("4B: E4(q) - (th3^8 - th3^4*th4^4 + th4^8) =", trunc(E4_q - (th3_4**2 - th3_4*th4_4 + th4_4**2), 10))
