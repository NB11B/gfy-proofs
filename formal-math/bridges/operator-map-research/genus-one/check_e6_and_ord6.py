
import sympy as sp
from fractions import Fraction

# 1. Discriminants of 11a1 and 15a1
def weierstrass_disc(a1, a2, a3, a4, a6):
    b2 = a1**2 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3**2 + 4*a6
    b8 = a1**2*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3**2 - a4**2
    return -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6

d11 = weierstrass_disc(0, -1, 1, -10, -20)
d15 = weierstrass_disc(1, 1, 1, -10, -10)
print("Delta(11a1) =", d11, "=", sp.factorint(abs(d11)), "(sign:", -1 if d11<0 else 1, ")")
print("Delta(15a1) =", d15, "=", sp.factorint(abs(d15)), "(sign:", -1 if d15<0 else 1, ")")

# 2. Check E6(tau)/f11^3 on X0(11) and compare its zeros with the deg-6 apparent factor of E2(tau) ODE!
# Recall E6 = -(1/2) theta_q(E4) / ... no: theta_q(E4) = (E2*E4 - E6)/3, so E6 = E2*E4 - 3*theta_q(E4)!
# In K11: E4 = e4 * f11^2, E2 = 6*P11 - 5*G*f11, theta_q(E4) = f11*delta_E(e4*f11^2) = f11^3 * delta_E(e4) + 2*e4*f11^2*P11!
# Wait: E2*E4 - 3*theta_q(E4) = (6*P11 - 5*G*f11)*e4*f11^2 - 3*(f11^3*delta_E(e4) + 2*e4*f11^2*P11)
# THE P11 TERMS CANCEL IDENTICALLY!!
# E6 / f11^3 = -5 * G * e4 - 3 * delta_E(e4) !!
x = sp.Symbol('x')
Q = 4*x**3 - 4*x**2 - 40*x - 79
Qp = sp.diff(Q, x)

def k_add(u, v): return (sp.cancel(u[0] + v[0]), sp.cancel(u[1] + v[1]))
def k_sub(u, v): return (sp.cancel(u[0] - v[0]), sp.cancel(u[1] - v[1]))
def k_mul(u, v): return (sp.cancel(u[0]*v[0] + u[1]*v[1]*Q), sp.cancel(u[0]*v[1] + u[1]*v[0]))
def k_scale(u, s): return (sp.cancel(u[0]*s), sp.cancel(u[1]*s))
def k_delta(u):
    a, b = u
    return (sp.cancel(sp.diff(b, x)*Q + sp.Rational(1, 2)*b*Qp), sp.cancel(sp.diff(a, x)))
def k_norm(u): return sp.factor(sp.cancel(u[0]**2 - u[1]**2 * Q))

G = (sp.cancel((34*x + 61)/(10*(x - 16))), sp.cancel(sp.Rational(-1, 2)/(x - 16)))
# E4/f11^2 = (x^3 + 2856x^2 + 10206x - 20068 - (242x + 10769)*(Y-1)/2) / (x-16)^2
e4_0 = sp.cancel((2*(x**3 + 2856*x**2 + 10206*x - 20068) + (242*x + 10769)) / (2*(x - 16)**2))
e4_1 = sp.cancel(-(242*x + 10769) / (2*(x - 16)**2))
e4 = (e4_0, e4_1)

e4_11_0 = sp.cancel((2*(x**3 - 24*x**2 + 126*x + 92) + (2*x - 31)) / (2*(x - 16)**2))
e4_11_1 = sp.cancel(-(2*x - 31) / (2*(x - 16)**2))
e4_11 = (e4_11_0, e4_11_1)

# Check 50 G^2 - e4 - 121 e4_11 == 144 R11
R11 = (sp.cancel(-(2*x**3 - 16*x**2 + 670*x - 175)/(4*(x - 16)**2)),
       sp.cancel((2*x + 89)/(4*(x - 16)**2)))
lhs = k_sub(k_sub(k_scale(k_mul(G, G), 50), e4), k_scale(e4_11, 121))
diff_R = k_sub(lhs, k_scale(R11, 144))
print("50 G^2 - e4 - 121 e4_11 - 144 R11 =", diff_R)

e6 = k_sub(k_scale(k_mul(G, e4), -5), k_scale(k_delta(e4), 3))
print("\nE6 / f11^3 =", sp.factor(e6[0]), "+ (", sp.factor(e6[1]), ")*Y")
print("Norm(E6 / f11^3) =", k_norm(e6))

# Compare with the degree-6 factor from E2(tau) ODE!
deg6 = x**6 - 288318*x**5 + 141521931*x**4 + 169928888*x**3 + 8135691435*x**2 + 30544230678*x + 28453700753
print("deg6 in E2 ODE:", deg6)
print("Does Norm(E6/f11^3) numerator divide deg6?", sp.cancel(sp.numer(k_norm(e6)) / deg6))

# Also check Norm(e4) (the 4 zeros of E4 on X0(11)):
print("Norm(E4 / f11^2) =", k_norm(e4))

# 3. Check minimal order of f11 over Q(x)<d/dx> by eliminating Y from delta_E^3(f) = 2 R11 delta_E(f) + delta_E(R11) f!
# In Sym^2 over Q(x): the solution space over K has dim 3, and since R11 is not in Q(x), over Q(x) the Galois conjugate
# is linearly independent, so dim <= 6. Let's check exact order (is it 6?) by checking if the 6-dim space is irreducible
# or directly computing the Wronskian of (f, f', ..., f^(5)) in the 6-dim space Sym^2(K u + K u1) over Q(x)!
# Actually: f = u^2, and over Q(x) the basis of K * Sym^2 is {u^2, u*u1, u1^2, Y*u^2, Y*u*u1, Y*u1^2} (dim 6 over Q(x)).
# Let's compute D^0(f), D^1(f), ..., D^6(f) in this 6-dim Q(x)-vector space!
# Note D = (1/Y) delta_E, so D(a * v) = a' v + a * (1/Y) delta_E(v), and D(Y * a * v) = (a' Y + a Q'/(2Y)) v + a delta_E(v).
# Represent vector in Q(x)^6 as [c0, c1, c2, d0, d1, d2] meaning sum c_j e_j + Y * sum d_j e_j where e_j = u^{2-j} u1^j.
r0, r1 = R11
def apply_D_vec6(vec):
    c = vec[:3]; d = vec[3:]
    # First compute delta_E(sum c_j e_j + Y sum d_j e_j) in K^3:
    # delta_E(c_j + d_j Y) = (d_j' Q + 1/2 d_j Q') + c_j' Y
    # delta_E(e_0) = 2 e_1; delta_E(e_1) = (1/2) R11 e_0 + e_2; delta_E(e_2) = R11 e_1
    res_k = [(sp.Integer(0), sp.Integer(0)) for _ in range(3)]
    for j in range(3):
        u = (c[j], d[j])
        res_k[j] = k_add(res_k[j], k_delta(u))
        if 2 - j > 0:
            res_k[j + 1] = k_add(res_k[j + 1], k_scale(u, 2 - j))
        if j > 0:
            res_k[j - 1] = k_add(res_k[j - 1], k_scale(k_mul(u, R11), sp.Rational(j, 2)))
    # Now divide by Y: (a + b Y)/Y = b + (a/Q) Y!
    out_c = [sp.cancel(res_k[j][1]) for j in range(3)]
    out_d = [sp.cancel(res_k[j][0] / Q) for j in range(3)]
    return out_c + out_d

# Evaluate at a generic rational point x = 1 (not a pole or root of Q) to check exact rank of [f, Df, ..., D^5 f] over Q!
v = [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0)]
vecs = [v]
for k in range(6):
    v = apply_D_vec6(v)
    vecs.append(v)

M6 = sp.Matrix([[vecs[col][row].subs(x, 1) for col in range(6)] for row in range(6)])
print("\nRank of [f11, D f11, ..., D^5 f11] at x=1:", M6.rank(), "(6 => minimal order over Q(x)<d/dx> is 6!)")
