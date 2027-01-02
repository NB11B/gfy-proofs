
import sympy as sp
from fractions import Fraction

x, y = sp.symbols('x y')
# Curve: y^2 + y = x^3 - x^2 - 10x - 20
# Equivalently Y^2 = 4x^3 - 4x^2 - 40x - 79 where Y = 2y + 1
P_poly = x**3 - x**2 - 10*x - 20
Y2_poly = 4*x**3 - 4*x**2 - 40*x - 79

def reduce_K(expr):
    # Reduce element of Q(x)[y]/(y^2+y-P_poly) to A(x) + B(x)*y
    # First rationalize denominator if y is in denominator
    expr = sp.together(expr)
    num, den = sp.fraction(expr)
    # Reduce num and den mod y^2 + y - P_poly
    def red_poly(p):
        p = sp.Poly(sp.expand(p), y)
        # divide by y^2 + y - P_poly
        _, rem = sp.div(p, sp.Poly(y**2 + y - P_poly, y), domain=sp.QQ[x])
        c1 = rem.nth(1)
        c0 = rem.nth(0)
        return sp.expand(c0), sp.expand(c1)
    n0, n1 = red_poly(num)
    d0, d1 = red_poly(den)
    if d1 != 0:
        # Multiply num and den by conjugate d0 - d1*(y + 1) = (d0 - d1) - d1*y
        # Wait: conjugate of y is -y-1, so (d0 + d1*y)(d0 - d1 - d1*y) = d0^2 - d0*d1 - d1^2*(y^2+y) = d0^2 - d0*d1 - d1^2*P_poly
        conj = (d0 - d1) - d1*y
        n0, n1 = red_poly((n0 + n1*y) * conj)
        den_new = sp.expand(d0**2 - d0*d1 - d1**2 * P_poly)
    else:
        den_new = d0
    return sp.cancel(n0 / den_new), sp.cancel(n1 / den_new)

def delta_E(A, B):
    # Apply delta_E = (2y+1) d/dx to A(x) + B(x)*y
    # delta_E(A) = A' * (2y+1) = A' + 2 A' y
    # delta_E(B*y) = B' * (2y+1)*y + B * (3x^2 - 2x - 10)
    # Note (2y+1)*y = 2y^2 + y = 2(P_poly - y) + y = 2*P_poly - y
    Ap = sp.diff(A, x)
    Bp = sp.diff(B, x)
    res0 = sp.cancel(Ap + 2*P_poly*Bp + (3*x**2 - 2*x - 10)*B)
    res1 = sp.cancel(2*Ap - Bp)
    return res0, res1

def mul_K(e1, e2):
    a0, a1 = e1; b0, b1 = e2
    # (a0 + a1 y)(b0 + b1 y) = a0 b0 + a1 b1 (P_poly - y) + (a0 b1 + a1 b0) y
    return sp.cancel(a0*b0 + a1*b1*P_poly), sp.cancel(a0*b1 + a1*b0 - a1*b1)

def add_K(e1, e2):
    return sp.cancel(e1[0] + e2[0]), sp.cancel(e1[1] + e2[1])

def sub_K(e1, e2):
    return sp.cancel(e1[0] - e2[0]), sp.cancel(e1[1] - e2[1])

def scale_K(e, s):
    return sp.cancel(e[0]*s), sp.cancel(e[1]*s)

def inv_K(e):
    a0, a1 = e
    norm = sp.cancel(a0**2 - a0*a1 - a1**2 * P_poly)
    return sp.cancel((a0 - a1)/norm), sp.cancel(-a1/norm)

# Define G = E2^{(11)} / f11 and R11
G = (sp.Rational(1, 5)*(17*x + 28)/(x - 16), sp.Rational(-1, 1)/(x - 16))
R11 = (sp.cancel((-x**3 + 8*x**2 - 334*x + 132)/(2*(x - 16)**2)),
       sp.cancel((2*x + 89)/(2*(x - 16)**2)))

print("G = E2^(11)/f11 =", G[0], "+ (", G[1], ")*y")
print("R11 =", R11[0], "+ (", R11[1], ")*y")

# Check factorizations of R11 numerator and denominator, and check poles at (16, 60) vs (16, -61)
# Also express R11 in terms of Y = 2y+1: y = (Y-1)/2
Y = sp.Symbol('Y')
R11_Y = sp.cancel(R11[0] + R11[1]*(Y - 1)/2)
print("R11 in terms of (x, Y=2y+1):", sp.collect(sp.expand(sp.numer(R11_Y)), Y), "/", sp.factor(sp.denom(R11_Y)))

G_Y = sp.cancel(G[0] + G[1]*(Y - 1)/2)
print("G in terms of (x, Y=2y+1):", sp.collect(sp.expand(sp.numer(G_Y)), Y), "/", sp.factor(sp.denom(G_Y)))

# Check delta_E(R11)
dR11 = delta_E(*R11)
print("\ndelta_E(R11) =", sp.factor(dR11[0]), "+ (", sp.factor(dR11[1]), ")*y")

# Check delta_E(G)
dG = delta_E(*G)
print("delta_E(G) =", sp.factor(dG[0]), "+ (", sp.factor(dG[1]), ")*y")

# Now eliminate y from delta_E^2(u) = (1/2) R11 u to get the 4th-order ODE for u over Q(x) in delta_E AND in d/dx!
# Let R11 = r0(x) + r1(x) Y, where Y = 2y+1, Y^2 = Y2_poly = 4x^3 - 4x^2 - 40x - 79
r0 = sp.cancel(R11[0] - R11[1]/2)
r1 = sp.cancel(R11[1]/2)
print("\nR11 = r0(x) + r1(x)*Y:")
print("  r0(x) =", sp.factor(r0))
print("  r1(x) =", sp.factor(r1))

# Note: delta_E(u) = Y * u', delta_E^2(u) = Y^2 * u'' + (Y^2)'/2 * u'
# So u satisfies: Y^2 u'' + (1/2)(Y^2)' u' - (1/2) r0 u = (1/2) r1 Y u
# Wait: look how clean that is!
# Let L0(u) = Y^2 u'' + (1/2)(Y^2)' u' - (1/2) r0 u  (purely over Q(x)!)
# Then L0(u) = (1/2) r1 Y u  ==>  Y = 2 L0(u) / (r1 u)  Wait: better, apply d/dx to L0(u) = ((1/2) r1 Y) u!
# Let c(x) = (1/2) r1(x), so L0(u) = c(x) * Y * u.
# Differentiate wrt x:
#   (L0(u))' = (c' Y + c Y') u + c Y u'
# Note Y' = (Y^2)' / (2 Y), so multiply by Y:
#   Y (L0(u))' = (c' Y^2 + (1/2) c (Y^2)') u + c Y^2 u'
#Wait: we want a LINEAR ODE in u with coefficients in Q(x)!
# Since L0(u) = c Y u, we can write Y u = L0(u) / c !
# Now apply L0 to BOTH sides of L0(u) = c Y u? No, simpler:
# Let v = Y u. We have two equations:
#   (1) L0(u) = c v
#   (2) What is L0(v)?
# Since delta_E(v) = delta_E(Y u) = delta_E(Y) u + Y delta_E(u), and Y^2 = Q(x):
# Wait: delta_E^2(u) = (1/2)(r0 + r1 Y) u!
# Apply delta_E^2 to (delta_E^2(u) - (1/2) r0 u) / ((1/2) r1) = Y u!
# Even simpler: the vector (u, delta_E(u)) satisfies:
#   delta_E^2(u) = (1/2) r0 u + (1/2) r1 (Y u)
# Since sigma(Y) = -Y (Galois automorphism of K/Q(x)), let M = delta_E^2 - (1/2) r0 - (1/2) r1 Y.
# In d/dx:
#   M = Q(x) D^2 + (1/2) Q'(x) D - (1/2) r0 - (1/2) r1 Y
# We want a left multiple N * M in Q(x)<D> of minimal order (order 4)!
# Let's compute M_bar * (1/r1) * M? Wait: D does NOT commute with Y, since D(Y) = (Q'/(2Q)) Y!
# Wait: D(Y * f) = Y * (D + Q'/(2Q)) f !!
# THAT'S AMAZING! Y * D * Y^{-1} = D - Q'/(2Q)!
# So if L0(u) = c Y u, then applying D_Y := D - Q'/(2Q) to (1/c) L0(u) = Y u gives:
#   D_Y( (1/c) L0(u) ) = Y * D(u) !
# And applying (Q D_Y^2 + (1/2) Q' D_Y - (1/2) r0) to (1/c) L0(u) = Y u gives:
#   Y * L0(u) = Y * (c Y u) = c Q(x) u !!
# WHOA!! CHECK THAT!
# For ANY operator P(D) over Q(x), P(D_Y)(Y u) = Y * P(D)(u), where D_Y = D - Q'/(2Q)!
# Wait: let's verify D_Y(Y u) = (D - Q'/(2Q))(Y u) = Y' u + Y u' - (Q'/(2Q)) Y u = Y u' = Y D(u)! YES!
# Therefore, L0_conj( (1/c) L0(u) ) = Y * L0(u) = c Q u, where L0_conj is L0 with D replaced by D_Y = D - Q'/(2Q)!!
# Let's compute this EXACT 4th-order ODE over Q(x) in SymPy right now!

Q = Y2_poly
Qp = sp.diff(Q, x)
c = sp.cancel(r1 / 2)
a0 = sp.cancel(-r0 / 2)

# Represent differential operators as lists [coeff of D^0, D^1, ..., D^m]
def op_apply_D(op):
    # D * op
    m = len(op) - 1
    res = [sp.Integer(0)] * (m + 2)
    for k in range(m + 1):
        res[k] = sp.cancel(res[k] + sp.diff(op[k], x))
        res[k + 1] = sp.cancel(res[k + 1] + op[k])
    return res

def op_mul_fn(f, op):
    return [sp.cancel(f * c_i) for c_i in op]

def op_add(op1, op2):
    m = max(len(op1), len(op2))
    res = [sp.Integer(0)] * m
    for k in range(m):
        v = sp.Integer(0)
        if k < len(op1): v += op1[k]
        if k < len(op2): v += op2[k]
        res[k] = sp.cancel(v)
    return res

def op_compose_DY(op):
    # (D - Q'/(2Q)) * op
    return op_add(op_apply_D(op), op_mul_fn(-Qp / (2*Q), op))

# L0 = Q D^2 + (1/2) Q' D + a0
L0 = [a0, sp.cancel(Qp / 2), Q]
# W = (1/c) L0
W = op_mul_fn(1 / c, L0)
# DY(W)
W1 = op_compose_DY(W)
# DY^2(W)
W2 = op_compose_DY(W1)
# L0_conj(W) - c*Q = Q*W2 + (1/2)*Q'*W1 + a0*W - c*Q
L4 = op_add(op_add(op_mul_fn(Q, W2), op_mul_fn(Qp / 2, W1)), op_add(op_mul_fn(a0, W), [-c*Q]))

# Clear denominators
dens = [sp.fraction(sp.cancel(coeff))[1] for coeff in L4]
lcm_den = sp.Integer(1)
for d in dens:
    lcm_den = sp.lcm(lcm_den, d)
L4_poly = [sp.factor(sp.cancel(coeff * lcm_den)) for coeff in L4]
print("\n=== 4th-order ODE for u = f11^{1/2} over Q(x) ===")
for k, coeff in enumerate(L4_poly):
    print(f"  D^{k}: {coeff}")

# Check roots of leading coefficient!
print("\nLeading coeff factored:", L4_poly[4])
