
import sympy as sp
from sympy import Rational, Poly, symbols, factor, simplify, Matrix, diff, together, cancel, gcd, expand, numer, denom

x, Y = symbols('x Y')
H23 = x**6 - 8*x**5 + 2*x**4 + 2*x**3 - 11*x**2 + 10*x - 7
Hp23 = diff(H23, x)
R23 = -2*x**4 + 10*x**3 - 2*x**2 + 2

def k_add(u, v):
    return (cancel(u[0] + v[0]), cancel(u[1] + v[1]))

def k_sub(u, v):
    return (cancel(u[0] - v[0]), cancel(u[1] - v[1]))

def k_mul(u, v):
    return (cancel(u[0]*v[0] + H23*u[1]*v[1]), cancel(u[0]*v[1] + u[1]*v[0]))

def k_neg(u):
    return (cancel(-u[0]), cancel(-u[1]))

def k_inv(u):
    n = cancel(u[0]**2 - H23*u[1]**2)
    return (cancel(u[0]/n), cancel(-u[1]/n))

def k_div(u, v):
    return k_mul(u, k_inv(v))

def k_is_zero(u):
    return simplify(u[0]) == 0 and simplify(u[1]) == 0

def k_delta(u):
    a, b = u
    re = cancel(diff(b, x) * H23 + Rational(1, 2) * b * Hp23)
    im = cancel(diff(a, x))
    return (re, im)

def symk_delta(v, k, R_k):
    res = [(Rational(0), Rational(0)) for _ in range(k + 1)]
    half_R = (cancel(R_k[0]/2), cancel(R_k[1]/2))
    for m in range(k + 1):
        res[m] = k_add(res[m], k_delta(v[m]))
        if m + 1 <= k:
            term = (cancel((k - m) * v[m][0]), cancel((k - m) * v[m][1]))
            res[m + 1] = k_add(res[m + 1], term)
        if m - 1 >= 0:
            term = k_mul(v[m], (cancel(m * half_R[0]), cancel(m * half_R[1])))
            res[m - 1] = k_add(res[m - 1], term)
    return res

def find_ode_in_symk(v_init, k, R_k):
    vecs = [v_init]
    for r in range(1, k + 2):
        vecs.append(symk_delta(vecs[-1], k, R_k))
        M = [[vecs[col][row] for col in range(r + 1)] for row in range(k + 1)]
        pivots = []
        row_idx = 0
        for col in range(r + 1):
            piv = None
            for i in range(row_idx, k + 1):
                if not k_is_zero(M[i][col]):
                    piv = i
                    break
            if piv is None:
                continue
            M[row_idx], M[piv] = M[piv], M[row_idx]
            inv_p = k_inv(M[row_idx][col])
            for j in range(col, r + 1):
                M[row_idx][j] = k_mul(M[row_idx][j], inv_p)
            for i in range(k + 1):
                if i != row_idx and not k_is_zero(M[i][col]):
                    fac = M[i][col]
                    for j in range(col, r + 1):
                        M[i][j] = k_sub(M[i][j], k_mul(fac, M[row_idx][j]))
            pivots.append(col)
            row_idx += 1
        if len(pivots) < r + 1:
            coeffs = [(Rational(0), Rational(0)) for _ in range(r + 1)]
            coeffs[r] = (Rational(1), Rational(0))
            for i, pcol in enumerate(pivots):
                coeffs[pcol] = k_neg(M[i][r])
            return r, coeffs
    return None, None

R_k = (R23, Rational(0))

ord_f2, c_f2 = find_ode_in_symk([(Rational(1), Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))], 2, R_k)
print("=== f2 = u^2 ===")
print("order =", ord_f2)
for j, c in enumerate(c_f2):
    print(f"  c[{j}] = ({c[0]}) + ({c[1]})*Y")

ord_f1, c_f1 = find_ode_in_symk([(x, Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))], 2, R_k)
print("\n=== f1 = x * f2 ===")
print("order =", ord_f1)
for j, c in enumerate(c_f1):
    print(f"  c[{j}] = ({factor(c[0])}) + ({factor(c[1])})*Y")

ord_P, c_P = find_ode_in_symk([(Rational(0), Rational(0)), (Rational(2), Rational(0)), (Rational(0), Rational(0))], 2, R_k)
print("\n=== P23 = 2 u delta(u) ===")
print("order =", ord_P)
for j, c in enumerate(c_P):
    print(f"  c[{j}] = ({factor(c[0])}) + ({factor(c[1])})*Y")

v_E2 = [(-11*x**2 + 10*x - 3, Rational(0)), (Rational(12), Rational(0)), (Rational(0), Rational(0))]
ord_E2, c_E2 = find_ode_in_symk(v_E2, 2, R_k)
print("\n=== E2(tau) ===")
print("order =", ord_E2)
for j, c in enumerate(c_E2):
    print(f"  c[{j}] = ({factor(c[0])}) + ({factor(c[1])})*Y")

a6 = -6083*x**6 + 36246*x**5 - 25557*x**4 + 4060*x**3 + 18459*x**2 - 17010*x + 7749
b6 = -6084*x**3 + 12420*x**2 - 3852*x + 540
norm_E6 = factor(expand(a6**2 - H23 * b6**2))
print("\n=== Norm(E6 / f2^3) = a6^2 - H23 * b6^2 ===")
print("  factored =", norm_E6)

den_E2 = denom(c_E2[2][0])
print("\n=== Denominator of c_E2[2] (apparent singularities of E2 in K<delta>) ===")
print("  denom(c_E2[2].re) =", factor(den_E2))
print("  denom(c_E2[2].im) =", factor(denom(c_E2[2][1])))
q_div, r_div = sp.div(expand(a6**2 - H23 * b6**2), expand(den_E2))
print("  Norm(E6) / denom(c_E2[2].re) remainder =", r_div)
if r_div == 0:
    print("  EXACT DIVISOR! Quotient =", factor(q_div))

# Wait: what is the Wronskian of E2 in K<delta>? Let's compute W(E2) directly as an element of K!
# In Sym^2, E2 = (a, b, 0) where a = -11x^2+10x-3, b = 12.
# Wait: E2(tau) = 12 u delta(u) + (-11x^2+10x-3) u^2.
# Let's check the determinant of [v, delta(v), delta^2(v)] in K!
v0 = v_E2
v1 = symk_delta(v0, 2, R_k)
v2 = symk_delta(v1, 2, R_k)
# 3x3 determinant over K:
def det3_k(c0, c1, c2):
    def sub2(a, b, c, d):
        return k_sub(k_mul(a, d), k_mul(b, c))
    t0 = k_mul(c0[0], sub2(c1[1], c2[1], c1[2], c2[2]))
    t1 = k_mul(c1[0], sub2(c0[1], c2[1], c0[2], c2[2]))
    t2 = k_mul(c2[0], sub2(c0[1], c1[1], c0[2], c1[2]))
    return k_add(k_sub(t0, t1), t2)

W_E2 = det3_k(v0, v1, v2)
print("\n=== Wronskian det[E2, delta(E2), delta^2(E2)] in K ===")
print("  W_E2.re =", factor(W_E2[0]))
print("  W_E2.im =", factor(W_E2[1]))
print("  Compare with E6/f2^3 = (a6, b6):")
ratio_W_E6 = k_div(W_E2, (a6, b6))
print("  W_E2 / (E6/f2^3) =", ratio_W_E6)

# Check E4(tau) in Sym^4!
a4 = 265*x**4 - 940*x**3 + 310*x**2 - 60*x - 135
b4 = 264*x - 120
v_E4 = [(a4, b4)] + [(Rational(0), Rational(0))]*4
ord_E4, c_E4 = find_ode_in_symk(v_E4, 4, R_k)
print("\n=== E4(tau) in Sym^4 ===")
print("order =", ord_E4)
print("  Norm(E4 / f2^2) =", factor(expand(a4**2 - H23 * b4**2)))
