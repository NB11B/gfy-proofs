
import sympy as sp
from fractions import Fraction

x = sp.Symbol('x')
Q = 4*x**3 - 4*x**2 - 40*x - 79
Qp = sp.diff(Q, x)

# Work in K = Q(x)[Y]/(Y^2 - Q(x)), where Y = 2y + 1, so y = (Y-1)/2
# Element is pair (a, b) representing a + b*Y, a, b in Q(x)
def k_add(u, v): return (sp.cancel(u[0] + v[0]), sp.cancel(u[1] + v[1]))
def k_sub(u, v): return (sp.cancel(u[0] - v[0]), sp.cancel(u[1] - v[1]))
def k_neg(u): return (sp.cancel(-u[0]), sp.cancel(-u[1]))
def k_mul(u, v):
    return (sp.cancel(u[0]*v[0] + u[1]*v[1]*Q), sp.cancel(u[0]*v[1] + u[1]*v[0]))
def k_inv(u):
    n = sp.cancel(u[0]**2 - u[1]**2 * Q)
    return (sp.cancel(u[0]/n), sp.cancel(-u[1]/n))
def k_scale(u, s): return (sp.cancel(u[0]*s), sp.cancel(u[1]*s))
def k_zero(u): return sp.cancel(u[0]) == 0 and sp.cancel(u[1]) == 0
def k_delta(u):
    # delta_E = Y d/dx: delta_E(a + b Y) = (b' Q + (1/2) b Q') + a' Y
    a, b = u
    return (sp.cancel(sp.diff(b, x)*Q + sp.Rational(1, 2)*b*Qp), sp.cancel(sp.diff(a, x)))

K0 = (sp.Integer(0), sp.Integer(0))
K1 = (sp.Integer(1), sp.Integer(0))

# R11 = r0 + r1*Y
R11 = (sp.cancel(-(2*x**3 - 16*x**2 + 670*x - 175)/(4*(x - 16)**2)),
       sp.cancel((2*x + 89)/(4*(x - 16)**2)))
G = (sp.cancel((34*x + 61)/(10*(x - 16))),
     sp.cancel(sp.Rational(-1, 2)/(x - 16)))

# Sym^m(K u + K u1) where delta_E(u) = u1, delta_E(u1) = (1/2) R11 u
# Basis: e_j = u^{m-j} u1^j for j = 0..m
def sym_delta(vec, m):
    # vec is list of m+1 elements of K
    res = [K0] * (m + 1)
    half_R = k_scale(R11, sp.Rational(1, 2))
    for j in range(m + 1):
        c = vec[j]
        if k_zero(c): continue
        # delta(c) * e_j
        res[j] = k_add(res[j], k_delta(c))
        # c * (m-j) * e_{j+1}
        if m - j > 0:
            res[j + 1] = k_add(res[j + 1], k_scale(c, m - j))
        # c * j * (1/2) R11 * e_{j-1}
        if j > 0:
            res[j - 1] = k_add(res[j - 1], k_scale(k_mul(c, half_R), j))
    return res

# Find minimal linear ODE over K<delta_E> for a vector v0 in Sym^m:
# Compute v0, v1=delta(v0), ..., v_{m+1}=delta^{m+1}(v0) and find first linear dependence over K!
def solve_K_linear(cols, target):
    # Solve sum c_i cols[i] = target over K (using Gaussian elimination over K)
    n_rows = len(target)
    n_cols = len(cols)
    # Augmented matrix
    A = [[cols[j][i] for j in range(n_cols)] + [target[i]] for i in range(n_rows)]
    piv_row = 0
    piv_cols = []
    for col in range(n_cols):
        # find nonzero pivot
        found = -1
        for r in range(piv_row, n_rows):
            if not k_zero(A[r][col]):
                found = r; break
        if found == -1: continue
        A[piv_row], A[found] = A[found], A[piv_row]
        inv_p = k_inv(A[piv_row][col])
        for c in range(col, n_cols + 1):
            A[piv_row][c] = k_mul(A[piv_row][c], inv_p)
        for r in range(n_rows):
            if r != piv_row and not k_zero(A[r][col]):
                fac = A[r][col]
                for c in range(col, n_cols + 1):
                    A[r][c] = k_sub(A[r][c], k_mul(fac, A[piv_row][c]))
        piv_cols.append((piv_row, col))
        piv_row += 1
    # Check consistency
    for r in range(piv_row, n_rows):
        if not k_zero(A[r][n_cols]):
            return None
    if len(piv_cols) < n_cols:
        # dependent columns
        pass
    sol = [K0] * n_cols
    for r, c in piv_cols:
        sol[c] = A[r][n_cols]
    return sol

def find_ode_K(name, v0, m):
    vs = [v0]
    for ord_k in range(1, m + 2):
        vn = sym_delta(vs[-1], m)
        sol = solve_K_linear(vs, vn)
        if sol is not None:
            # vn = sum_{i=0}^{ord_k-1} sol[i] v_i  ==>  delta^ord_k - sum sol[i] delta^i = 0
            print(f"=== {name}: minimal ODE in K<delta_E> has order {ord_k} ===")
            for i, c in enumerate(sol):
                print(f"  coeff of delta^{i} (RHS): ({sp.factor(c[0])}) + ({sp.factor(c[1])})*Y")
            return ord_k, sol
        vs.append(vn)
    print(f"=== {name}: no ODE found up to order {m+1} ===")
    return None

# 1. f11 = u^2 in Sym^2
find_ode_K("f11 = u^2", [K1, K0, K0], 2)

# 2. P11 = delta_E(f11) = 2 u u1 in Sym^2
find_ode_K("P11 = (E2 + 11 E2_11)/12", [K0, k_scale(K1, 2), K0], 2)

# 3. E2^{(11)} = G * u^2 in Sym^2
find_ode_K("E2^(11) = G * f11", [G, K0, K0], 2)

# 4. E2(tau) = 6 P11 - 5 E2^{(11)} = -5 G u^2 + 12 u u1 in Sym^2
find_ode_K("E2(tau) = 6 P11 - 5 E2^(11)", [k_scale(G, -5), k_scale(K1, 12), K0], 2)

# 5. Check indicial exponents of L4 at a root of Q(x) = 4x^3 - 4x^2 - 40x - 79 = 0
# Let alpha be a root of Q(x)=0, so Q(x) = (x-alpha)*Q1(x), Q'(alpha) = Q1(alpha) != 0
# Compute lim_{x->alpha} (x-alpha)^{4-k} L4m[k] symbolically using Q(alpha)=0!
# Actually even simpler: compute the symbolic polynomial residue using mod Q(x)!
r0 = R11[0]; r1 = R11[1]
c = r1 / 2; a0 = -r0 / 2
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
L4m = [sp.cancel(L4[k] / L4[4]) for k in range(5)]

# At a root alpha of Q(x)=0, Q(x) ~ Q'(alpha)*(x-alpha), so (x-alpha)^{4-k} L4m[k] -> (Q(x)/Q'(x))^{4-k} L4m[k] mod Q(x)!
rho = sp.Symbol('rho')
ind_Q = sp.Integer(0)
for k in range(5):
    expr = sp.cancel((Q / Qp)**(4 - k) * L4m[k])
    num, den = sp.fraction(expr)
    # reduce num and den mod Q(x)
    _, rnum = sp.div(sp.Poly(num, x), sp.Poly(Q, x), domain=sp.QQ)
    _, rden = sp.div(sp.Poly(den, x), sp.Poly(Q, x), domain=sp.QQ)
    pk = sp.cancel(rnum.as_expr() / rden.as_expr())
    ff = sp.Integer(1)
    for j in range(k): ff *= (rho - j)
    ind_Q += pk * ff
print("\n=== Indicial polynomial of L4 at any root of Q(x) = 4x^3-4x^2-40x-79 ===")
print(" ", sp.factor(ind_Q), " --> roots =", sp.solve(ind_Q, rho))
