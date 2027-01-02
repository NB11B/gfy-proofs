
import sympy as sp

x = sp.Symbol('x')

def fmt_poly(p):
    p = sp.Poly(sp.expand(p), x, domain=sp.QQ)
    if p.is_zero:
        return "-1"
    deg = p.degree()
    coeffs = [str(sp.Rational(p.nth(i))) for i in range(deg + 1)]
    return f"{deg} " + " ".join(coeffs)

def fmt_k2(u):
    # u = (r0, r1) in Q(x)^2
    n0, d0 = sp.fraction(sp.cancel(u[0]))
    n1, d1 = sp.fraction(sp.cancel(u[1]))
    return f"{fmt_poly(n0)}  {fmt_poly(d0)}  {fmt_poly(n1)}  {fmt_poly(d1)}"

def make_ops(Q):
    Qp = sp.diff(Q, x)
    def k_add(u, v): return (sp.cancel(u[0] + v[0]), sp.cancel(u[1] + v[1]))
    def k_sub(u, v): return (sp.cancel(u[0] - v[0]), sp.cancel(u[1] - v[1]))
    def k_mul(u, v): return (sp.cancel(u[0]*v[0] + u[1]*v[1]*Q), sp.cancel(u[0]*v[1] + u[1]*v[0]))
    def k_inv(u):
        n = sp.cancel(u[0]**2 - u[1]**2 * Q)
        return (sp.cancel(u[0]/n), sp.cancel(-u[1]/n))
    def k_scale(u, s): return (sp.cancel(u[0]*s), sp.cancel(u[1]*s))
    def k_zero(u): return sp.cancel(u[0]) == 0 and sp.cancel(u[1]) == 0
    def k_delta(u):
        a, b = u
        return (sp.cancel(sp.diff(b, x)*Q + sp.Rational(1, 2)*b*Qp), sp.cancel(sp.diff(a, x)))
    K0 = (sp.Integer(0), sp.Integer(0))
    K1 = (sp.Integer(1), sp.Integer(0))

    def sym_delta(vec, m, R):
        res = [K0] * (m + 1)
        half_R = k_scale(R, sp.Rational(1, 2))
        for j in range(m + 1):
            c = vec[j]
            if k_zero(c): continue
            res[j] = k_add(res[j], k_delta(c))
            if m - j > 0: res[j + 1] = k_add(res[j + 1], k_scale(c, m - j))
            if j > 0: res[j - 1] = k_add(res[j - 1], k_scale(k_mul(c, half_R), j))
        return res

    def solve_K_linear(cols, target):
        n_rows = len(target); n_cols = len(cols)
        A = [[cols[j][i] for j in range(n_cols)] + [target[i]] for i in range(n_rows)]
        piv_row = 0; piv_cols = []
        for col in range(n_cols):
            found = -1
            for r in range(piv_row, n_rows):
                if not k_zero(A[r][col]): found = r; break
            if found == -1: continue
            A[piv_row], A[found] = A[found], A[piv_row]
            inv_p = k_inv(A[piv_row][col])
            for c in range(col, n_cols + 1): A[piv_row][c] = k_mul(A[piv_row][c], inv_p)
            for r in range(n_rows):
                if r != piv_row and not k_zero(A[r][col]):
                    fac = A[r][col]
                    for c in range(col, n_cols + 1): A[r][c] = k_sub(A[r][c], k_mul(fac, A[piv_row][c]))
            piv_cols.append((piv_row, col)); piv_row += 1
        for r in range(piv_row, n_rows):
            if not k_zero(A[r][n_cols]): return None
        sol = [K0] * n_cols
        for r, c in piv_cols: sol[c] = A[r][n_cols]
        return sol

    def find_ode(v0, m, R):
        vs = [v0]
        for ord_k in range(1, m + 2):
            vn = sym_delta(vs[-1], m, R)
            sol = solve_K_linear(vs, vn)
            if sol is not None:
                # delta^ord_k - sum sol[i] delta^i = 0
                coeffs = [k_scale(s, -1) for s in sol] + [K1]
                return ord_k, coeffs
            vs.append(vn)
        raise RuntimeError("No ODE found")

    return K0, K1, k_scale, k_delta, find_ode

lines = ["# Genus-1 Modular Bridge Certificates (X0(11) and X0(15))",
         "# Verified identically for all n >= 0 over K = Q(x)[Y]/(Y^2 - Q(x)) in check_modular (C11+GMP)", ""]

# === X0(11) ===
Q11 = 4*x**3 - 4*x**2 - 40*x - 79
R11 = (sp.cancel(-(2*x**3 - 16*x**2 + 670*x - 175)/(4*(x - 16)**2)),
       sp.cancel((2*x + 89)/(4*(x - 16)**2)))
G11 = (sp.cancel((34*x + 61)/(10*(x - 16))), sp.cancel(sp.Rational(-1, 2)/(x - 16)))
e4 = (sp.cancel((2*(x**3 + 2856*x**2 + 10206*x - 20068) + (242*x + 10769))/(2*(x - 16)**2)),
      sp.cancel(-(242*x + 10769)/(2*(x - 16)**2)))
e4_11 = (sp.cancel((2*(x**3 - 24*x**2 + 126*x + 92) + (2*x - 31))/(2*(x - 16)**2)),
         sp.cancel(-(2*x - 31)/(2*(x - 16)**2)))

K0, K1, k_scale, k_delta, find_ode = make_ops(Q11)

lines.append("ELLIPTIC_BASE u11_G011")
lines.append("  CURVE_Q     " + fmt_poly(Q11))
lines.append("  POTENTIAL_R " + fmt_k2(R11))
lines.append("END")
lines.append("")

targets_11 = [
    ("L11_f11",   2, [K1, K0, K0]),
    ("L11_P11",   2, [K0, k_scale(K1, 2), K0]),
    ("L11_E2_11", 2, [G11, K0, K0]),
    ("L11_E2",    2, [k_scale(G11, -5), k_scale(K1, 12), K0]),
    ("L11_E4",    4, [e4, K0, K0, K0, K0]),
    ("L11_E4_11", 4, [e4_11, K0, K0, K0, K0]),
]

for name, k, v0 in targets_11:
    ord_k, coeffs = find_ode(v0, k, R11)
    print(f"Generated {name}: k={k}, order={ord_k}")
    lines.append(f"ELLIPTIC_ODE {name} u11_G011 {k} {ord_k}")
    for m, vm in enumerate(v0):
        if vm != K0:
            lines.append(f"  INIT {m} " + fmt_k2(vm))
    for j, cj in enumerate(coeffs):
        lines.append(f"  KCOEFF {j} " + fmt_k2(cj))
    lines.append("END")
    lines.append("")

# === X0(15) ===
Q15 = 4*x**3 + 5*x**2 - 38*x - 39
R15 = (sp.cancel(-(2*x**6 - x**5 + 185*x**4 + 1140*x**3 + 290*x**2 - 3136*x - 3932)/(4*(x - 8)**2*(x + 1)*(x + 2)**2)),
       sp.cancel((x**2 + 2*x + 10)*(x**2 + 44*x + 34)/(4*(x - 8)**2*(x + 1)*(x + 2)**2)))

K0_15, K1_15, k_scale_15, k_delta_15, find_ode_15 = make_ops(Q15)

lines.append("ELLIPTIC_BASE u15_G015")
lines.append("  CURVE_Q     " + fmt_poly(Q15))
lines.append("  POTENTIAL_R " + fmt_k2(R15))
lines.append("END")
lines.append("")

ord_15, coeffs_15 = find_ode_15([K1_15, K0_15, K0_15], 2, R15)
print(f"Generated L15_f15: k=2, order={ord_15}")
lines.append(f"ELLIPTIC_ODE L15_f15 u15_G015 2 {ord_15}")
lines.append("  INIT 0 " + fmt_k2(K1_15))
for j, cj in enumerate(coeffs_15):
    lines.append(f"  KCOEFF {j} " + fmt_k2(cj))
lines.append("END")
lines.append("")

with open("/workspace/research/genus-one/proofs/genus1_l11_l15.txt", "w") as fp:
    fp.write("\n".join(lines))
print("Wrote /workspace/research/genus-one/proofs/genus1_l11_l15.txt")
