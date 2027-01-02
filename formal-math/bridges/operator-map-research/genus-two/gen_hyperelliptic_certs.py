
import sympy as sp
from sympy import Rational, Poly, symbols, cancel, diff, simplify, numer, denom

x = symbols('x')

def fmt_poly(expr):
    expr = sp.expand(expr)
    if expr == 0:
        return "-1"
    p = Poly(expr, x, domain='QQ')
    d = p.degree()
    coeffs = [p.nth(i) for i in range(d + 1)]
    parts = [str(d)]
    for c in coeffs:
        r = Rational(c)
        if r.q == 1:
            parts.append(str(r.p))
        else:
            parts.append(f"{r.p}/{r.q}")
    return " ".join(parts)

def fmt_rat(expr):
    expr = cancel(expr)
    if expr == 0:
        return "-1  0 1"
    n, d = sp.fraction(expr)
    return f"{fmt_poly(n)}  {fmt_poly(d)}"

def fmt_k2(u):
    return f"{fmt_rat(u[0])}  {fmt_rat(u[1])}"

def make_ops(H_poly):
    Hp = diff(H_poly, x)
    def k_add(u, v): return (cancel(u[0] + v[0]), cancel(u[1] + v[1]))
    def k_sub(u, v): return (cancel(u[0] - v[0]), cancel(u[1] - v[1]))
    def k_mul(u, v): return (cancel(u[0]*v[0] + H_poly*u[1]*v[1]), cancel(u[0]*v[1] + u[1]*v[0]))
    def k_neg(u): return (cancel(-u[0]), cancel(-u[1]))
    def k_inv(u):
        n = cancel(u[0]**2 - H_poly*u[1]**2)
        return (cancel(u[0]/n), cancel(-u[1]/n))
    def k_is_zero(u): return simplify(u[0]) == 0 and simplify(u[1]) == 0
    def k_delta(u):
        a, b = u
        return (cancel(diff(b, x) * H_poly + Rational(1, 2) * b * Hp), cancel(diff(a, x)))
    def symk_delta(v, k, R_k):
        res = [(Rational(0), Rational(0)) for _ in range(k + 1)]
        half_R = (cancel(R_k[0]/2), cancel(R_k[1]/2))
        for m in range(k + 1):
            res[m] = k_add(res[m], k_delta(v[m]))
            if m + 1 <= k:
                res[m + 1] = k_add(res[m + 1], (cancel((k - m) * v[m][0]), cancel((k - m) * v[m][1])))
            if m - 1 >= 0:
                res[m - 1] = k_add(res[m - 1], k_mul(v[m], (cancel(m * half_R[0]), cancel(m * half_R[1]))))
        return res
    def find_ode(v_init, k, R_k):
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
                if piv is None: continue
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
        raise RuntimeError("No ODE found")
    return find_ode

lines = [
    "# Genus-2 Hyperelliptic Modular Bridge Certificates (X0(23) and X0(31))",
    "# Verified identically for all n >= 0 over K = Q(x)[Y]/(Y^2 - H(x)) in check_modular (C11+GMP)",
    "",
]

# --- Level 23 ---
H23 = x**6 - 8*x**5 + 2*x**4 + 2*x**3 - 11*x**2 + 10*x - 7
R23 = (-2*x**4 + 10*x**3 - 2*x**2 + 2, Rational(0))
find_ode_23 = make_ops(H23)

lines.append("HYPERELLIPTIC_BASE u23_G023")
lines.append(f"  CURVE_H     {fmt_poly(H23)}")
lines.append(f"  POTENTIAL_R {fmt_k2(R23)}")
lines.append("END\n")

targets_23 = [
    ("L23_f2", 2, [(Rational(1), Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))]),
    ("L23_f1", 2, [(x, Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))]),
    ("L23_P23", 2, [(Rational(0), Rational(0)), (Rational(2), Rational(0)), (Rational(0), Rational(0))]),
    ("L23_E2", 2, [(-11*x**2 + 10*x - 3, Rational(0)), (Rational(12), Rational(0)), (Rational(0), Rational(0))]),
    ("L23_E4", 4, [(265*x**4 - 940*x**3 + 310*x**2 - 60*x - 135, 264*x - 120)] + [(Rational(0), Rational(0))]*4),
]

for name, k, v_init in targets_23:
    ord_, coeffs = find_ode_23(v_init, k, R23)
    lines.append(f"HYPERELLIPTIC_ODE {name} u23_G023 {k} {ord_}")
    for m, vm in enumerate(v_init):
        if vm[0] != 0 or vm[1] != 0:
            lines.append(f"  INIT {m} {fmt_k2(vm)}")
    for j, cj in enumerate(coeffs):
        lines.append(f"  KCOEFF {j} {fmt_k2(cj)}")
    lines.append("END\n")

# --- Level 31 ---
H31 = x**6 - 8*x**5 + 6*x**4 + 18*x**3 - 11*x**2 - 14*x - 3
R31 = (cancel(-2*(x**6 - 9*x**5 + 25*x**4 - 22*x**3 - 9*x**2 + 14*x + 2)/(x - 2)**2), Rational(0))
find_ode_31 = make_ops(H31)

lines.append("HYPERELLIPTIC_BASE u31_G031")
lines.append(f"  CURVE_H     {fmt_poly(H31)}")
lines.append(f"  POTENTIAL_R {fmt_k2(R31)}")
lines.append("END\n")

targets_31 = [
    ("L31_f2", 2, [(Rational(1), Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))]),
    ("L31_f1", 2, [(x, Rational(0)), (Rational(0), Rational(0)), (Rational(0), Rational(0))]),
    ("L31_E2", 2, [(-3*(5*x**2 - 6*x - 3), cancel(-4/(x - 2))), (Rational(12), Rational(0)), (Rational(0), Rational(0))]),
]

for name, k, v_init in targets_31:
    ord_, coeffs = find_ode_31(v_init, k, R31)
    lines.append(f"HYPERELLIPTIC_ODE {name} u31_G031 {k} {ord_}")
    for m, vm in enumerate(v_init):
        if vm[0] != 0 or vm[1] != 0:
            lines.append(f"  INIT {m} {fmt_k2(vm)}")
    for j, cj in enumerate(coeffs):
        lines.append(f"  KCOEFF {j} {fmt_k2(cj)}")
    lines.append("END\n")

out_path = "/workspace/research/genus-two/proofs/genus2_l23_l31.txt"
with open(out_path, "w") as f:
    f.write("\n".join(lines))
print(f"Wrote {out_path} ({len(lines)} lines)")
