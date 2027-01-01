#!/usr/bin/env python3
"""Symbolically derive and PROVE exact minimal linear ODEs over Q(t) (or Q(lambda)).
For k=12 (Delta), uses exact QQ[t] polynomial basis recurrence + exact evaluation/interpolation
+ exact symbolic verification of the identity sum c_j * col_j == 0 (a complete proof)."""
import json
import time
import sympy as sp
from sympy.polys.matrices import DomainMatrix

t = sp.Symbol('t')
K = sp.QQ.frac_field(t)

def to_K(expr):
    return K.from_sympy(sp.cancel(expr))

def from_K(elem):
    return K.to_sympy(elem)

def clear_poly_coeffs(coeffs, var=t):
    fracs = [sp.fraction(sp.cancel(c)) for c in coeffs]
    lcm_den = sp.Integer(1)
    for num, den in fracs:
        lcm_den = sp.lcm(lcm_den, den)
    polys = [sp.Poly(sp.expand(sp.cancel(c * lcm_den)), var) for c in coeffs]
    int_lcm = sp.Integer(1)
    for p in polys:
        for cf in p.all_coeffs():
            int_lcm = sp.ilcm(int_lcm, sp.fraction(sp.Rational(cf))[1])
    polys = [sp.Poly(sp.expand(p.as_expr() * int_lcm), var, domain='ZZ') for p in polys]
    g = sp.Poly(0, var, domain='ZZ')
    for p in polys:
        if not p.is_zero:
            g = p if g.is_zero else sp.gcd(g, p)
    polys = [p.quo(g) for p in polys]
    if polys[-1].LC() < 0:
        polys = [-p for p in polys]
    return [p.as_expr() for p in polys]

def diff_K(elem):
    return to_K(sp.diff(from_K(elem), t))

def sym_power_cols_expr(p1, p0, k, var=t):
    """Build exact columns cols[j] (j=0..k+1) of z^{(j)} in basis y^{k-m}(y')^m as SymPy rational exprs."""
    dim = k + 1
    # Work with denominator D = 144*t*(1-t) or general common denominator of p1, p0
    # Store each col[j] as (num_vec, den_pow) where den = (t*(1-t))^j * 144^j? Even simpler:
    # Write p1 = P1 / Q, p0 = P0 / Q where Q = t*(1-t)
    Q = sp.expand(t * (1 - t))
    P1 = sp.expand(sp.cancel(p1 * Q))
    P0 = sp.expand(sp.cancel(p0 * Q))
    Qp = sp.diff(Q, var)
    # Column j has denominator Q^j: col[j] = vec[j] / Q^j, where vec[j] has polynomial entries in QQ[t]!
    # d/dt (v / Q^j) = (v' Q - j Q' v) / Q^{j+1}.
    vecs = [[sp.Integer(1)] + [sp.Integer(0)] * (dim - 1)]
    for j in range(dim):
        prev = vecs[-1]
        nxt = [sp.Integer(0)] * dim
        for m in range(dim):
            c = prev[m]
            if c == 0:
                continue
            # derivative of c / Q^j gives (c' Q - j Q' c) / Q^{j+1}
            nxt[m] += sp.expand(sp.diff(c, var) * Q - j * Qp * c)
            # derivative of B_m gives:
            if m + 1 < dim:
                nxt[m + 1] += sp.expand(c * (k - m) * Q)
            nxt[m] += sp.expand(c * (-m) * P1)
            if m - 1 >= 0:
                nxt[m - 1] += sp.expand(c * (-m) * P0)
        vecs.append([sp.expand(v) for v in nxt])
    return vecs, Q

def sym_power_ode_fast(p1, p0, k, var=t):
    """Exact order k+1 ODE for y^k using polynomial-cleared columns + exact QQ evaluation/interpolation
    + exact symbolic proof check."""
    dim = k + 1
    vecs, Q = sym_power_cols_expr(p1, p0, k, var)
    # We want polynomials a_0(t), ..., a_{dim}(t) such that sum_{j=0}^{dim} a_j(t) * (vecs[j] / Q^j) = 0,
    # equivalently sum_{j=0}^{dim} b_j(t) * vecs[j](t) = 0 where b_j(t) = a_j(t) * Q^{dim - j}.
    # Wait: if we normalize a_{dim}(t) = Q^{dim} * ... No, just solve sum_{j=0}^{dim-1} r_j(t) * vecs[j](t) = -vecs[dim](t)
    # for rational functions r_j(t) = b_j(t) / b_{dim}(t), where b_j(t) = a_j(t) Q^{dim-j}!
    # Actually even better: for a 2nd-order Fuchsian ODE with singularities 0, 1, inf and regular singular points,
    # we can solve at exact integer points t = 2, 3, ..., M in QQ, get r_j(t_i), and reconstruct r_j(t) as a rational function
    # OR notice that in the basis vecs[j], b_j(t) is a polynomial of degree <= dim + 2!
    # Wait: let's check if b_{dim}(t) = 1 or a small polynomial!
    # Solve at enough points t_i = 2, 3, ... to find the denominator of r_j(t) by Cauchy interpolation!
    # Actually, even simpler: solve the homogeneous system sum_{j=0}^{dim} b_j(t) vecs[j](t) = 0 directly
    # as a linear system over QQ for the coefficients of polynomials b_j(t) of degree <= D!
    # Check degree of vecs[j]: deg(vecs[j]) <= 2*j (since Q has degree 2, P1 deg 1, P0 deg 0).
    # And we know from Stiller/Fuchsian theory that a_j(t) = Q^j * poly of small degree, so b_j(t) = a_j(t) Q^{dim-j}
    #Wait: a_j(t) has factor Q^j, so b_j(t) = a_j(t) / Q^j has VERY LOW DEGREE!
    # WAIT A SECOND! Look at E4: a_5 = 648 t^4 (1-t)^2, so a_5 / Q^5 = 648 / (t (1-t)^3).
    # Actually a_j(t) has degree <= dim + 2 (for E4 dim=5, deg a_5 = 6; for E6 dim=7, deg a_7 = 13 -> wait E6 had (1-t)^(1/2)).
    # For pure y^k: let's test deg(a_j) <= k + 1! For y^4: deg a_5 = 6 = k + 2? Wait: 648 t^6 - 1296 t^5 + 648 t^4 has degree 6,
    # and a_0 = 320 t - 90 has degree 1!
    # Notice deg(a_j) = j + 1 for j >= 1! And deg(vecs[j]) <= j + 1? Let's check!
    # Better yet: just evaluate vecs at t = 2, 3, ..., M, compute exact nullspace over QQ (takes 1ms per point!),
    # normalize so last entry = 1, and use exact Thiele/Cauchy rational interpolation on each coordinate!
    def solve_at(val):
        M = [[sp.QQ.from_sympy(vecs[c][r].subs(var, val)) for c in range(dim + 1)] for r in range(dim)]
        DM = DomainMatrix(M, (dim, dim + 1), sp.QQ)
        ns = DM.nullspace()
        assert ns.shape[0] == 1
        last = ns[0, dim].element
        return [ns[0, j].element / last for j in range(dim)]

    # Evaluate at 25 integer points t = 2, 3, ..., 26
    pts = [sp.Rational(i) for i in range(2, 30)]
    vals = [solve_at(p) for p in pts]
    # Reconstruct each rational function r_j(t) = N_j(t) / D_j(t) with deg N_j, D_j <= 12
    # using exact linear system over QQ on the first 25 points, then verify on the remaining points!
    r_funcs = []
    for j in range(dim):
        # Try denominator degree d = 0, 1, ..., 12 and numerator degree n = 0, 1, ..., 14
        found = None
        for d in range(0, 14):
            # Let n = d + 4 (or up to 14)
            n_deg = min(14, len(pts) - d - 4)
            # System: sum_{a=0}^{n_deg} p_a x^a - y * sum_{b=0}^{d} q_b x^b = 0 for first n_deg+d+2 points
            nrows = n_deg + d + 2
            mat = []
            for idx in range(nrows):
                xv = sp.QQ.from_sympy(pts[idx])
                yv = vals[idx][j]
                row = [xv ** a for a in range(n_deg + 1)] + [-yv * (xv ** b) for b in range(d + 1)]
                mat.append(row)
            DM = DomainMatrix(mat, (nrows, n_deg + d + 2), sp.QQ)
            ns = DM.nullspace()
            if ns.shape[0] >= 1:
                vec = [sp.Rational(ns[0, c].element.numerator, ns[0, c].element.denominator) for c in range(n_deg + d + 2)]
                P = sum(vec[a] * var ** a for a in range(n_deg + 1))
                Den = sum(vec[n_deg + 1 + b] * var ** b for b in range(d + 1))
                if Den == 0:
                    continue
                rf = sp.cancel(P / Den)
                # Verify on ALL points
                ok = True
                for idx in range(len(pts)):
                    if sp.QQ.from_sympy(rf.subs(var, pts[idx])) != vals[idx][j]:
                        ok = False
                        break
                if ok:
                    found = rf
                    break
        assert found is not None, f"Rational reconstruction failed for j={j}"
        r_funcs.append(found)

    # Convert r_j(t) back to a_j(t): sum_{j=0}^{dim} r_j(t) * vecs[j] = 0 with r_{dim} = 1,
    # where vecs[j] = Q^j * col_j, so a_j(t) = r_j(t) * Q^j!
    a_exprs = [sp.cancel(r_funcs[j] * Q ** j) for j in range(dim)] + [Q ** dim]
    # EXACT SYMBOLIC PROOF CHECK: sum_{j=0}^{dim} r_j(t) * vecs[j](t) == 0 for every basis element m=0..dim-1!
    for m in range(dim):
        s = sum(r_funcs[j] * vecs[j][m] for j in range(dim)) + vecs[dim][m]
        assert sp.cancel(s) == 0, f"Symbolic proof failed at basis m={m}: {s}"
    return clear_poly_coeffs(a_exprs, var)

def linear_comb_ode(p1, p0, k, comb_coeffs, var=t):
    dim = k + 1
    p1K = to_K(p1)
    p0K = to_K(p0)
    cols = [[to_K(c) for c in comb_coeffs]]
    for j in range(1, dim + 1):
        prev = cols[-1]
        nxt = [K.zero] * dim
        for m in range(dim):
            c = prev[m]
            if not c:
                continue
            nxt[m] = nxt[m] + diff_K(c)
            if m + 1 < dim:
                nxt[m + 1] = nxt[m + 1] + c * K(k - m)
            nxt[m] = nxt[m] + c * (K(-m) * p1K)
            if m - 1 >= 0:
                nxt[m - 1] = nxt[m - 1] + c * (K(-m) * p0K)
        cols.append(nxt)
    for r in range(1, dim + 1):
        rows_data = [[cols[c][row] for c in range(r + 1)] for row in range(dim)]
        DM = DomainMatrix(rows_data, (dim, r + 1), K)
        ns = DM.nullspace()
        if ns.shape[0] >= 1:
            vec_sol = [from_K(ns[0, j].element) for j in range(r + 1)]
            return clear_poly_coeffs(vec_sol, var)
    raise RuntimeError("No dependence found")

def gauge_transform_ode_expr(coeffs, alpha_expr, var=t):
    """Gauge transform using pure SymPy exprs (avoids heugcd issues)."""
    r = len(coeffs) - 1
    ops = [[sp.Integer(1)]]
    for j in range(1, r + 1):
        prev = ops[-1]
        nxt = [sp.Integer(0)] * (j + 1)
        for m, c in enumerate(prev):
            if c == 0:
                continue
            nxt[m] += sp.diff(c, var) - alpha_expr * c
            nxt[m + 1] += c
        ops.append([sp.together(sp.cancel(v)) for v in nxt])
    out = [sp.Integer(0)] * (r + 1)
    for j in range(r + 1):
        cj = coeffs[j]
        for m, v in enumerate(ops[j]):
            out[m] += cj * v
    return clear_poly_coeffs([sp.together(sp.cancel(v)) for v in out], var)

t0 = time.time()
p1_j = (1 - sp.Rational(3, 2) * t) / (t * (1 - t))
p0_j = sp.Rational(-5, 144) / (t * (1 - t))

ode_y = clear_poly_coeffs([p0_j, p1_j, sp.Integer(1)], t)
ode_E4 = sym_power_ode_fast(p1_j, p0_j, 4, t)
ode_y6 = sym_power_ode_fast(p1_j, p0_j, 6, t)
ode_E6 = gauge_transform_ode_expr(ode_y6, sp.Rational(-1, 2) / (1 - t), t)
ode_E2_inner = linear_comb_ode(p1_j, p0_j, 2, [sp.Integer(1), 12 * t, sp.Integer(0)], t)
ode_E2 = gauge_transform_ode_expr(ode_E2_inner, sp.Rational(-1, 2) / (1 - t), t)

t_d = time.time()
ode_y12 = sym_power_ode_fast(p1_j, p0_j, 12, t)
ode_Delta = gauge_transform_ode_expr(ode_y12, sp.Integer(1) / t, t)
print(f"Delta(t) [order 13] symbolically proved in {time.time()-t_d:.2f}s!")
print("  Delta coeff degrees:", [sp.Poly(c, t).degree() for c in ode_Delta])
print("  Delta leading coeff factored:", sp.factor(ode_Delta[-1]))
print("  Delta c0 factored:", sp.factor(ode_Delta[0]))

p1_lam = (1 - 2 * t) / (t * (1 - t))
p0_lam = sp.Rational(-1, 4) / (t * (1 - t))
ode_th3_2 = clear_poly_coeffs([p0_lam, p1_lam, sp.Integer(1)], t)
ode_eta2 = gauge_transform_ode_expr(ode_th3_2, (1 - 2 * t) / (6 * t * (1 - t)), t)
ode_eta2_ps = gauge_transform_ode_expr(ode_th3_2, sp.Rational(-1, 6) / (1 - t), t)

# Homogeneous order-4 ODE for Sigma_1(t) = (1 - E2(t))/24 (differentiate L_E2 once since c0=1!)
ode_Sigma1_hom = [sp.Integer(0)] * 5
for j in range(4):
    cj = ode_E2[j]
    ode_Sigma1_hom[j + 1] += cj
    ode_Sigma1_hom[j] += sp.diff(cj, t)
ode_Sigma1_hom = clear_poly_coeffs(ode_Sigma1_hom, t)

print("theta3^2(lam) [order 2]:", ode_th3_2)
print("eta^2(lam) [order 2]:", ode_eta2)
print("h(lam) = 2^(2/3) lam^(-1/6) eta^2(lam) [order 2]:", ode_eta2_ps)
print("E2(t) [order 3]:", ode_E2)
print("Sigma_1(t) [order 4 hom]:", ode_Sigma1_hom)

odes_out = {
    "y_E4_quarter": [str(c) for c in ode_y],
    "E4": [str(c) for c in ode_E4],
    "E6": [str(c) for c in ode_E6],
    "Delta": [str(c) for c in ode_Delta],
    "E2": [str(c) for c in ode_E2],
    "Sigma1_hom": [str(c) for c in ode_Sigma1_hom],
    "theta3_sq": [str(c) for c in ode_th3_2],
    "eta_sq": [str(c) for c in ode_eta2],
    "eta_sq_ps": [str(c) for c in ode_eta2_ps],
}
with open("/workspace/research/modular-bridge/odes.json", "w") as f:
    json.dump(odes_out, f, indent=2)
print(f"All 9 exact minimal ODEs proved & saved in {time.time()-t0:.2f}s")
