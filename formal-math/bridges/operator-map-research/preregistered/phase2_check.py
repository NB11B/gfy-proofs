#!/usr/bin/env python3
"""Phase 2: Exact q-expansions, series reversion, ODE derivation & verification
for all 14 preregistered Gamma_0(N) targets (N = 2, 4, 3, 5).
Exact integer/rational arithmetic only — zero floats."""
import json
import time
from fractions import Fraction
import sympy as sp

t = sp.Symbol('t')

# ==============================================================================
# 1. Exact integer power series primitives (length N, indices 0..N-1)
# ==============================================================================

def ps_mul_int(a, b, N):
    out = [0] * N
    for i in range(N):
        ai = a[i]
        if ai:
            lim = N - i
            for j in range(lim):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
    return out

def ps_pow_int(a, e, N):
    if e == 0:
        r = [0] * N; r[0] = 1; return r
    if e < 0:
        return ps_inv_int(ps_pow_int(a, -e, N), N)
    res = [0] * N; res[0] = 1
    base = a[:N]
    while e > 0:
        if e & 1:
            res = ps_mul_int(res, base, N)
        e >>= 1
        if e:
            base = ps_mul_int(base, base, N)
    return res

def ps_inv_int(a, N):
    """Exact inverse of integer power series with a[0] == 1."""
    assert a[0] == 1
    inv = [0] * N
    inv[0] = 1
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            ak = a[k]
            if ak:
                s += ak * inv[n - k]
        inv[n] = -s
    return inv

def ps_subst_int(a, k, N):
    """Compute a(q^k) up to q^{N-1}."""
    out = [0] * N
    for i in range(N):
        if i * k >= N:
            break
        out[i * k] = a[i]
    return out

def ps_euler_prod(N):
    """Compute prod_{n>=1} (1 - q^n) = sum_{k in Z} (-1)^k q^{k(3k-1)/2} up to q^{N-1}."""
    out = [0] * N
    out[0] = 1
    k = 1
    while True:
        p1 = k * (3 * k - 1) // 2
        p2 = k * (3 * k + 1) // 2
        if p1 >= N and p2 >= N:
            break
        sgn = -1 if (k & 1) else 1
        if p1 < N:
            out[p1] += sgn
        if p2 < N:
            out[p2] += sgn
        k += 1
    return out

def ps_E2(N):
    """E2(q) = 1 - 24 * sum_{n>=1} sigma_1(n) q^n."""
    sig1 = [0] * N
    for d in range(1, N):
        for m in range(d, N, d):
            sig1[m] += d
    out = [0] * N
    out[0] = 1
    for n in range(1, N):
        out[n] = -24 * sig1[n]
    return out

def ps_E4(N):
    """E4(q) = 1 + 240 * sum_{n>=1} sigma_3(n) q^n."""
    sig3 = [0] * N
    for d in range(1, N):
        d3 = d * d * d
        for m in range(d, N, d):
            sig3[m] += d3
    out = [0] * N
    out[0] = 1
    for n in range(1, N):
        out[n] = 240 * sig3[n]
    return out

def ps_theta3_2tau(N):
    """theta_3(2*tau) = sum_{n in Z} q^{n^2}."""
    out = [0] * N
    out[0] = 1
    n = 1
    while n * n < N:
        out[n * n] = 2
        n += 1
    return out

def ps_borwein_a(N):
    """a(q) = sum_{m,n in Z} q^{m^2 + m*n + n^2}."""
    out = [0] * N
    lim = int((4 * N // 3) ** 0.5) + 3
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            v = m * m + m * n + n * n
            if v < N:
                out[v] += 1
    return out

def ps_compose_int(f, g, N):
    """Compute f(g(t)) mod t^N where g[0] == 0 (Horner's method in Z[[t]])."""
    assert g[0] == 0
    # Use Horner from degree N-1 down to 0
    res = [0] * N
    res[0] = f[N - 1]
    for i in range(N - 2, -1, -1):
        res = ps_mul_int(res, g, N)
        res[0] += f[i]
    return res

def ps_revert_int(t_of_q, N):
    """Exact compositional inverse q(t) of t(q) = q + c2*q^2 + ... in Z[[t]] via Newton/term-by-term.
    t_of_q[0] == 0, t_of_q[1] == 1."""
    assert t_of_q[0] == 0 and t_of_q[1] == 1
    # Maintain powers q^k mod t^N incrementally? Even faster: Newton's method!
    # Start with q_1(t) = t (exact mod t^2), double precision each step:
    # q_{2m} = q_m - (t(q_m) - t) / t'(q_m) mod t^{2m}.
    # Wait: t'(q) has constant term 1, so division is exact in Z[[t]]!
    t_deriv = [(i + 1) * t_of_q[i + 1] if i + 1 < N else 0 for i in range(N)]
    q = [0] * N
    q[1] = 1
    m = 2
    while m < N:
        nm = min(2 * m, N)
        t_q = ps_compose_int(t_of_q[:nm], q[:nm], nm)
        diff = [t_q[i] - (1 if i == 1 else 0) for i in range(nm)]
        tp_q = ps_compose_int(t_deriv[:nm], q[:nm], nm)
        inv_tp = ps_inv_int(tp_q, nm)
        corr = ps_mul_int(diff, inv_tp, nm)
        for i in range(nm):
            q[i] -= corr[i]
        m = nm
    # Verify t(q(t)) == t mod t^N
    chk = ps_compose_int(t_of_q, q, N)
    assert chk[0] == 0 and chk[1] == 1 and all(chk[i] == 0 for i in range(2, N)), "Reversion failed!"
    return q

# ==============================================================================
# 2. Symbolic Sym^k + gauge ODE builder over QQ(t)
# ==============================================================================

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

def derive_module_ode(A_expr, B_expr, k, gauge_expr, init_vec, var=t):
    """Given base 2nd-order ODE y'' = A*y' + B*y, gauge g'/g = gauge_expr,
    and initial vector v = sum_{m=0}^k init_vec[m] * y^{k-m} (y')^m (so f = G * v with G'/G = gauge_expr),
    symbolically compute the exact minimal ODE of order <= k+1 in ZZ[t]<D_t>."""
    dim = k + 1
    K = sp.QQ.frac_field(var)
    A = K.from_sympy(sp.cancel(A_expr))
    B = K.from_sympy(sp.cancel(B_expr))
    G = K.from_sympy(sp.cancel(gauge_expr))

    def diff_elem(e):
        return K.from_sympy(sp.cancel(sp.diff(K.to_sympy(e), var)))

    # Build columns for f^{(j)} = G * (sum_m col[j][m] y^{k-m} (y')^m)
    cols = [[K.from_sympy(sp.cancel(init_vec[m])) for m in range(dim)]]
    for j in range(dim):
        prev = cols[-1]
        nxt = [K.zero] * dim
        for m in range(dim):
            c = prev[m]
            if c == K.zero:
                continue
            # d/dt (G * c * y^{k-m} (y')^m) / G
            nxt[m] = nxt[m] + diff_elem(c) + G * c
            if m + 1 < dim:
                nxt[m + 1] = nxt[m + 1] + c * K.from_sympy(sp.Integer(k - m))
            if m > 0:
                # m * y^{k-m} (y')^{m-1} * (A y' + B y)
                mK = K.from_sympy(sp.Integer(m))
                nxt[m] = nxt[m] + c * mK * A
                nxt[m - 1] = nxt[m - 1] + c * mK * B
        cols.append(nxt)

    # Find smallest r <= dim such that cols[0..r] are linearly dependent over K
    from sympy.polys.matrices import DomainMatrix
    for r in range(1, dim + 1):
        mat = DomainMatrix([[cols[j][m] for j in range(r + 1)] for m in range(dim)], (dim, r + 1), K)
        ns = mat.nullspace()
        if ns.shape[0] > 0:
            vec = [K.to_sympy(ns[0, j].element) for j in range(r + 1)]
            return clear_poly_coeffs(vec, var)
    raise RuntimeError("No linear dependence found up to dim!")

# ==============================================================================
# 3. Verify ODE on exact integer power series f(t) of length N
# ==============================================================================

def verify_ode_on_series(poly_exprs, series_int, var=t):
    """Exact verification of sum_j p_j(t) f^{(j)}(t) == 0 mod t^{N - r}."""
    r = len(poly_exprs) - 1
    N = len(series_int)
    # Precompute derivatives f^{(j)} up to length N - r
    M = N - r
    derivs = [series_int[:M]]
    cur = series_int[:]
    for j in range(1, r + 1):
        cur = [(i + 1) * cur[i + 1] for i in range(len(cur) - 1)]
        derivs.append(cur[:M])
    # Convert polynomials to integer coeff dicts
    poly_coeffs = []
    for expr in poly_exprs:
        p = sp.Poly(sp.expand(expr), var, domain='ZZ')
        poly_coeffs.append({d[0]: int(c) for d, c in p.terms()})
    # Check each coefficient n = 0 .. M - 1
    for n in range(M):
        acc = 0
        for j, pdict in enumerate(poly_coeffs):
            dj = derivs[j]
            for deg, coeff in pdict.items():
                idx = n - deg
                if idx >= 0:
                    acc += coeff * dj[idx]
        if acc != 0:
            return False, n, acc
    return True, M, 0

# ==============================================================================
# 4. Exact linear-algebra ODE finder (for Heun u_5 and direct verification/minimality)
# ==============================================================================

def find_ode_exact(series_q, order, max_deg, n_eqs=None):
    """Find exact linear ODE sum_{j=0}^{order} p_j(t) f^{(j)}(t) = 0 with deg(p_j) <= max_deg
    using exact QQ DomainMatrix nullspace. series_q is a list of ints or Fractions."""
    from sympy.polys.matrices import DomainMatrix
    N = len(series_q)
    M = N - order
    if n_eqs is None:
        n_eqs = M
    n_eqs = min(n_eqs, M)
    # Derivatives
    derivs = [series_q[:n_eqs]]
    cur = list(series_q)
    for j in range(1, order + 1):
        cur = [(i + 1) * cur[i + 1] for i in range(len(cur) - 1)]
        derivs.append(cur[:n_eqs])
    n_cols = (order + 1) * (max_deg + 1)
    # Use ZZ if all ints else QQ
    all_int = all(isinstance(v, int) for v in series_q[:n_eqs + order])
    dom = sp.ZZ if all_int else sp.QQ
    rows = []
    for n in range(n_eqs):
        row = []
        for j in range(order + 1):
            dj = derivs[j]
            for d in range(max_deg + 1):
                idx = n - d
                val = dj[idx] if idx >= 0 else 0
                if dom == sp.ZZ:
                    row.append(dom(val))
                else:
                    row.append(sp.QQ(val.numerator, val.denominator) if isinstance(val, Fraction) else sp.QQ(val))
        rows.append(row)
    mat = DomainMatrix(rows, (n_eqs, n_cols), dom)
    if dom == sp.ZZ:
        mat = mat.convert_to(sp.QQ)
    ns = mat.nullspace()
    if ns.shape[0] == 0:
        return None
    # Pick lowest leading-degree solution if multiple
    # Actually return all basis vectors as poly lists so caller can pick minimal
    sols = []
    for row_idx in range(ns.shape[0]):
        polys = []
        for j in range(order + 1):
            expr = sp.Integer(0)
            for d in range(max_deg + 1):
                c = sp.QQ.to_sympy(ns[row_idx, j * (max_deg + 1) + d].element)
                if c != 0:
                    expr += c * t**d
            polys.append(expr)
        sols.append(clear_poly_coeffs(polys, t))
    return sols

# ==============================================================================
# 5. Exact singularity & local exponent analyzer
# ==============================================================================

def analyze_singularities(poly_exprs, var=t):
    """Compute exact singular points and exact local exponents at each finite singular point and infinity."""
    r = len(poly_exprs) - 1
    p_lead = sp.Poly(sp.expand(poly_exprs[r]), var, domain='QQ')
    # Factor leading polynomial over QQ
    fac = sp.factor_list(poly_exprs[r], var)
    roots_info = []
    rho = sp.Symbol('rho')
    # Finite singular points: roots of each irreducible factor
    for factor_expr, mult in fac[1]:
        f_roots = sp.roots(factor_expr, var)
        for root_val in f_roots.keys():
            # Compute order of vanishing of p_j at root_val
            # Let z = var - root_val; p_j(root_val + z) = c_j * z^{v_j} + ...
            shifted = [sp.expand(p.subs(var, root_val + sp.Symbol('_z'))) for p in poly_exprs]
            z = sp.Symbol('_z')
            # For Fuchsian regular singular point, lowest power of z in p_j(z) * D_z^j (z^rho) is v_j - j
            vals = []
            for j, sh in enumerate(shifted):
                if sh == 0:
                    vals.append(None)
                else:
                    poly_z = sp.Poly(sh, z)
                    # lowest degree term
                    min_d = min(mon[0] for mon in poly_z.monoms())
                    vals.append(min_d - j)
            min_shift = min(v for v in vals if v is not None)
            # Check Fuchsian: min_shift == vals[r]
            is_fuchsian = (vals[r] == min_shift)
            indicial = sp.Integer(0)
            for j, sh in enumerate(shifted):
                if vals[j] == min_shift:
                    poly_z = sp.Poly(sh, z)
                    min_d = min_shift + j
                    coeff = poly_z.nth(min_d)
                    ff = sp.Integer(1)
                    for m in range(j):
                        ff *= (rho - m)
                    indicial += coeff * ff
            indicial = sp.expand(indicial)
            exp_roots = sp.roots(indicial, rho)
            exps = []
            for er, em in exp_roots.items():
                exps.extend([sp.simplify(er)] * em)
            # Sort for display
            exps_str = sorted([str(e) for e in exps])
            roots_info.append({
                "point": str(sp.simplify(root_val)),
                "fuchsian": is_fuchsian,
                "exponents": [str(e) for e in sorted(exps, key=lambda e: (float(sp.re(e)), float(sp.im(e))))]
            })
    # Infinity: substitute t = 1/w, D_t = -w^2 D_w, test f(t) = w^rho = t^{-rho}
    # For y = t^{-rho}, D_t^j (t^{-rho}) = (-1)^j * rho*(rho+1)*...*(rho+j-1) * t^{-rho-j}
    # So term p_j(t) D_t^j (t^{-rho}) has highest power of t equal to deg(p_j) - j (times t^{-rho})
    degs = []
    for j, p in enumerate(poly_exprs):
        if sp.expand(p) == 0:
            degs.append(None)
        else:
            degs.append(sp.Poly(sp.expand(p), var).degree() - j)
    max_shift = max(d for d in degs if d is not None)
    is_fuchsian_inf = (degs[r] == max_shift)
    indicial_inf = sp.Integer(0)
    for j, p in enumerate(poly_exprs):
        if degs[j] == max_shift:
            lc = sp.Poly(sp.expand(p), var).LC()
            ff = sp.Integer(1)
            for m in range(j):
                ff *= (-rho - m)
            indicial_inf += lc * ff
    indicial_inf = sp.expand(indicial_inf)
    exp_inf_roots = sp.roots(indicial_inf, rho)
    exps_inf = []
    for er, em in exp_inf_roots.items():
        exps_inf.extend([sp.simplify(er)] * em)
    roots_info.append({
        "point": "oo",
        "fuchsian": is_fuchsian_inf,
        "exponents": [str(e) for e in sorted(exps_inf, key=lambda e: (float(sp.re(e)), float(sp.im(e))))]
    })
    return roots_info

# ==============================================================================
# MAIN EXECUTION
# ==============================================================================

t0 = time.time()
N = 180
print(f"Building exact integer q-expansions to N = {N} terms...")

ep1 = ps_euler_prod(N)
ep2 = ps_subst_int(ep1, 2, N)
ep3 = ps_subst_int(ep1, 3, N)
ep4 = ps_subst_int(ep1, 4, N)
ep5 = ps_subst_int(ep1, 5, N)

E2_1 = ps_E2(N)
E2_2 = ps_subst_int(E2_1, 2, N)
E2_3 = ps_subst_int(E2_1, 3, N)
E2_5 = ps_subst_int(E2_1, 5, N)
E4_1 = ps_E4(N)

# Hauptmoduln t_N(q) = q * (epN / ep1)^r
def make_hauptmodul(epN, r):
    ratio = ps_mul_int(epN, ps_inv_int(ep1, N), N)
    p = ps_pow_int(ratio, r, N)
    return [0] + p[:N - 1]

t2_q = make_hauptmodul(ep2, 24)
t4_q = make_hauptmodul(ep4, 8)
t3_q = make_hauptmodul(ep3, 12)
t5_q = make_hauptmodul(ep5, 6)

print(f"t2(q) = {t2_q[:6]}...")
print(f"t4(q) = {t4_q[:6]}...")
print(f"t3(q) = {t3_q[:6]}...")
print(f"t5(q) = {t5_q[:6]}...")

print("Computing exact integer series reversions q(t_N)...")
q_t2 = ps_revert_int(t2_q, N)
q_t4 = ps_revert_int(t4_q, N)
q_t3 = ps_revert_int(t3_q, N)
q_t5 = ps_revert_int(t5_q, N)
print(f"Reversions verified exact mod t^{N} in {time.time() - t0:.2f}s!")

# Target q-expansions (all exact integers!)
F2_q = [2 * E2_2[i] - E2_1[i] for i in range(N)]
F2sq_q = ps_mul_int(F2_q, F2_q, N)
Delta2_q = [0] + ps_mul_int(ps_pow_int(ep1, 8, N), ps_pow_int(ep2, 8, N), N)[:N - 1]

th3_2_q = ps_theta3_2tau(N)
th3_4_q = ps_pow_int(th3_2_q, 4, N)

a_q = ps_borwein_a(N)
a2_q = ps_mul_int(a_q, a_q, N)
b3_q = ps_mul_int(ps_pow_int(ep1, 9, N), ps_inv_int(ps_pow_int(ep3, 3, N), N), N)
c3tilde_q = [0] + ps_mul_int(ps_pow_int(ep3, 9, N), ps_inv_int(ps_pow_int(ep1, 3, N), N), N)[:N - 1]

# Sanity check a^2 == (3 E2(3tau) - E2(tau)) / 2
assert all(2 * a2_q[i] == 3 * E2_3[i] - E2_1[i] for i in range(N)), "a^2 identity mismatch!"

F5_q = [(5 * E2_5[i] - E2_1[i]) // 4 for i in range(N)]
assert all((5 * E2_5[i] - E2_1[i]) % 4 == 0 for i in range(N))
Delta5_q = [0] + ps_mul_int(ps_pow_int(ep1, 4, N), ps_pow_int(ep5, 4, N), N)[:N - 1]

# Compose with q(t_N) to get exact f(t_N) in Z[[t_N]]
targets_q = {
    "T1_G02_F2":      (F2_q,      q_t2, 2, "t2"),
    "T2_G02_F2sq":    (F2sq_q,    q_t2, 2, "t2"),
    "T3_G02_E4":      (E4_1,      q_t2, 2, "t2"),
    "T4_G02_Delta2":  (Delta2_q,  q_t2, 2, "t2"),
    "T5_G02_E2":      (E2_1,      q_t2, 2, "t2"),
    "T6_G04_th3_4":   (th3_4_q,   q_t4, 4, "t4"),
    "T7_G03_a":       (a_q,       q_t3, 3, "t3"),
    "T8_G03_a2":      (a2_q,      q_t3, 3, "t3"),
    "T9_G03_b3":      (b3_q,      q_t3, 3, "t3"),
    "T10_G03_c3t":    (c3tilde_q, q_t3, 3, "t3"),
    "T11_G03_E2":     (E2_1,      q_t3, 3, "t3"),
    "T12_G05_F5":     (F5_q,      q_t5, 5, "t5"),
    "T13_G05_Delta5": (Delta5_q,  q_t5, 5, "t5"),
    "T14_G05_E2":     (E2_1,      q_t5, 5, "t5"),
}

print("Composing all 14 targets with q(t_N)...")
series_t = {}
for name, (fq, qt, lvl, coord) in targets_q.items():
    series_t[name] = ps_compose_int(fq, qt, N)
print(f"All 14 series f(t_N) computed in {time.time() - t0:.2f}s!")

# ==============================================================================
# 6. Derive exact ODEs symbolically for T1..T11 (hypergeometric)
# ==============================================================================

# Base hypergeometric ODE for u(t) = 2F1(a, b; 1; -c*t):
# Let x = -c*t. x(1-x) u_xx + (1 - (a+b+1)x) u_x - a*b u = 0
# In t: t(1 + c*t) u'' + (1 + (a+b+1)*c*t) u' + a*b*c u = 0
# => u'' = -(1 + (a+b+1)*c*t)/(t*(1+c*t)) * u' - (a*b*c)/(t*(1+c*t)) * u
def hg_AB(a, b, c):
    A = -(1 + (a + b + 1) * c * t) / (t * (1 + c * t))
    B = -(a * b * c) / (t * (1 + c * t))
    return A, B

A2, B2 = hg_AB(sp.Rational(1, 4), sp.Rational(1, 4), sp.Integer(64))
A4, B4 = hg_AB(sp.Rational(1, 2), sp.Rational(1, 2), sp.Integer(16))
A3, B3 = hg_AB(sp.Rational(1, 3), sp.Rational(1, 3), sp.Integer(27))

odes = {}
derivation_method = {}

print("\nDeriving symbolic ODEs for T1..T11...")
odes["T1_G02_F2"]     = derive_module_ode(A2, B2, 2, sp.Rational(32, 1) / (1 + 64 * t), [1, 0, 0])
odes["T2_G02_F2sq"]   = derive_module_ode(A2, B2, 4, sp.Integer(64) / (1 + 64 * t), [1, 0, 0, 0, 0])
odes["T3_G02_E4"]     = derive_module_ode(A2, B2, 4, sp.Integer(256) / (1 + 256 * t), [1, 0, 0, 0, 0])
odes["T4_G02_Delta2"] = derive_module_ode(A2, B2, 8, sp.Integer(1) / t, [1] + [0]*8)
odes["T5_G02_E2"]     = derive_module_ode(A2, B2, 2, sp.Rational(32, 1) / (1 + 64 * t), [1, 12 * t, 0])

odes["T6_G04_th3_4"]  = derive_module_ode(A4, B4, 2, sp.Integer(16) / (1 + 16 * t), [1, 0, 0])

odes["T7_G03_a"]      = derive_module_ode(A3, B3, 1, sp.Integer(9) / (1 + 27 * t), [1, 0])
odes["T8_G03_a2"]     = derive_module_ode(A3, B3, 2, sp.Integer(18) / (1 + 27 * t), [1, 0, 0])
odes["T9_G03_b3"]     = derive_module_ode(A3, B3, 3, sp.Integer(0), [1, 0, 0, 0])
odes["T10_G03_c3t"]   = derive_module_ode(A3, B3, 3, sp.Integer(1) / t, [1, 0, 0, 0])
odes["T11_G03_E2"]    = derive_module_ode(A3, B3, 2, sp.Integer(18) / (1 + 27 * t), [1, 12 * t, 0])

for k_name in list(odes.keys()):
    derivation_method[k_name] = "symbolic_hypergeometric_Sym_k"

# ==============================================================================
# 7. Gamma_0(5) (Heun!): Find exact 2nd-order Heun ODE for u_5, and direct ODEs for T12..T14
# ==============================================================================

print("\nFinding exact Heun ODE for Gamma_0(5)...")
# Compute u_5(t5) = (1 + 22*t5 + 125*t5^2)^{-1/4} * F5(t5)^{1/2} in QQ[[t5]]
def ps_pow_rat(a_int, alpha_frac, N):
    """Exact (a(t))^alpha where a[0] == 1, using y' * a = alpha * a' * y."""
    assert a_int[0] == 1
    y = [Fraction(0)] * N
    y[0] = Fraction(1)
    for n in range(1, N):
        # n * y[n] = sum_{k=1}^n (alpha*k - (n-k)) * a[k] * y[n-k]
        s = Fraction(0)
        for k in range(1, n + 1):
            ak = a_int[k]
            if ak:
                s += (alpha_frac * k - (n - k)) * ak * y[n - k]
        y[n] = s / n
    return y

poly5 = [0] * N
poly5[0] = 1; poly5[1] = 22; poly5[2] = 125
p5_m14 = ps_pow_rat(poly5, Fraction(-1, 4), N)
F5_half = ps_pow_rat(series_t["T12_G05_F5"], Fraction(1, 2), N)
# Multiply p5_m14 * F5_half
u5_t = [Fraction(0)] * N
for i in range(N):
    ai = p5_m14[i]
    if ai:
        for j in range(N - i):
            u5_t[i + j] += ai * F5_half[j]

# Find 2nd-order Heun ODE for u5_t (max_deg = 3, unknowns = 3*4 = 12, use 50 eqs, verify on all 180!)
sols_u5 = find_ode_exact(u5_t, order=2, max_deg=3, n_eqs=50)
assert sols_u5 is not None and len(sols_u5) == 1, f"Expected unique Heun ODE for u5, got {sols_u5}"
u5_ode = sols_u5[0]
print("FOUND Heun ODE for u_5(t5):", [str(p) for p in u5_ode])

# Verify u5_ode on ALL N=180 terms of u5_t!
M_u5 = N - 2
du5 = [u5_t[:M_u5]]
cur = list(u5_t)
for j in range(1, 3):
    cur = [(i + 1) * cur[i + 1] for i in range(len(cur) - 1)]
    du5.append(cur[:M_u5])
for n in range(M_u5):
    acc = Fraction(0)
    for j, pexpr in enumerate(u5_ode):
        p = sp.Poly(sp.expand(pexpr), t, domain='ZZ')
        for d, c in p.terms():
            idx = n - d[0]
            if idx >= 0:
                acc += int(c) * du5[j][idx]
    assert acc == 0, f"u5 Heun ODE failed at n={n}: {acc}"
print(f"u_5 Heun ODE VERIFIED EXACT on all {M_u5} terms (12 unknowns, N >= 14x unknowns)!")

# Derive T12, T13, T14 symbolically from u_5's Heun ODE!
A5 = -u5_ode[1] / u5_ode[2]
B5 = -u5_ode[0] / u5_ode[2]
Q5 = 1 + 22 * t + 125 * t**2
odes["T12_G05_F5"]     = derive_module_ode(A5, B5, 2, sp.Rational(1, 2) * sp.diff(Q5, t) / Q5, [1, 0, 0])
odes["T13_G05_Delta5"] = derive_module_ode(A5, B5, 4, sp.Integer(1) / t, [1, 0, 0, 0, 0])
odes["T14_G05_E2"]     = derive_module_ode(A5, B5, 2, sp.Rational(1, 2) * sp.diff(Q5, t) / Q5, [1, 12 * t, 0])
derivation_method["T12_G05_F5"]     = "symbolic_Heun_Sym_2"
derivation_method["T13_G05_Delta5"] = "symbolic_Heun_Sym_4"
derivation_method["T14_G05_E2"]     = "symbolic_Heun_Sym_2_E2"

# Also check directly by exact linear algebra that NO lower-order ODE exists for T12, T13, T14!
for name, expected_ord in [("T12_G05_F5", 3), ("T13_G05_Delta5", 5), ("T14_G05_E2", 3)]:
    for try_ord in range(1, expected_ord):
        sol_low = find_ode_exact(series_t[name], order=try_ord, max_deg=10, n_eqs=140)
        assert sol_low is None, f"UNEXPECTED lower-order ODE of order {try_ord} for {name}!"
    print(f"  {name}: confirmed NO linear ODE of order < {expected_ord} (up to poly deg 10)!")

# ==============================================================================
# 8. Verify ALL 14 ODEs on all N=180 exact q-reverted terms & analyze singularities
# ==============================================================================

results = {}
print("\n=== VERIFICATION & SINGULARITY REPORT ===")
for name in targets_q.keys():
    ode = odes[name]
    ok, n_chk, err = verify_ode_on_series(ode, series_t[name])
    assert ok, f"ODE verification FAILED for {name} at n={n_chk}: {err}"
    sings = analyze_singularities(ode)
    ord_ = len(ode) - 1
    degs = [sp.Poly(sp.expand(p), t).degree() if sp.expand(p) != 0 else -1 for p in ode]
    unknowns = sum(d + 1 for d in degs if d >= 0)
    results[name] = {
        "order": ord_,
        "method": derivation_method[name],
        "verified_terms": n_chk,
        "unknowns": unknowns,
        "poly_degrees": degs,
        "coeffs": [str(sp.expand(p)) for p in ode],
        "leading_factored": str(sp.factor(ode[-1])),
        "singularities": sings,
    }
    print(f"\n[{name}] order={ord_}, verified={n_chk} terms (unknowns={unknowns}, ratio={n_chk}/{unknowns})")
    print(f"  leading factored: {sp.factor(ode[-1])}")
    for s in sings:
        print(f"  sing {s['point']}: fuchsian={s['fuchsian']}, exps={s['exponents']}")

results["u5_Heun_seed"] = {
    "order": 2,
    "verified_terms": M_u5,
    "coeffs": [str(sp.expand(p)) for p in u5_ode],
    "leading_factored": str(sp.factor(u5_ode[-1])),
    "singularities": analyze_singularities(u5_ode),
}

with open("/workspace/research/preregistered/odes_prereg.json", "w") as f:
    json.dump(results, f, indent=2)

# Save exact integer series for pushforward script too
with open("/workspace/research/preregistered/series_prereg.json", "w") as f:
    json.dump({k: [str(v) for v in ser] for k, ser in series_t.items()}, f)

print(f"\nALL 14 TARGETS VERIFIED EXACTLY in {time.time() - t0:.2f}s! Saved odes_prereg.json.")
