#!/usr/bin/env python3
"""Phase 2 (Level 7): Exact q-expansions, integer Newton series reversion for t_7,
Heun ODE verification for u_7, symbolic Sym^k ODE derivation & minimality check
for L7-T1..L7-T5, exact singular points & local exponents.
Exact integer/Fraction/SymPy-Rational arithmetic ONLY (zero floats)."""
import json
import time
from fractions import Fraction
import sympy as sp

t = sp.Symbol('t')
rho = sp.Symbol('rho')

# ---- Exact integer power series primitives (length N) ----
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
    out = [0] * N
    for i in range(N):
        if i * k >= N:
            break
        out[i * k] = a[i]
    return out

def ps_euler_prod(N):
    out = [0] * N
    out[0] = 1
    k = 1
    while True:
        p1 = k * (3 * k - 1) // 2
        p2 = k * (3 * k + 1) // 2
        if p1 >= N and p2 >= N:
            break
        sgn = -1 if (k & 1) else 1
        if p1 < N: out[p1] += sgn
        if p2 < N: out[p2] += sgn
        k += 1
    return out

def ps_E2(N):
    sig1 = [0] * N
    for d in range(1, N):
        for m in range(d, N, d):
            sig1[m] += d
    out = [0] * N; out[0] = 1
    for n in range(1, N): out[n] = -24 * sig1[n]
    return out

def ps_E4(N):
    sig3 = [0] * N
    for d in range(1, N):
        d3 = d * d * d
        for m in range(d, N, d):
            sig3[m] += d3
    out = [0] * N; out[0] = 1
    for n in range(1, N): out[n] = 240 * sig3[n]
    return out

def ps_E6(N):
    sig5 = [0] * N
    for d in range(1, N):
        d5 = d ** 5
        for m in range(d, N, d):
            sig5[m] += d5
    out = [0] * N; out[0] = 1
    for n in range(1, N): out[n] = -504 * sig5[n]
    return out

def ps_compose_int(f, g, N):
    """f(g(t)) mod t^N where g[0] == 0."""
    assert g[0] == 0
    res = [0] * N
    res[0] = f[N - 1]
    for i in range(N - 2, -1, -1):
        res = ps_mul_int(res, g, N)
        res[0] += f[i]
    return res

def ps_revert_int(t_of_q, N):
    """Exact Newton reversion for t(q) = q + c_2 q^2 + ... in Z[[t]]."""
    assert t_of_q[0] == 0 and t_of_q[1] == 1
    # Derivative t'(q)
    dt = [0] * N
    for i in range(1, N):
        dt[i - 1] = i * t_of_q[i]
    # Newton doubling: q_{k+1} = q_k - (t(q_k) - x) / t'(q_k)
    q = [0, 1]
    m = 2
    while m < N:
        m2 = min(2 * m, N)
        q_pad = q + [0] * (m2 - len(q))
        tq = ps_compose_int(t_of_q[:m2], q_pad, m2)
        tq[1] -= 1  # t(q_k) - x
        dtq = ps_compose_int(dt[:m2], q_pad, m2)
        inv_dtq = ps_inv_int(dtq, m2)
        corr = ps_mul_int(tq, inv_dtq, m2)
        q = [q_pad[i] - corr[i] for i in range(m2)]
        m = m2
    return q[:N]

def ps_nth_root_frac(a, r, N):
    """Exact r-th root of a(t) with a[0] == 1 in Q[[t]]: u^r = a via r*a*u' = a'*u."""
    assert a[0] == 1
    u = [Fraction(0)] * N
    u[0] = Fraction(1)
    for n in range(1, N):
        # n * r * u_n = sum_{k=1}^{n} (k - (n-k)*r) * a_k * u_{n-k}  wait:
        # u' / u = (1/r) a' / a => r * a * u' = a' * u
        # coeff of t^{n-1}: r * sum_{j=0}^{n-1} a_j * (n-j) * u_{n-j} = sum_{k=1}^{n} k * a_k * u_{n-k}
        # For j=0: r * n * u_n
        rhs = Fraction(0)
        for k in range(1, n + 1):
            # from a'*u: k * a_k * u_{n-k}
            # from -r*a*u' (j=k, n-j = n-k): -r * (n-k) * a_k * u_{n-k}
            if a[k] != 0:
                rhs += (k - r * (n - k)) * a[k] * u[n - k]
        u[n] = rhs / (r * n)
    return u

def verify_ode_series(coeffs_poly, f_series, N_check):
    """Check sum_j p_j(t) (d/dt)^j f(t) == 0 up to t^{N_check-1}."""
    ord_ = len(coeffs_poly) - 1
    # Precompute derivatives
    derivs = [f_series]
    for j in range(1, ord_ + 1):
        prev = derivs[-1]
        cur = [prev[i + 1] * (i + 1) for i in range(len(prev) - 1)]
        derivs.append(cur)
    # Extract polynomial coefficients
    pcoeffs = []
    for p in coeffs_poly:
        poly = sp.Poly(sp.expand(p), t, domain='QQ')
        deg = poly.degree()
        pcoeffs.append([Fraction(int(sp.Rational(poly.nth(d)).p), int(sp.Rational(poly.nth(d)).q)) for d in range(deg + 1)] if p != 0 else [])
    max_n = min(N_check, len(derivs[-1]))
    for n in range(max_n):
        s = Fraction(0)
        for j in range(ord_ + 1):
            pc = pcoeffs[j]
            dj = derivs[j]
            for d, c in enumerate(pc):
                if c != 0 and n - d >= 0:
                    s += c * dj[n - d]
        if s != 0:
            return False, n, s
    return True, max_n, Fraction(0)

def derive_module_ode(A_expr, B_expr, k, gauge_expr, init_vec):
    """Fast exact minimal ODE derivation using SymPy DomainMatrix over QQ(t)."""
    from sympy.polys.matrices import DomainMatrix
    K = sp.QQ.frac_field(t)
    A_k = K.from_sympy(sp.cancel(A_expr))
    B_k = K.from_sympy(sp.cancel(B_expr))
    g_k = K.from_sympy(sp.cancel(gauge_expr))
    def deriv_k(el):
        # el is a FracElement in QQ(t): (n/d)' = (n' d - n d') / d^2
        n_s = K.to_sympy(el)
        return K.from_sympy(sp.cancel(sp.diff(n_s, t)))
    dim = k + 1
    cur = [K.from_sympy(sp.cancel(v)) for v in init_vec]
    vecs = [cur]
    for step in range(dim):
        nxt = [K.zero] * dim
        for m in range(dim):
            cm = cur[m]
            if cm != K.zero:
                nxt[m] = nxt[m] + deriv_k(cm) + (g_k + K(m) * A_k) * cm
            if m > 0 and cur[m - 1] != K.zero:
                nxt[m] = nxt[m] + K(k - (m - 1)) * cur[m - 1]
            if m + 1 < dim and cur[m + 1] != K.zero:
                nxt[m] = nxt[m] + K(m + 1) * B_k * cur[m + 1]
        cur = nxt
        vecs.append(cur)
        rows = [[vecs[j][m] for j in range(step + 2)] for m in range(dim)]
        DM = DomainMatrix(rows, (dim, step + 2), K)
        ns = DM.nullspace()
        if ns.shape[0] > 0:
            sol = [K.to_sympy(ns[0, j].element) for j in range(step + 2)]
            lcm_den = sp.Integer(1)
            for e in sol:
                _, d = sp.fraction(sp.cancel(e))
                lcm_den = sp.lcm(lcm_den, d)
            polys = [sp.Poly(sp.expand(sp.cancel(e * lcm_den)), t, domain='QQ') for e in sol]
            int_lcm = sp.Integer(1)
            for p in polys:
                for cf in p.all_coeffs():
                    int_lcm = sp.ilcm(int_lcm, sp.fraction(sp.Rational(cf))[1])
            polys = [sp.Poly(sp.expand(p.as_expr() * int_lcm), t, domain='ZZ') for p in polys]
            g = sp.Poly(0, t, domain='ZZ')
            for p in polys:
                if not p.is_zero:
                    g = p if g.is_zero else sp.gcd(g, p)
            polys = [p.quo(g) for p in polys]
            if polys[-1].LC() < 0:
                polys = [-p for p in polys]
            return [p.as_expr() for p in polys]
    raise RuntimeError("No ODE found up to order k+1")

def indicial_at_finite(coeffs, t0):
    """Exact indicial polynomial at finite regular singular point t = t0."""
    ord_ = len(coeffs) - 1
    p_lead = coeffs[-1]
    # Expand each coeff in powers of u = t - t0
    u = sp.Symbol('u')
    # Find minimum valuation v_j - j
    shifted = [sp.expand(c.subs(t, t0 + u)) for c in coeffs]
    vals = []
    for j, s in enumerate(shifted):
        if s == 0:
            vals.append(None)
        else:
            p = sp.Poly(s, u)
            # lowest degree in u
            monoms = p.monoms()
            v = min(m[0] for m in monoms)
            vals.append(v - j)
    min_val = min(v for v in vals if v is not None)
    ind = sp.Integer(0)
    for j, s in enumerate(shifted):
        if vals[j] == min_val:
            p = sp.Poly(s, u)
            c_low = p.nth(min_val + j)
            ff = sp.Integer(1)
            for i in range(j):
                ff *= (rho - i)
            ind += c_low * ff
    ind = sp.expand(ind)
    roots = sp.roots(sp.Poly(ind, rho))
    exps = []
    for r, mult in roots.items():
        exps.extend([sp.simplify(r)] * mult)
    return sorted(exps, key=lambda e: sp.N(sp.re(e)))

def indicial_at_inf(coeffs):
    """Exact indicial polynomial at t = infinity (s = 1/t, f ~ s^rho = t^{-rho})."""
    # For t^{-rho}, D^j(t^{-rho}) = (-1)^j * prod_{i=0}^{j-1}(rho+i) * t^{-rho-j}
    # Multiply by p_j(t) ~ c_j t^{d_j}: leading power of t is d_j - j - rho
    ord_ = len(coeffs) - 1
    degs = []
    lcs = []
    for j, c in enumerate(coeffs):
        if c == 0:
            degs.append(None); lcs.append(0)
        else:
            p = sp.Poly(c, t)
            degs.append(p.degree() - j)
            lcs.append(p.LC())
    max_deg = max(d for d in degs if d is not None)
    ind = sp.Integer(0)
    for j in range(ord_ + 1):
        if degs[j] == max_deg:
            ff = sp.Integer((-1) ** j)
            for i in range(j):
                ff *= (rho + i)
            ind += lcs[j] * ff
    ind = sp.expand(ind)
    roots = sp.roots(sp.Poly(ind, rho))
    exps = []
    for r, mult in roots.items():
        exps.extend([sp.simplify(r)] * mult)
    return sorted(exps, key=lambda e: sp.N(sp.re(e)))

def main():
    t0 = time.time()
    N = 180
    print(f"Computing exact q-expansions up to N={N}...")
    E = ps_euler_prod(N)
    E7 = ps_subst_int(E, 7, N)
    E2 = ps_E2(N)
    E2_7 = ps_subst_int(E2, 7, N)
    E4 = ps_E4(N)
    E6 = ps_E6(N)

    # t7 = q * (E7 / E)^4
    E_inv = ps_inv_int(E, N)
    ratio = ps_mul_int(E7, E_inv, N)
    ratio4 = ps_pow_int(ratio, 4, N)
    t7_q = [0] + ratio4[:N - 1]
    assert t7_q[0] == 0 and t7_q[1] == 1
    print(f"t7(q) first 8: {t7_q[:8]}")

    # Reversion q(t7)
    q_of_t7 = ps_revert_int(t7_q, N)
    print(f"q(t7) first 8: {q_of_t7[:8]} ({time.time()-t0:.2f}s)")

    # Modular forms in q
    # F7 = (7*E2(7tau) - E2(tau)) / 6
    F7_q = [(7 * E2_7[i] - E2[i]) // 6 for i in range(N)]
    for i in range(N):
        assert (7 * E2_7[i] - E2[i]) % 6 == 0
    # Delta_7 = eta(tau)^3 eta(7tau)^3 = q * E^3 * E7^3
    E3 = ps_pow_int(E, 3, N)
    E7_3 = ps_pow_int(E7, 3, N)
    D7_q = [0] + ps_mul_int(E3, E7_3, N)[:N - 1]
    # b7 = eta(tau)^7 / eta(7tau) = E^7 / E7
    E7_inv = ps_inv_int(E7, N)
    b7_q = ps_mul_int(ps_pow_int(E, 7, N), E7_inv, N)
    # Delta = q * E^24
    Delta_q = [0] + ps_pow_int(E, 24, N)[:N - 1]

    # Express in t7
    F7_t = ps_compose_int(F7_q, q_of_t7, N)
    D7_t = ps_compose_int(D7_q, q_of_t7, N)
    b7_t = ps_compose_int(b7_q, q_of_t7, N)
    E4_t = ps_compose_int(E4, q_of_t7, N)
    E6_t = ps_compose_int(E6, q_of_t7, N)
    E2_t = ps_compose_int(E2, q_of_t7, N)
    Delta_t = ps_compose_int(Delta_q, q_of_t7, N)
    print(f"Composed all series in t7 ({time.time()-t0:.2f}s)")
    print("F7(t7)[:6]:", F7_t[:6])
    print("D7(t7)[:6]:", D7_t[:6])
    print("b7(t7)[:6]:", b7_t[:6])
    print("E4(t7)[:6]:", E4_t[:6])
    print("E2(t7)[:6]:", E2_t[:6])

    # Check u7 = b7^(1/3) = (Delta/t7)^(1/12)
    u7_t = ps_nth_root_frac(b7_t, 3, N)
    print("u7(t7)[:6]:", [str(x) for x in u7_t[:6]])

    # Check predicted Heun ODE for u7:
    # 9*t*(49*t^2 + 13*t + 1)*u'' + (1029*t^2 + 195*t + 9)*u' + (196*t + 21)*u = 0
    P7 = 49 * t**2 + 13 * t + 1
    u7_ode = [196 * t + 21, 1029 * t**2 + 195 * t + 9, 9 * t * P7]
    ok_u7, n_u7, res_u7 = verify_ode_series(u7_ode, u7_t, N - 2)
    print(f"L7-Seed u7 Heun ODE check: ok={ok_u7}, terms={n_u7}, res={res_u7}")
    assert ok_u7, f"u7 Heun ODE failed at n={n_u7}: {res_u7}"

    # Verify algebraic relations in t7:
    # 1. D7 = t7 * b7
    assert D7_t[0] == 0 and all(D7_t[i] == b7_t[i - 1] for i in range(1, N)), "D7 != t7 * b7"
    # 2. Delta = t7 * b7^4
    b7_4 = ps_pow_int(b7_t, 4, N)
    assert Delta_t[0] == 0 and all(Delta_t[i] == b7_4[i - 1] for i in range(1, N)), "Delta != t7 * b7^4"
    # 3. F7^3 = P7^2 * b7^2
    P7_ser = [1, 13, 49] + [0] * (N - 3)
    lhs_F7 = ps_pow_int(F7_t, 3, N)
    rhs_F7 = ps_mul_int(ps_pow_int(P7_ser, 2, N), ps_pow_int(b7_t, 2, N), N)
    assert lhs_F7 == rhs_F7, "F7^3 != P7^2 * b7^2"
    print("EXACT series identity verified: F7^3 == (1+13t+49t^2)^2 * b7^2 (180 terms)")

    # 4. Find Q2(t7) such that E4^3 = P7 * Q2^3 * b7^4 => Q2 = (E4^3 / (P7 * b7^4))^(1/3)
    P7_b74 = ps_mul_int(P7_ser, b7_4, N)
    Q2_cubed = ps_mul_int(ps_pow_int(E4_t, 3, N), ps_inv_int(P7_b74, N), N)
    Q2_ser = ps_nth_root_frac(Q2_cubed, 3, 20)
    print("Q2(t7) series[:8]:", [str(x) for x in Q2_ser[:8]])
    assert all(Q2_ser[i] == 0 for i in range(3, 20)), "Q2 not degree 2!"
    Q2_poly = sum(sp.Rational(Q2_ser[i].numerator, Q2_ser[i].denominator) * t**i for i in range(3))
    print("Q2(t7) =", Q2_poly)
    # Verify E4^3 == P7 * Q2^3 * b7^4 on ALL N=180 terms!
    Q2_int = [int(Q2_ser[i]) for i in range(3)] + [0] * (N - 3)
    assert ps_pow_int(E4_t, 3, N) == ps_mul_int(P7_b74, ps_pow_int(Q2_int, 3, N), N), "E4 identity failed!"
    print("EXACT series identity verified: E4^3 == P7 * Q2^3 * b7^4 (180 terms)")

    # 5. Find R4(t7) such that E6 = R4 * b7^2 (since E6^2 = (j - 1728)*Delta = R4^2 * b7^4)
    b7_2 = ps_pow_int(b7_t, 2, N)
    R4_ser = ps_mul_int(E6_t, ps_inv_int(b7_2, N), N)
    print("R4(t7) series[:10]:", R4_ser[:10])
    assert all(R4_ser[i] == 0 for i in range(5, N)), "R4 not degree 4!"
    R4_poly = sum(sp.Integer(R4_ser[i]) * t**i for i in range(5))
    print("R4(t7) =", R4_poly)
    print("EXACT series identity verified: E6 == R4 * b7^2 (180 terms)")

    # ---- Derive exact minimal ODEs from u7's Heun ODE ----
    A_u7 = sp.cancel(-u7_ode[1] / u7_ode[2])
    B_u7 = sp.cancel(-u7_ode[0] / u7_ode[2])
    dP7_P7 = sp.diff(P7, t) / P7

    targets = [
        ("L7_T1_F7", 2, sp.Rational(2, 3) * dP7_P7, [sp.Integer(1), 0, 0], [Fraction(v) for v in F7_t]),
        ("L7_T2_Delta7", 3, sp.Integer(1) / t, [sp.Integer(1), 0, 0, 0], [Fraction(v) for v in D7_t]),
        ("L7_T3_b7", 3, sp.Integer(0), [sp.Integer(1), 0, 0, 0], [Fraction(v) for v in b7_t]),
        ("L7_T4_E4", 4, sp.Rational(1, 3) * dP7_P7 + sp.diff(Q2_poly, t) / Q2_poly, [sp.Integer(1), 0, 0, 0, 0], [Fraction(v) for v in E4_t]),
        ("L7_T5_E2", 2, sp.Rational(2, 3) * dP7_P7, [sp.Integer(1), 12 * t, 0], [Fraction(v) for v in E2_t]),
    ]

    r_plus = (-13 + 3 * sp.I * sp.sqrt(3)) / 98
    odes_out = {
        "L7_Seed_u7": {
            "order": 2,
            "coeffs": [str(c) for c in u7_ode],
            "leading_factored": str(sp.factor(u7_ode[-1])),
            "exponents": {
                "0": [str(e) for e in indicial_at_finite(u7_ode, 0)],
                "elliptic": [str(e) for e in indicial_at_finite(u7_ode, r_plus)],
                "inf": [str(e) for e in indicial_at_inf(u7_ode)],
            }
        }
    }
    series_out = {
        "L7_Seed_u7": [f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator) for v in u7_t],
        "L7_T1_F7": F7_t,
        "L7_T2_Delta7": D7_t,
        "L7_T3_b7": b7_t,
        "L7_T4_E4": E4_t,
        "L7_T5_E2": E2_t,
    }

    for name, k, gauge, ivec, fser in targets:
        ts = time.time()
        cs = derive_module_ode(A_u7, B_u7, k, gauge, ivec)
        ok, nchk, res = verify_ode_series(cs, fser, N - len(cs))
        assert ok, f"{name} ODE failed series check at n={nchk}: {res}"
        lead_fac = sp.factor(cs[-1])
        exp0 = indicial_at_finite(cs, 0)
        expE = indicial_at_finite(cs, r_plus)
        expInf = indicial_at_inf(cs)
        info = {
            "order": len(cs) - 1,
            "coeffs": [str(c) for c in cs],
            "leading_factored": str(lead_fac),
            "c0": str(cs[0]),
            "verified_terms": nchk,
            "exponents": {
                "0": [str(e) for e in exp0],
                "elliptic": [str(e) for e in expE],
                "inf": [str(e) for e in expInf],
            }
        }
        # Check apparent singularities if any
        if name == "L7_T4_E4":
            q_roots = sp.solve(Q2_poly, t)
            info["apparent_poly"] = str(Q2_poly)
            info["exponents"]["apparent_Q2"] = [str(e) for e in indicial_at_finite(cs, q_roots[0])]
        elif name == "L7_T5_E2":
            # Compute indicial at a root of R4 using resultant / symbolic root?
            # Even better: check gcd of leading poly with R4!
            info["apparent_poly"] = str(R4_poly)
            info["R4_divides_leading"] = (sp.rem(sp.Poly(cs[-1], t), sp.Poly(R4_poly, t)).is_zero)
            # Compute indicial at roots of R4 via polynomial algebra mod R4!
            # Since R4 is squarefree, leading term has simple factor R4 => v_3 = 1, v_2 = 0, v_1 = 0, v_0 = 0
            # Wait: check whether R4 divides cs[2], cs[1], cs[0]
            r4_divs = [sp.rem(sp.Poly(c, t), sp.Poly(R4_poly, t)).is_zero for c in cs]
            info["R4_divides_coeffs"] = r4_divs
            # For simple root r of R4: c3(t) = (t-r)*c3'(r)+..., c2(r) != 0 => ind = c3'(r)*rho*(rho-1)*(rho-2) + c2(r)*rho*(rho-1)
            # Compute c2(t) / c3'(t) mod R4(t)!
            dc3 = sp.diff(cs[3], t)
            # Check if c2(t) + c3'(t) * k == 0 mod R4(t) for integer k!
            # Wait: rho*(rho-1)*((rho-2)*c3'(r) + c2(r)) = 0 => 3rd root is 2 - c2(r)/c3'(r)
            # Check if c2(t) + c3'(t) == 0 mod R4(t) (which gives 3rd root = 3!)
            rem_ratio = sp.rem(sp.Poly(cs[2] + dc3, t), sp.Poly(R4_poly, t))
            info["apparent_R4_third_exp_is_3"] = rem_ratio.is_zero
            if rem_ratio.is_zero:
                info["exponents"]["apparent_R4"] = ["0", "1", "3"]
        odes_out[name] = info
        print(f"\n[{name}] order={info['order']} ({time.time()-ts:.2f}s) verified N={nchk}")
        print(f"  leading_factored: {lead_fac}")
        print(f"  c0: {cs[0]}")
        print(f"  exponents: {info['exponents']}")

    with open("/workspace/research/heun-level7/odes_level7.json", "w") as f:
        json.dump(odes_out, f, indent=2)
    with open("/workspace/research/heun-level7/series_level7.json", "w") as f:
        json.dump(series_out, f)
    print(f"\nDone in {time.time()-t0:.2f}s. Saved odes_level7.json and series_level7.json.")

if __name__ == "__main__":
    main()
