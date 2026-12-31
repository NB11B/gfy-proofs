#!/usr/bin/env python3
"""Exact Fraction structure detectors (shortcut tests) for formal power series.
Every fit uses exact rational linear algebra and is validated on held-out terms."""
from fractions import Fraction
from math import comb, factorial, gcd
from functools import reduce
from series_ops import FPS, make_seeds, cantor_moments, takagi_moments

# --- Exact Fraction Linear Algebra ---

def nullspace_vector(rows, num_cols):
    """Find one nonzero vector v in Q^{num_cols} such that rows @ v == 0, or None."""
    if not rows:
        return None
    # Copy rows as lists of Fraction
    M = [list(r) for r in rows]
    m = len(M)
    pivots = []
    r_idx = 0
    for c in range(num_cols):
        if r_idx >= m:
            break
        piv = None
        for i in range(r_idx, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r_idx], M[piv] = M[piv], M[r_idx]
        pv = M[r_idx][c]
        if pv != 1:
            M[r_idx] = [v / pv for v in M[r_idx]]
        for i in range(m):
            if i != r_idx and M[i][c] != 0:
                fac = M[i][c]
                row_p = M[r_idx]
                row_i = M[i]
                for j in range(c, num_cols):
                    row_i[j] -= fac * row_p[j]
        pivots.append((r_idx, c))
        r_idx += 1
    piv_cols = {c for _, c in pivots}
    free_cols = [c for c in range(num_cols) if c not in piv_cols]
    if not free_cols:
        return None
    # Pick the last free column = 1, others = 0
    fc = free_cols[-1]
    v = [Fraction(0, 1)] * num_cols
    v[fc] = Fraction(1, 1)
    for row_i, pc in pivots:
        v[pc] = -M[row_i][fc]
    # Clear denominators and normalize by gcd
    return normalize_frac_vec(v)

def normalize_frac_vec(v):
    """Scale rational vector to primitive integer vector with positive first nonzero entry."""
    denoms = [x.denominator for x in v if x != 0]
    if not denoms:
        return v
    lcm_d = reduce(lambda a, b: a * b // gcd(a, b), denoms, 1)
    ints = [int(x * lcm_d) for x in v]
    g = reduce(gcd, [abs(x) for x in ints if x != 0], 0)
    if g > 1:
        ints = [x // g for x in ints]
    for x in ints:
        if x != 0:
            if x < 0:
                ints = [-y for y in ints]
            break
    return [Fraction(x, 1) for x in ints]

# --- 0. Polynomial Detector ---

def detect_polynomial(c):
    """Check if c[n] == 0 for all n >= d (with at least 10 trailing zeros)."""
    N = len(c)
    last_nz = -1
    for i in range(N - 1, -1, -1):
        if c[i] != 0:
            last_nz = i
            break
    if last_nz <= N - 10:
        return {"class": "polynomial", "degree": max(0, last_nz), "witness_size": max(1, last_nz + 1),
                "witness": f"poly(deg={max(0, last_nz)})"}
    return None

# --- 1. Rational Generating Function Detector ---

def detect_rational_gf(c, max_q=6):
    """f(x) = P(x)/Q(x) <=> constant-coeff linear recurrence sum_{j=0}^d q_j c_{n-j} = 0 for n > deg P."""
    N = len(c)
    fit_end = min(N - 8, 20)
    for dq in range(1, max_q + 1):
        for dp in range(0, max_q + 1):
            start = max(dq, dp + 1)
            if fit_end - start < dq + 2:
                continue
            rows = []
            for n in range(start, fit_end):
                rows.append([c[n - j] for j in range(dq + 1)])
            v = nullspace_vector(rows, dq + 1)
            if v is None or v[0] == 0:
                continue
            # Validate on ALL held-out terms [fit_end, N)
            ok = True
            for n in range(fit_end, N):
                if sum(v[j] * c[n - j] for j in range(dq + 1)) != 0:
                    ok = False
                    break
            if ok:
                # Recompute P(x) = Q(x)*f(x) up to dp and check P[dp+1..start-1] == 0
                q_ints = [int(x) for x in v]
                p_coeffs = [sum(v[j] * c[n - j] for j in range(min(n, dq) + 1)) for n in range(start)]
                if all(p_coeffs[k] == 0 for k in range(dp + 1, start)):
                    return {
                        "class": "rational_gf",
                        "deg_p": dp,
                        "deg_q": dq,
                        "witness_size": dp + dq + 1,
                        "witness": f"Q(x)={q_ints} (validated on {N - fit_end} held-out terms)",
                    }
    return None

# --- 2. Hypergeometric Detector ---

def _fit_ratio_poly(seq, max_deg=3):
    """Check if seq[n+1]/seq[n] = P(n)/Q(n) for deg P, Q <= max_deg."""
    M = len(seq)
    if M < 12 or any(x == 0 for x in seq):
        return None
    fit_end = min(M - 6, 14)
    for dp in range(0, max_deg + 1):
        for dq in range(0, max_deg + 1):
            num_cols = (dp + 1) + (dq + 1)
            if fit_end < num_cols + 1:
                continue
            # seq[n+1] * Q(n) - seq[n] * P(n) == 0
            rows = []
            for n in range(fit_end):
                row = [-seq[n] * Fraction(n**k, 1) for k in range(dp + 1)]
                row += [seq[n + 1] * Fraction(n**k, 1) for k in range(dq + 1)]
                rows.append(row)
            v = nullspace_vector(rows, num_cols)
            if v is None:
                continue
            P = v[:dp + 1]
            Q = v[dp + 1:]
            if all(x == 0 for x in P) or all(x == 0 for x in Q):
                continue
            # Validate on ALL held-out terms [fit_end, M-1)
            ok = True
            for n in range(fit_end, M - 1):
                lhs = seq[n + 1] * sum(Q[k] * Fraction(n**k, 1) for k in range(dq + 1))
                rhs = seq[n] * sum(P[k] * Fraction(n**k, 1) for k in range(dp + 1))
                if lhs != rhs:
                    ok = False
                    break
            if ok:
                return {
                    "class": "hypergeometric",
                    "deg_p": dp,
                    "deg_q": dq,
                    "witness_size": dp + dq + 2,
                    "witness": f"P(n)={[int(x) for x in P]}, Q(n)={[int(x) for x in Q]} (validated on {M - 1 - fit_end} terms)",
                }
    return None

def detect_hypergeometric(c):
    # Strip leading zeros
    v = 0
    while v < len(c) and c[v] == 0:
        v += 1
    s = c[v:]
    res = _fit_ratio_poly(s)
    if res:
        return res
    # Check stride-2 (e.g., cosh, sinh, cos, sin)
    if len(s) >= 24 and all(s[2 * k + 1] == 0 for k in range(len(s) // 2)):
        even_s = [s[2 * k] for k in range((len(s) + 1) // 2)]
        res2 = _fit_ratio_poly(even_s)
        if res2:
            res2["witness"] = "stride=2: " + res2["witness"]
            return res2
    return None

# --- 3. q-Hypergeometric & Pantograph Detector ---

Q_BASES = [Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(2, 1), Fraction(3, 1)]

def _fit_q_ratio(seq, q_val, max_deg=2):
    """Check seq[n+1]/seq[n] = P(q^n)/Q(q^n) or pantograph (n+a)*seq[n+1] = lam*q^n*seq[n]."""
    M = len(seq)
    if M < 12 or any(x == 0 for x in seq):
        return None
    fit_end = min(M - 6, 14)
    q_pows = [q_val**n for n in range(M)]
    # 3a. Pure q-hypergeometric: P(q^n)/Q(q^n)
    for dp in range(0, max_deg + 1):
        for dq in range(0, max_deg + 1):
            if dp == 0 and dq == 0:
                continue
            num_cols = (dp + 1) + (dq + 1)
            if fit_end < num_cols + 1:
                continue
            rows = []
            for n in range(fit_end):
                qn = q_pows[n]
                row = [-seq[n] * (qn**k) for k in range(dp + 1)]
                row += [seq[n + 1] * (qn**k) for k in range(dq + 1)]
                rows.append(row)
            v = nullspace_vector(rows, num_cols)
            if v is None:
                continue
            P = v[:dp + 1]
            Q = v[dp + 1:]
            if all(x == 0 for x in P) or all(x == 0 for x in Q):
                continue
            ok = True
            for n in range(fit_end, M - 1):
                qn = q_pows[n]
                lhs = seq[n + 1] * sum(Q[k] * (qn**k) for k in range(dq + 1))
                rhs = seq[n] * sum(P[k] * (qn**k) for k in range(dp + 1))
                if lhs != rhs:
                    ok = False
                    break
            if ok:
                return {
                    "class": "q_hypergeometric",
                    "q": str(q_val),
                    "witness_size": dp + dq + 2,
                    "witness": f"q={q_val}: P(q^n)={[int(x) for x in P]}, Q(q^n)={[int(x) for x in Q]}",
                }
    # 3b. Mixed pantograph / Kato-McLeod ratio: (d0 + d1*n + d2*n^2) seq[n+1] = (a0 + a1*q^n + a2*q^{2n}) seq[n]
    for dn in (1, 2):
        for dq in (1, 2):
            num_cols = (dn + 1) + (dq + 1)
            rows = []
            for n in range(fit_end):
                qn = q_pows[n]
                row = [-seq[n] * (qn**k) for k in range(dq + 1)]
                row += [seq[n + 1] * Fraction(n**k, 1) for k in range(dn + 1)]
                rows.append(row)
            v = nullspace_vector(rows, num_cols)
            if v is None:
                continue
            A = v[:dq + 1]
            D = v[dq + 1:]
            if all(x == 0 for x in A[1:]) or all(x == 0 for x in D):
                continue  # must genuinely involve q^n
            ok = True
            for n in range(fit_end, M - 1):
                qn = q_pows[n]
                lhs = seq[n + 1] * sum(D[k] * Fraction(n**k, 1) for k in range(dn + 1))
                rhs = seq[n] * sum(A[k] * (qn**k) for k in range(dq + 1))
                if lhs != rhs:
                    ok = False
                    break
            if ok:
                return {
                    "class": "q_hypergeometric",
                    "q": str(q_val),
                    "witness_size": dn + dq + 2,
                    "witness": f"mixed(q={q_val}): D(n)={[int(x) for x in D]} c_{{n+1}} = A(q^n)={[int(x) for x in A]} c_n",
                }
    return None

def detect_q_hypergeometric(c):
    v = 0
    while v < len(c) and c[v] == 0:
        v += 1
    s = c[v:]
    for q_val in Q_BASES:
        res = _fit_q_ratio(s, q_val)
        if res:
            return res
    if len(s) >= 24 and all(s[2 * k + 1] == 0 for k in range(len(s) // 2)):
        even_s = [s[2 * k] for k in range((len(s) + 1) // 2)]
        for q_val in Q_BASES:
            res2 = _fit_q_ratio(even_s, q_val)
            if res2:
                res2["witness"] = "stride=2: " + res2["witness"]
                return res2
    return None

# --- 4. Algebraic GF Detector ---

def _fps_mul(a, b, N):
    out = [Fraction(0, 1)] * N
    for i in range(N):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(N - i):
            out[i + j] += ai * b[j]
    return out

def detect_algebraic_gf(c, max_df=2, max_dx=3):
    """P(x, f(x)) = sum_{i=0}^{df} sum_{j=0}^{dx} a_{ij} x^j f(x)^i == 0."""
    N = len(c)
    fit_end = min(N - 8, 20)
    # Precompute powers f^0, f^1, ..., f^{max_df}
    pows = [[Fraction(1 if k == 0 else 0, 1) for k in range(N)], list(c)]
    for i in range(2, max_df + 1):
        pows.append(_fps_mul(pows[-1], c, N))
    for df in range(2, max_df + 1):
        for dx in range(1, max_dx + 1):
            num_cols = (df + 1) * (dx + 1)
            if fit_end < num_cols + 2:
                continue
            rows = []
            for n in range(fit_end):
                row = []
                for i in range(df + 1):
                    fi = pows[i]
                    for j in range(dx + 1):
                        row.append(fi[n - j] if n >= j else Fraction(0, 1))
                rows.append(row)
            v = nullspace_vector(rows, num_cols)
            if v is None:
                continue
            # Ensure f^df term is genuinely nonzero (not just rational_gf)
            if all(v[df * (dx + 1) + j] == 0 for j in range(dx + 1)):
                continue
            ok = True
            for n in range(fit_end, N):
                val = Fraction(0, 1)
                idx = 0
                for i in range(df + 1):
                    fi = pows[i]
                    for j in range(dx + 1):
                        if n >= j and v[idx] != 0:
                            val += v[idx] * fi[n - j]
                        idx += 1
                if val != 0:
                    ok = False
                    break
            if ok:
                return {
                    "class": "algebraic_gf",
                    "deg_f": df,
                    "deg_x": dx,
                    "witness_size": df + dx + 2,
                    "witness": f"P(x,f)=0 deg_f={df}, deg_x={dx} (validated on {N - fit_end} terms)",
                }
    return None

# --- 5. Holonomic (P-recursive) Detector ---

def detect_holonomic(c, max_order=3, max_deg=3):
    """sum_{r=0}^R P_r(n) c_{n+r} = 0 with deg P_r <= max_deg."""
    N = len(c)
    for R in range(1, max_order + 1):
        for deg in range(1, max_deg + 1):
            num_cols = (R + 1) * (deg + 1)
            fit_end = min(N - R - 6, max(num_cols + 2, 18))
            if fit_end <= num_cols:
                continue
            rows = []
            for n in range(fit_end):
                row = []
                for r in range(R + 1):
                    val = c[n + r]
                    for d in range(deg + 1):
                        row.append(val * Fraction(n**d, 1))
                rows.append(row)
            v = nullspace_vector(rows, num_cols)
            if v is None:
                continue
            # Ensure leading order R is nonzero
            if all(v[R * (deg + 1) + d] == 0 for d in range(deg + 1)):
                continue
            ok = True
            for n in range(fit_end, N - R):
                tot = Fraction(0, 1)
                idx = 0
                for r in range(R + 1):
                    val = c[n + r]
                    for d in range(deg + 1):
                        if v[idx] != 0:
                            tot += v[idx] * val * Fraction(n**d, 1)
                        idx += 1
                if tot != 0:
                    ok = False
                    break
            if ok:
                return {
                    "class": "holonomic",
                    "order": R,
                    "degree": deg,
                    "witness_size": R + deg + 2,
                    "witness": f"order={R}, deg={deg} (validated on {N - R - fit_end} terms)",
                }
    return None

# --- 6. q-Holonomic Detector ---

def detect_q_holonomic(c, max_order=2, max_deg=2):
    """sum_{r=0}^R P_r(q^n) c_{n+r} = 0."""
    N = len(c)
    for q_val in Q_BASES:
        q_pows = [q_val**n for n in range(N)]
        for R in range(1, max_order + 1):
            for deg in range(1, max_deg + 1):
                num_cols = (R + 1) * (deg + 1)
                fit_end = min(N - R - 6, max(num_cols + 2, 16))
                if fit_end <= num_cols:
                    continue
                rows = []
                for n in range(fit_end):
                    qn = q_pows[n]
                    row = []
                    for r in range(R + 1):
                        val = c[n + r]
                        for d in range(deg + 1):
                            row.append(val * (qn**d))
                    rows.append(row)
                v = nullspace_vector(rows, num_cols)
                if v is None:
                    continue
                if all(v[R * (deg + 1) + d] == 0 for d in range(deg + 1)):
                    continue
                ok = True
                for n in range(fit_end, N - R):
                    qn = q_pows[n]
                    tot = Fraction(0, 1)
                    idx = 0
                    for r in range(R + 1):
                        val = c[n + r]
                        for d in range(deg + 1):
                            if v[idx] != 0:
                                tot += v[idx] * val * (qn**d)
                            idx += 1
                    if tot != 0:
                        ok = False
                        break
                if ok:
                    return {
                        "class": "q_holonomic",
                        "q": str(q_val),
                        "order": R,
                        "degree": deg,
                        "witness_size": R + deg + 2,
                        "witness": f"q={q_val}, order={R}, deg={deg} (validated on {N - R - fit_end} terms)",
                    }
    return None

# --- 7. Product Form (Euler Transform) Detector ---

def detect_product_form(c):
    """If c[0] == 1, compute exact Euler transform a_k where f(x) = prod_{k>=1} (1 - x^k)^{-a_k}."""
    if c[0] != 1:
        return None
    N = min(len(c), 24)
    # n c_n = sum_{k=1}^n d_k c_{n-k}  => d_n = n c_n - sum_{k=1}^{n-1} d_k c_{n-k}
    d = [Fraction(0, 1)] * N
    for n in range(1, N):
        d[n] = Fraction(n, 1) * c[n] - sum(d[k] * c[n - k] for k in range(1, n))
    # d_n = sum_{m|n} m a_m => n a_n = d_n - sum_{m|n, m<n} m a_m
    a = [Fraction(0, 1)] * N
    for n in range(1, N):
        s = sum(Fraction(m, 1) * a[m] for m in range(1, n) if n % m == 0)
        a[n] = (d[n] - s) / Fraction(n, 1)
    seq = a[1:]  # a_1, a_2, ..., a_{N-1}
    # Check constant or periodic (period 1..6)
    for per in range(1, 7):
        if all(seq[i] == seq[i % per] for i in range(len(seq))):
            return {
                "class": "product_form",
                "period": per,
                "witness_size": per + 1,
                "witness": f"periodic Euler exponents (period={per}): {[str(x) for x in seq[:per]]}",
            }
    # Check geometric a_k = C * r^k (wait: for (1 - (1-q)q^k x)^{-1}, Euler transform is in x, not q!)
    # Check polynomial a_k of deg 1 or 2
    diffs1 = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
    if all(x == diffs1[0] for x in diffs1):
        return {"class": "product_form", "witness_size": 3, "witness": f"linear Euler exponents a_1={seq[0]}, diff={diffs1[0]}"}
    return None

# --- 8. Known-Sequence Local Library ---

def build_known_library(N=30):
    lib = {}
    lib["exp"] = tuple(Fraction(1, factorial(n)) for n in range(N))
    lib["exp(-x)"] = tuple(Fraction((-1)**n, factorial(n)) for n in range(N))
    lib["cosh"] = tuple(Fraction(1, factorial(n)) if n % 2 == 0 else Fraction(0, 1) for n in range(N))
    lib["sinh"] = tuple(Fraction(1, factorial(n)) if n % 2 == 1 else Fraction(0, 1) for n in range(N))
    lib["cos"] = tuple(Fraction((-1)**(n // 2), factorial(n)) if n % 2 == 0 else Fraction(0, 1) for n in range(N))
    lib["sin"] = tuple(Fraction((-1)**(n // 2), factorial(n)) if n % 2 == 1 else Fraction(0, 1) for n in range(N))
    lib["geom"] = tuple(Fraction(1, 1) for _ in range(N))
    lib["ln(1+x)"] = tuple(Fraction(0, 1) if n == 0 else Fraction((-1)**(n - 1), n) for n in range(N))
    lib["-ln(1-x)"] = tuple(Fraction(0, 1) if n == 0 else Fraction(1, n) for n in range(N))
    lib["Li_2(x)"] = tuple(Fraction(0, 1) if n == 0 else Fraction(1, n**2) for n in range(N))
    lib["Li_3(x)"] = tuple(Fraction(0, 1) if n == 0 else Fraction(1, n**3) for n in range(N))
    lib["Li_4(x)"] = tuple(Fraction(0, 1) if n == 0 else Fraction(1, n**4) for n in range(N))
    lib["atan(x)"] = tuple(Fraction((-1)**(n // 2), n) if n % 2 == 1 else Fraction(0, 1) for n in range(N))
    lib["artanh(x)"] = tuple(Fraction(1, n) if n % 2 == 1 else Fraction(0, 1) for n in range(N))
    lib["Bessel_I0(2sqrt(x))"] = tuple(Fraction(1, factorial(n)**2) for n in range(N))
    lib["Catalan"] = tuple(Fraction(comb(2 * n, n), n + 1) for n in range(N))
    lib["central_binomial"] = tuple(Fraction(comb(2 * n, n), 1) for n in range(N))
    # Harmonic numbers H_n (with H_0=0)
    H = [Fraction(0, 1)]
    for n in range(1, N):
        H.append(H[-1] + Fraction(1, n))
    lib["harmonic_H_n"] = tuple(H)
    # Fibonacci
    F = [Fraction(0, 1), Fraction(1, 1)]
    while len(F) < N:
        F.append(F[-1] + F[-2])
    lib["Fibonacci"] = tuple(F)
    # Bell numbers (EGF = exp(exp(x)-1))
    B = [Fraction(1, 1)]
    for n in range(1, N):
        B.append(sum(Fraction(comb(n - 1, k), 1) * B[k] for k in range(n)))
    lib["Bell_EGF"] = tuple(B[n] / Fraction(factorial(n), 1) for n in range(N))
    # Derangements EGF = exp(-x)/(1-x)
    D_n = [Fraction(1, 1), Fraction(0, 1)]
    for n in range(2, N):
        D_n.append(Fraction(n - 1, 1) * (D_n[-1] + D_n[-2]))
    lib["derangements_EGF"] = tuple(D_n[n] / Fraction(factorial(n), 1) for n in range(N))
    # q-exponentials e_{1/2}, e_{1/3}, E_{1/2}, E_{1/3} and pantograph_{1/2}, pantograph_{1/3}
    for name, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
        eq = [Fraction(1, 1)]
        Eq = [Fraction(1, 1)]
        panto = [Fraction(1, 1)]
        for n in range(1, N):
            qn = (Fraction(1, 1) - qv**n) / (Fraction(1, 1) - qv)
            eq.append(eq[-1] / qn)
            Eq.append(Eq[-1] * (qv**(n - 1)) / qn)
            panto.append(panto[-1] * (qv**(n - 1)) / Fraction(n, 1))
        lib[f"e_{name}"] = tuple(eq)
        lib[f"E_{name}"] = tuple(Eq)
        lib[f"pantograph_{name}"] = tuple(panto)
    # Cantor & Takagi moments
    mu = cantor_moments(N)
    tau = takagi_moments(N)
    lib["cantor_ogf"] = mu
    lib["cantor_egf"] = tuple(mu[n] / Fraction(factorial(n), 1) for n in range(N))
    lib["takagi_ogf"] = tau
    lib["takagi_egf"] = tuple(tau[n] / Fraction(factorial(n), 1) for n in range(N))
    return lib

KNOWN_LIB = build_known_library(30)

def detect_known(c):
    s = tuple(c[:30])
    # Exact match or scalar multiple / x^k shift match
    for name, ref in KNOWN_LIB.items():
        if s == ref:
            return name
        # Check shifted by x^1 or x^2
        if s[0] == 0 and s[1:] == ref[:-1]:
            return f"x*{name}"
        if s[0] == 0 and s[1] == 0 and s[2:] == ref[:-2]:
            return f"x^2*{name}"
    return None

# --- Master Detector ---

def analyze_series(f: FPS, N_eval: int = 30):
    c = f.coeffs[:N_eval]
    known = detect_known(c)
    # Run detectors from simplest/strongest to most general
    for fn in (detect_polynomial, detect_rational_gf, detect_hypergeometric,
               detect_q_hypergeometric, detect_product_form, detect_algebraic_gf,
               detect_holonomic, detect_q_holonomic):
        res = fn(c)
        if res is not None:
            res["known"] = known
            return res
    return {"class": "irreducible", "witness_size": N_eval, "witness": "no structure detected up to N=" + str(N_eval), "known": known}

if __name__ == "__main__":
    from series_ops import make_atomic_ops, op_Fix
    seeds = make_seeds(36)
    ops = make_atomic_ops()
    tests = [
        ("Fix(1; J)", op_Fix(seeds["1"], ops["J"])),
        ("Fix(1; J2)", op_Fix(seeds["1"], ops["J2"])),
        ("Fix(1; Jq_1/2)", op_Fix(seeds["1"], ops["Jq_1/2"])),
        ("Fix(1; J S_1/2)", op_Fix(seeds["1"], lambda g: ops["J"](ops["S_1/2"](g)))),
        ("H(H(Mx(geom)))", ops["H"](ops["H"](ops["Mx"](seeds["geom"])))),
        ("J(log1p)", ops["J"](seeds["log1p"])),
        ("J12(geom)", ops["J12"](seeds["geom"])),
        ("cantor_ogf", seeds["cantor_ogf"]),
        ("takagi_ogf", seeds["takagi_ogf"]),
    ]
    for label, fps in tests:
        res = analyze_series(fps)
        print(f"{label:20s} -> class={res['class']:16s} | known={str(res['known']):16s} | {res['witness']}")
