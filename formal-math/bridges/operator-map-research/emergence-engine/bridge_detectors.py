#!/usr/bin/env python3
"""Higher-level exact Fraction detectors and transform bridges for closing emergence-map gaps:
1. Mixed (n, q^n) holonomic (targets G2: J + Jq, H + Jq, J_frac + Jq)
2. Multi-basic (n, 2^{-n}, 3^{-n}) (targets G3: Jq_1/3 o Jq_1/2, mixed S_a)
3. Dilation functional equations (with polynomial + exponential basis) & Mahler equations (targets G1)
4. Binomial convolution / full-history recurrences (targets G1: Cantor/Takagi OGF)
5. Transform bridges (OGF<->EGF, D, theta, D_q, Gamma-unweight, binomial, q-Borel, Hadamard, Euler)
"""
from fractions import Fraction
from math import comb, factorial
from series_ops import FPS, make_seeds, make_atomic_ops, op_Fix, fps_add
from detectors import nullspace_vector, analyze_series, Q_BASES

_MOD_P = 1000000007

def _has_modp_nullspace(rows, num_cols):
    """Exact sound pre-filter: returns False only when M provably has full column rank over Q."""
    p = _MOD_P
    m = len(rows)
    if m < num_cols:
        return True
    M = []
    for r in rows:
        mr = []
        for x in r:
            d = x.denominator % p
            if d == 0:
                return True  # p divides denominator -> fall back to exact Q
            mr.append((x.numerator % p) * pow(d, p - 2, p) % p)
        M.append(mr)
    r_idx = 0
    for c in range(num_cols):
        if r_idx >= m:
            return True
        piv = -1
        for i in range(r_idx, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return True  # free column -> potential nullspace!
        if piv != r_idx:
            M[r_idx], M[piv] = M[piv], M[r_idx]
        inv_pv = pow(M[r_idx][c], p - 2, p)
        row_p = M[r_idx]
        for i in range(r_idx + 1, m):
            if M[i][c] != 0:
                fac = (M[i][c] * inv_pv) % p
                row_i = M[i]
                for j in range(c + 1, num_cols):
                    row_i[j] = (row_i[j] - fac * row_p[j]) % p
                row_i[c] = 0
        r_idx += 1
    return False  # provably full column rank mod p => provably full column rank over Q!

def fast_nullspace(rows, num_cols):
    if not _has_modp_nullspace(rows, num_cols):
        return None
    return nullspace_vector(rows, num_cols)


# --- 1. Mixed (n, q^n) Holonomic Detector (G2) ---

def detect_mixed_nq_holonomic(c, max_order=2):
    """sum_{r=0}^R P_r(n, q^n) c_{n+r} = 0 with small bidegree (dn, dq)."""
    N = len(c)
    # Strip leading zeros so ratio/recurrence isn't confused by initial zeros
    v0 = 0
    while v0 < N and c[v0] == 0:
        v0 += 1
    s = c[v0:]
    M = len(s)
    if M < 18:
        return None

    # Candidate specs: (R, dn, dq) ordered by simplicity
    specs = [(1, 1, 1), (1, 2, 1), (1, 1, 2), (2, 1, 1), (2, 1, 2)]
    for q_val in Q_BASES:
        q_pows = [q_val**n for n in range(M)]
        for R, dn, dq in specs:
            monoms = [(i, j) for i in range(dn + 1) for j in range(dq + 1)]
            k_mon = len(monoms)
            num_cols = (R + 1) * k_mon
            fit_end = min(M - R - 6, num_cols + 3)
            if fit_end <= num_cols:
                continue
            rows = []
            for n in range(fit_end):
                qn = q_pows[n]
                n_pows = [Fraction(n**i, 1) for i in range(dn + 1)]
                q_d = [qn**j for j in range(dq + 1)]
                row = []
                for r in range(R + 1):
                    val = s[n + r]
                    for i, j in monoms:
                        row.append(val * n_pows[i] * q_d[j])
                rows.append(row)
            v = fast_nullspace(rows, num_cols)
            if v is None:
                continue
            # Require leading order R nonzero AND genuine dependence on both n and q^n
            lead = v[R * k_mon:]
            if all(x == 0 for x in lead):
                continue
            has_n = any(v[r * k_mon + idx] != 0 for r in range(R + 1) for idx, (i, j) in enumerate(monoms) if i > 0)
            has_q = any(v[r * k_mon + idx] != 0 for r in range(R + 1) for idx, (i, j) in enumerate(monoms) if j > 0)
            if not (has_n and has_q):
                continue
            # Validate on ALL held-out terms [fit_end, M - R)
            ok = True
            for n in range(fit_end, M - R):
                qn = q_pows[n]
                n_pows = [Fraction(n**i, 1) for i in range(dn + 1)]
                q_d = [qn**j for j in range(dq + 1)]
                tot = Fraction(0, 1)
                col = 0
                for r in range(R + 1):
                    val = s[n + r]
                    for i, j in monoms:
                        if v[col] != 0:
                            tot += v[col] * val * n_pows[i] * q_d[j]
                        col += 1
                if tot != 0:
                    ok = False
                    break
            if ok:
                return {
                    "class": "mixed_nq_holonomic",
                    "q": str(q_val),
                    "order": R,
                    "bidegree": [dn, dq],
                    "witness_size": R + dn + dq + 2,
                    "witness": f"mixed(n, q^n) q={q_val}, order={R}, bideg=({dn},{dq}) (validated on {M - R - fit_end} terms)",
                }
    return None

# --- 2. Multi-Basic Detector: polynomial in (n, 2^{-n}, 3^{-n}) (G3) ---

def detect_multi_basic(c):
    """sum_{r=0}^R P_r(n, 2^{-n}, 3^{-n}) c_{n+r} = 0."""
    N = len(c)
    v0 = 0
    while v0 < N and c[v0] == 0:
        v0 += 1
    s = c[v0:]
    M = len(s)
    if M < 18:
        return None
    p2 = [Fraction(1, 2)**n for n in range(M)]
    p3 = [Fraction(1, 3)**n for n in range(M)]

    # Basis A: pure multi-basic (1, 2^{-n}, 3^{-n}, 6^{-n}), R=1 (8 cols) and R=2 (12 cols)
    # Basis B: mixed (1, n, 2^{-n}, 3^{-n}, n*2^{-n}, n*3^{-n}, 6^{-n}, n*6^{-n}), R=1 (16 cols)
    configs = [
        ("pure_2_3", 1, lambda n: [Fraction(1, 1), p2[n], p3[n], p2[n] * p3[n]]),
        ("pure_2_3", 2, lambda n: [Fraction(1, 1), p2[n], p3[n], p2[n] * p3[n]]),
        ("mixed_n_2_3", 1, lambda n: [Fraction(1, 1), Fraction(n, 1), p2[n], p3[n],
                                      Fraction(n, 1) * p2[n], Fraction(n, 1) * p3[n],
                                      p2[n] * p3[n], Fraction(n, 1) * p2[n] * p3[n]]),
    ]
    for label, R, basis_fn in configs:
        k_b = len(basis_fn(0))
        num_cols = (R + 1) * k_b
        fit_end = min(M - R - 6, num_cols + 3)
        if fit_end <= num_cols:
            continue
        rows = []
        for n in range(fit_end):
            b = basis_fn(n)
            row = []
            for r in range(R + 1):
                val = s[n + r]
                row.extend(val * bk for bk in b)
            rows.append(row)
        v = fast_nullspace(rows, num_cols)
        if v is None:
            continue
        if all(x == 0 for x in v[R * k_b:]):
            continue
        ok = True
        for n in range(fit_end, M - R):
            b = basis_fn(n)
            tot = Fraction(0, 1)
            col = 0
            for r in range(R + 1):
                val = s[n + r]
                for bk in b:
                    if v[col] != 0:
                        tot += v[col] * val * bk
                    col += 1
            if tot != 0:
                ok = False
                break
        if ok:
            return {
                "class": "multi_basic",
                "basis": label,
                "order": R,
                "witness_size": R + k_b,
                "witness": f"multi_basic({label}, order={R}) (validated on {M - R - fit_end} terms)",
            }
    return None

# --- 3. Dilation Functional Equation & Mahler Detectors (G1) ---

def _exp_series(rate: Fraction, N: int):
    out = [Fraction(1, 1)]
    for n in range(1, N):
        out.append(out[-1] * rate / Fraction(n, 1))
    return out

def _mul_series(a, b, N):
    out = [Fraction(0, 1)] * N
    for i in range(N):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(N - i):
            out[i + j] += ai * b[j]
    return out

def _shift_x(a, k, N):
    if k == 0:
        return list(a[:N])
    return [Fraction(0, 1)] * k + list(a[:N - k])

def _dilate(a, q: Fraction, N):
    out = []
    qp = Fraction(1, 1)
    for n in range(N):
        out.append(a[n] * qp)
        qp *= q
    return out

# Precompute exponential basis cache
_EXP_CACHE = {}
def get_exp(rate: Fraction, N: int):
    key = (rate, N)
    if key not in _EXP_CACHE:
        _EXP_CACHE[key] = _exp_series(rate, N)
    return _EXP_CACHE[key]

def detect_dilation_feq(c):
    """Test dilation functional equations:
    (a) Polynomial: sum_{j=0}^J P_j(x) f(q^j x) = B(x)
    (b) Exp-weighted (EGF): P_0(x) f(x) + (P_1(x) + Q_1(x) e^{rx}) f(qx) = B_0(x) + B_1(x) e^{rx} + B_2(x) e^{2rx}
    """
    N = len(c)
    fit_end = min(N - 8, 20)

    # (a) Pure polynomial dilation FEq (J=1, deg<=2)
    for q_val in (Fraction(1, 2), Fraction(1, 3)):
        fq = _dilate(c, q_val, N)
        # Basis columns: f, xf, x^2f, fq, x fq, x^2 fq, 1, x, x^2 (9 cols)
        cols = [
            list(c[:N]), _shift_x(c, 1, N), _shift_x(c, 2, N),
            fq, _shift_x(fq, 1, N), _shift_x(fq, 2, N),
            [Fraction(1 if n == 0 else 0, 1) for n in range(N)],
            [Fraction(1 if n == 1 else 0, 1) for n in range(N)],
            [Fraction(1 if n == 2 else 0, 1) for n in range(N)],
        ]
        rows = [[col[n] for col in cols] for n in range(fit_end)]
        v = fast_nullspace(rows, len(cols))
        if v is not None and any(x != 0 for x in v[:3]) and any(x != 0 for x in v[3:6]):
            if all(sum(v[j] * cols[j][n] for j in range(len(cols))) == 0 for n in range(fit_end, N)):
                return {
                    "class": "dilation_feq",
                    "q": str(q_val),
                    "witness_size": 5,
                    "witness": f"poly dilation FEq q={q_val} (validated on {N - fit_end} terms)",
                }

    # (b) Exp-weighted dilation FEq (for Cantor/Takagi EGFs and their S_a / Mx / J derivatives!)
    # Match (q, r) pairs: Cantor has q=1/3, r=2*a/3; Takagi has q=1/2, r=a/2
    qr_candidates = [
        (Fraction(1, 3), Fraction(2, 3)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(4, 3)),
        (Fraction(1, 3), Fraction(2, 1)),
        (Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1, 3), Fraction(2, 9)),
        (Fraction(1, 3), Fraction(4, 9)),
        (Fraction(1, 2), Fraction(1, 1)),
        (Fraction(1, 2), Fraction(3, 2)),
        (Fraction(1, 2), Fraction(1, 4)),
        (Fraction(1, 2), Fraction(1, 6)),
    ]
    for q_val, rate in qr_candidates:
        fq = _dilate(c, q_val, N)
        er = get_exp(rate, N)
        e2r = get_exp(2 * rate, N)
        er_fq = _mul_series(er, fq, N)
        # Try homogeneous first (deg<=2): f, xf, x^2f, fq, x fq, x^2 fq, e^{rx}fq, x e^{rx}fq, x^2 e^{rx}fq (9 cols)
        cols_h = [
            list(c[:N]), _shift_x(c, 1, N), _shift_x(c, 2, N),
            fq, _shift_x(fq, 1, N), _shift_x(fq, 2, N),
            er_fq, _shift_x(er_fq, 1, N), _shift_x(er_fq, 2, N),
        ]
        rows_h = [[col[n] for col in cols_h] for n in range(fit_end)]
        vh = fast_nullspace(rows_h, len(cols_h))
        if vh is not None and any(x != 0 for x in vh[:3]) and any(x != 0 for x in vh[6:9]):
            if all(sum(vh[j] * cols_h[j][n] for j in range(len(cols_h))) == 0 for n in range(fit_end, N)):
                return {
                    "class": "dilation_feq",
                    "q": str(q_val),
                    "rate": str(rate),
                    "witness_size": 5,
                    "witness": f"homog exp-dilation FEq q={q_val}, e^({rate}x) (validated on {N - fit_end} terms)",
                }
        # Try inhomogeneous (Takagi-type): x^k f, x^k fq, x^k e^{rx} fq for k=0..2 + 1, x, e^{rx}, e^{2rx} (13 cols)
        cols_i = cols_h + [
            [Fraction(1 if n == 0 else 0, 1) for n in range(N)],
            [Fraction(1 if n == 1 else 0, 1) for n in range(N)],
            er,
            e2r,
        ]
        rows_i = [[col[n] for col in cols_i] for n in range(fit_end)]
        vi = fast_nullspace(rows_i, len(cols_i))
        if vi is not None and any(x != 0 for x in vi[:3]) and any(x != 0 for x in vi[6:9]):
            if all(sum(vi[j] * cols_i[j][n] for j in range(len(cols_i))) == 0 for n in range(fit_end, N)):
                return {
                    "class": "dilation_feq",
                    "q": str(q_val),
                    "rate": str(rate),
                    "witness_size": 6,
                    "witness": f"inhomog exp-dilation FEq q={q_val}, e^({rate}x) (validated on {N - fit_end} terms)",
                }
    return None

def detect_mahler(c):
    """Mahler-type functional equation: A_0(x) f(x) + A_1(x) f(x^k) = B(x) for k in {2, 3}, deg <= 2."""
    N = len(c)
    fit_end = min(N - 8, 20)
    for k in (2, 3):
        fk = [c[n // k] if n % k == 0 else Fraction(0, 1) for n in range(N)]
        cols = [
            list(c[:N]), _shift_x(c, 1, N), _shift_x(c, 2, N),
            fk, _shift_x(fk, 1, N), _shift_x(fk, 2, N),
            [Fraction(1 if n == 0 else 0, 1) for n in range(N)],
            [Fraction(1 if n == 1 else 0, 1) for n in range(N)],
            [Fraction(1 if n == 2 else 0, 1) for n in range(N)],
        ]
        rows = [[col[n] for col in cols] for n in range(fit_end)]
        v = fast_nullspace(rows, len(cols))
        if v is not None and any(x != 0 for x in v[:3]) and any(x != 0 for x in v[3:6]):
            if all(sum(v[j] * cols[j][n] for j in range(len(cols))) == 0 for n in range(fit_end, N)):
                return {
                    "class": "mahler_feq",
                    "k": k,
                    "witness_size": 5,
                    "witness": f"Mahler FEq f(x^{k}) (validated on {N - fit_end} terms)",
                }
    return None

# --- 4. Binomial Convolution / Full-History Recurrence Detector (G1) ---

def _binom_conv(c, w: Fraction, N: int):
    """(B_w c)_n = sum_{j=0}^n binom(n, j) w^{n-j} c_j."""
    out = []
    for n in range(N):
        tot = Fraction(0, 1)
        w_pow = Fraction(1, 1)
        for k in range(n + 1):
            j = n - k
            if c[j] != 0:
                tot += Fraction(comb(n, j), 1) * w_pow * c[j]
            w_pow *= w
        out.append(tot)
    return out

def detect_binomial_conv(c):
    """Full-history binomial convolution recurrence:
    (a0 + a1*r^n) c_n + (b0 + b1*r^n) (B_w c)_n = forcing(n)
    where r in {2, 3, 1/2, 1/3} and w in {1, 2, -1, 1/2, 2/3, 4/3, 1/3}."""
    N = len(c)
    fit_end = min(N - 8, 18)
    for r_val in (Fraction(3, 1), Fraction(2, 1)):
        rn = [r_val**n for n in range(N)]
        for w_val in (Fraction(2, 1), Fraction(1, 1), Fraction(4, 1), Fraction(2, 3), Fraction(1, 2), Fraction(4, 3), Fraction(6, 1)):
            bc = _binom_conv(c, w_val, N)
            # Homogeneous: a0 c_n + a1 r^n c_n + b0 bc_n + b1 r^n bc_n = 0 (4 cols)
            cols = [
                list(c[:N]),
                [rn[n] * c[n] for n in range(N)],
                bc,
                [rn[n] * bc[n] for n in range(N)],
            ]
            rows = [[col[n] for col in cols] for n in range(1, fit_end)]
            v = fast_nullspace(rows, 4)
            if v is not None and (v[0] != 0 or v[1] != 0) and (v[2] != 0 or v[3] != 0):
                if all(sum(v[j] * cols[j][n] for j in range(4)) == 0 for n in range(fit_end, N)):
                    return {
                        "class": "binomial_convolution",
                        "r": str(r_val),
                        "w": str(w_val),
                        "witness_size": 4,
                        "witness": f"({v[0]} + {v[1]}*{r_val}^n) c_n + ({v[2]} + {v[3]}*{r_val}^n) (B_{w_val} c)_n = 0",
                    }
            # Inhomogeneous with rational forcing (Takagi-type): multiply by (n+1)(n+2):
            # (n+1)(n+2) * [a0 c_n + a1 r^n c_n + b0 bc_n] = d0 + d1 r^n + d2 n + d3 n r^n (7 cols)
            poly_fac = [Fraction((n + 1) * (n + 2), 1) for n in range(N)]
            cols2 = [
                [poly_fac[n] * c[n] for n in range(N)],
                [poly_fac[n] * rn[n] * c[n] for n in range(N)],
                [poly_fac[n] * bc[n] for n in range(N)],
                [Fraction(1, 1) for _ in range(N)],
                rn,
                [Fraction(n, 1) for n in range(N)],
                [Fraction(n, 1) * rn[n] for n in range(N)],
            ]
            rows2 = [[col[n] for col in cols2] for n in range(1, fit_end)]
            v2 = fast_nullspace(rows2, len(cols2))
            if v2 is not None and (v2[0] != 0 or v2[1] != 0) and v2[2] != 0:
                if all(sum(v2[j] * cols2[j][n] for j in range(len(cols2))) == 0 for n in range(fit_end, N)):
                    return {
                        "class": "binomial_convolution",
                        "r": str(r_val),
                        "w": str(w_val),
                        "witness_size": 6,
                        "witness": f"inhomog binomial conv r={r_val}, w={w_val} (validated on {N - fit_end} terms)",
                    }
    return None

# --- Master Direct Higher-Level Detector ---

def analyze_higher(f: FPS, N_eval: int = 30):
    c = f.coeffs[:N_eval]
    for fn in (detect_mixed_nq_holonomic, detect_multi_basic, detect_dilation_feq, detect_binomial_conv, detect_mahler):
        res = fn(c)
        if res is not None:
            return res
    return None

# --- 5. Transform Bridges ---

def _q_fact(n: int, q: Fraction) -> Fraction:
    res = Fraction(1, 1)
    for j in range(1, n + 1):
        res *= (Fraction(1, 1) - q**j) / (Fraction(1, 1) - q)
    return res

def _gamma_unweight(c, beta: Fraction):
    """Undo fractional integral normalization: multiply c_n by (beta+1)_n / n!."""
    out = []
    ratio = Fraction(1, 1)
    for n, val in enumerate(c):
        if n > 0:
            ratio = ratio * (beta + n) / Fraction(n, 1)
        out.append(val * ratio)
    return tuple(out)

def get_transforms(f: FPS, N_eval: int = 30):
    """Yield (transform_name, transformed_FPS) pairs."""
    c = f.coeffs[:N_eval]
    N = len(c)
    # 1. OGF <-> EGF (Borel / Laplace)
    yield ("OGF_to_EGF(Borel)", FPS(tuple(c[n] / Fraction(factorial(n), 1) for n in range(N))))
    yield ("EGF_to_OGF(Laplace)", FPS(tuple(c[n] * Fraction(factorial(n), 1) for n in range(N))))
    # 2. Undo single operators: D, D^2, theta, Dq_1/2, Dq_1/3
    yield ("D(deriv)", FPS(tuple(c[n + 1] * Fraction(n + 1, 1) for n in range(N - 1)) + (Fraction(0, 1),)))
    yield ("theta(xD)", FPS(tuple(c[n] * Fraction(n, 1) for n in range(N))))
    for q_str, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
        dq_c = [c[n + 1] * (Fraction(1, 1) - qv**(n + 1)) / (Fraction(1, 1) - qv) for n in range(N - 1)] + [Fraction(0, 1)]
        yield (f"Dq_{q_str}", FPS(tuple(dq_c)))
    # 3. Gamma-ratio unweight when beta > 0 (undoing J12 / J13)
    if f.beta != 0:
        yield (f"Gamma_unweight(beta={f.beta})", FPS(_gamma_unweight(c, f.beta)))
    # 4. Hadamard products with (1 - q^{n+1}) and (n+1)
    yield ("Hadamard*(n+1)", FPS(tuple(c[n] * Fraction(n + 1, 1) for n in range(N))))
    yield ("Hadamard*(1-2^{-(n+1)})", FPS(tuple(c[n] * (Fraction(1, 1) - Fraction(1, 2)**(n + 1)) for n in range(N))))
    yield ("Hadamard*(1-3^{-(n+1)})", FPS(tuple(c[n] * (Fraction(1, 1) - Fraction(1, 3)**(n + 1)) for n in range(N))))
    # 5. Binomial & inverse binomial transforms
    yield ("binomial", FPS(tuple(_binom_conv(c, Fraction(1, 1), N))))
    yield ("inv_binomial", FPS(tuple(_binom_conv(c, Fraction(-1, 1), N))))
    # 6. q-Borel transforms (divide by [n]_q! or q^{n(n-1)/2})
    for q_str, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
        yield (f"qBorel_fact_{q_str}", FPS(tuple(c[n] / _q_fact(n, qv) for n in range(N))))
        yield (f"qBorel_quad_{q_str}", FPS(tuple(c[n] / (qv**(n * (n - 1) // 2)) for n in range(N))))

def analyze_with_bridges(f: FPS, N_eval: int = 30):
    """Try direct higher-level detectors first; if still open, try transform bridges."""
    direct = analyze_higher(f, N_eval)
    if direct is not None:
        return {"bridge_type": "direct", "transform": None, **direct}
    for tname, tfps in get_transforms(f, N_eval):
        # Check if transformed series has a valid length (D and Dq lose 1 trailing term)
        t_eval = N_eval - 1 if tname.startswith(("D(", "Dq_")) else N_eval
        # First check old detectors (cheaper & stronger if it collapses to hypergeom/holonomic!)
        old = analyze_series(tfps, t_eval)
        if old["class"] != "irreducible":
            return {
                "bridge_type": "transform",
                "transform": tname,
                "class": old["class"],
                "witness_size": old["witness_size"] + 1,
                "witness": f"{tname} -> {old['class']}: {old['witness']}",
            }
        # Then check new higher-level detectors on transformed series
        hi = analyze_higher(tfps, t_eval)
        if hi is not None:
            return {
                "bridge_type": "transform",
                "transform": tname,
                "class": hi["class"],
                "witness_size": hi["witness_size"] + 1,
                "witness": f"{tname} -> {hi['class']}: {hi['witness']}",
            }
    return {"bridge_type": "open", "transform": None, "class": "still_irreducible", "witness_size": N_eval, "witness": "open after all bridges"}

if __name__ == "__main__":
    seeds = make_seeds(36)
    ops = make_atomic_ops()
    tests = [
        ("cantor_ogf (G1)", seeds["cantor_ogf"]),
        ("cantor_egf (G1)", seeds["cantor_egf"]),
        ("takagi_ogf (G1)", seeds["takagi_ogf"]),
        ("takagi_egf (G1)", seeds["takagi_egf"]),
        ("J(cantor_egf) (G1)", ops["J"](seeds["cantor_egf"])),
        ("Jq_1/2(log1p) (G2)", ops["Jq_1/2"](seeds["log1p"])),
        ("J(Jq_1/2(geom)) (G2)", ops["J"](ops["Jq_1/2"](seeds["geom"]))),
        ("Fix(1; J+Jq_1/2) (G2)", op_Fix(seeds["1"], lambda g: fps_add(ops["J"](g), ops["Jq_1/2"](g)))),
        ("Fix(Fix(1;J);Jq_1/2) (G2)", op_Fix(op_Fix(seeds["1"], ops["J"]), ops["Jq_1/2"])),
        ("Jq_1/3(Jq_1/2(geom)) (G3)", ops["Jq_1/3"](ops["Jq_1/2"](seeds["geom"]))),
    ]
    for label, fps in tests:
        res = analyze_with_bridges(fps, 30)
        print(f"{label:28s} -> [{res['bridge_type']:9s}] {res['class']:22s} | {res['witness']}")
