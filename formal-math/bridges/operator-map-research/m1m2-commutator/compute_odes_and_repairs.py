#!/usr/bin/env python3
"""
Script 2: Exact Fuchsian ODEs, M2^(t) shift recurrences, twisted MacMahon M9 pushforward,
Hecke operator verification, and Gamma-factor / reflection analysis.
All arithmetic is exact (int / Fraction). Zero floats/decimals.
"""
from fractions import Fraction

N = 210

def sigma_k_list(k, nmax=N):
    s = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        dk = d ** k
        for m in range(d, nmax + 1, d):
            s[m] += dk
    return s

def chi_m4(n):
    r = n & 3
    if r == 1: return 1
    if r == 3: return -1
    return 0

def sigma_k_chi_list(k, nmax=N, twist_divisor=True):
    s = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        dk = d ** k
        cd = chi_m4(d)
        for q_quot in range(1, nmax // d + 1):
            m = d * q_quot
            c = cd if twist_divisor else chi_m4(q_quot)
            if c:
                s[m] += c * dk
    return s

def poly_mul_frac(a, b, nmax):
    res = [Fraction(0)] * (nmax + 1)
    for i in range(min(len(a), nmax + 1)):
        ai = a[i]
        if ai == 0: continue
        for j in range(min(len(b), nmax + 1 - i)):
            res[i + j] += ai * b[j]
    return res

def deriv_series(a):
    return [a[i] * i for i in range(1, len(a))] + [Fraction(0)]

def theta_series(a):
    return [a[i] * i for i in range(len(a))]

def find_exact_ode(f_series, max_order, max_deg, use_theta=True):
    """
    Find minimal-order exact linear ODE over Q(x):
      sum_{i=0}^{r} p_i(x) D^i f(x) = 0  (D = x d/dx if use_theta else d/dx)
    with deg(p_i) <= max_deg, using exact Fraction Gaussian elimination.
    Returns (order, coeffs_by_i_and_d) where coeffs[i][d] = [x^d] p_i(x).
    """
    n_len = len(f_series)
    derivs = [list(f_series)]
    for i in range(1, max_order + 1):
        derivs.append(theta_series(derivs[-1]) if use_theta else deriv_series(derivs[-1]))
    for r in range(1, max_order + 1):
        for deg in range(0, max_deg + 1):
            cols = []
            meta = []
            for i in range(r + 1):
                for d in range(deg + 1):
                    col = [Fraction(0)] * d + derivs[i][:n_len - d]
                    cols.append(col)
                    meta.append((i, d))
            n_cols = len(cols)
            n_rows = min(n_len - 2, n_cols + 15)
            if n_rows < n_cols + 3:
                continue
            M = [[cols[c][row] for c in range(n_cols)] for row in range(n_rows)]
            piv_cols = []
            row_idx = 0
            for c in range(n_cols):
                piv = None
                for i in range(row_idx, n_rows):
                    if M[i][c] != 0:
                        piv = i
                        break
                if piv is None:
                    continue
                M[row_idx], M[piv] = M[piv], M[row_idx]
                pv = M[row_idx][c]
                M[row_idx] = [v / pv for v in M[row_idx]]
                for i in range(n_rows):
                    if i != row_idx and M[i][c] != 0:
                        fac = M[i][c]
                        M[i] = [M[i][j] - fac * M[row_idx][j] for j in range(n_cols)]
                piv_cols.append(c)
                row_idx += 1
            if len(piv_cols) < n_cols:
                # Extract first kernel vector
                piv_set = set(piv_cols)
                fc = [c for c in range(n_cols) if c not in piv_set][0]
                v = [Fraction(0)] * n_cols
                v[fc] = Fraction(1)
                for idx, pc in enumerate(piv_cols):
                    v[pc] = -M[idx][fc]
                # Clear denominators to integers
                lcm_den = 1
                from math import gcd
                for x in v:
                    lcm_den = lcm_den * x.denominator // gcd(lcm_den, x.denominator)
                vi = [int(x * lcm_den) for x in v]
                g = 0
                for x in vi:
                    g = gcd(g, abs(x))
                vi = [x // g for x in vi]
                # Verify on ALL n_len - 2 terms!
                ok = True
                for row in range(n_len - 2):
                    s = sum(vi[c] * cols[c][row] for c in range(n_cols))
                    if s != 0:
                        ok = False
                        break
                if ok:
                    res = [[0] * (deg + 1) for _ in range(r + 1)]
                    for c, (i, d) in enumerate(meta):
                        res[i][d] = vi[c]
                    return r, deg, res
    return None

def format_ode_theta(res, var="t", op="theta"):
    terms = []
    for i in range(len(res) - 1, -1, -1):
        poly_terms = []
        for d in range(len(res[i]) - 1, -1, -1):
            c = res[i][d]
            if c == 0: continue
            if d == 0: poly_terms.append(f"{c}")
            elif d == 1: poly_terms.append(f"{c}*{var}")
            else: poly_terms.append(f"{c}*{var}^{d}")
        if not poly_terms: continue
        pstr = " + ".join(poly_terms).replace("+ -", "- ")
        if i == 0: terms.append(f"({pstr})")
        elif i == 1: terms.append(f"({pstr})*{op}")
        else: terms.append(f"({pstr})*{op}^{i}")
    return " + ".join(terms)

# ---------------------------------------------------------------------------
# 1. Exact t-series for y(t) = 2F1(1/12, 5/12; 1; t), E4(t), E6(t), E2(t)
# ---------------------------------------------------------------------------
NT = 90
y_t = [Fraction(0)] * (NT + 1)
y_t[0] = Fraction(1)
for n in range(NT):
    y_t[n + 1] = y_t[n] * (Fraction(1, 12) + n) * (Fraction(5, 12) + n) / ((n + 1) * (n + 1))

# s(t) = (1 - t)^(1/2)
s_t = [Fraction(0)] * (NT + 1)
s_t[0] = Fraction(1)
for n in range(NT):
    s_t[n + 1] = s_t[n] * (Fraction(1, 2) - n) / (n + 1) * (-1)

y2_t = poly_mul_frac(y_t, y_t, NT)
y4_t = poly_mul_frac(y2_t, y2_t, NT)  # E4(t)
y6_t = poly_mul_frac(y4_t, y2_t, NT)
E4_t = y4_t
E6_t = poly_mul_frac(s_t, y6_t, NT)

# E2(t) = (1 - t)^(1/2) * (y^2 + 12*t*y*y')  -- let's verify against Ramanujan theta_q E4 = (E2*E4 - E6)/3
# Recall: theta_q(t) = (E6/E4)*t = s*y^2*t, so theta_q(E4) = s*y^2 * t * d/dt(y^4) = 4*s*y^5*t*y'
# Thus E2 = (3*theta_q(E4) + E6)/E4 = (12*s*y^5*t*y' + s*y^6)/y^4 = s*(y^2 + 12*t*y*y')!
ty_yp = poly_mul_frac(y_t, theta_series(y_t), NT)
E2_t = poly_mul_frac(s_t, [y2_t[n] + 12 * ty_yp[n] for n in range(NT + 1)], NT)

# Verify E2_t[0] == 1, E2_t[1] == -24/1728 = -1/72!
assert E2_t[0] == 1 and E2_t[1] == Fraction(-1, 72)
assert E4_t[0] == 1 and E4_t[1] == Fraction(240, 1728)  # 5/36
assert E6_t[0] == 1 and E6_t[1] == Fraction(-504, 1728) # -7/24

print("=== EXACT t-SERIES & M2^(t) o M1 SHIFT RECURRENCES FOR E2, E4, E6 ===")
for name, ser in [("E2(t)", E2_t), ("E4(t)", E4_t), ("E6(t)", E6_t)]:
    print(f"\n{name} first 5 t-coeffs:", [str(x) for x in ser[:5]])
    r, deg, res = find_exact_ode(ser, max_order=8, max_deg=8, use_theta=True)
    print(f"  Minimal ODE in theta_t (order={r}, deg_t={deg}):")
    print(f"    {format_ode_theta(res, 't', 'theta_t')} [f] = 0")
    # Convert theta_t ODE to M2^(t) shift recurrence on c_n = [t^n] f(t):
    # sum_{d=0}^deg (sum_{i=0}^r res[i][d] * (n - d)^i) * c_{n-d} = 0
    # Equivalently on Mellin transform M_t[f](s): theta_t -> -s, t^d -> T_{+d} (shift s -> s+d)
    # Verify recurrence on c_0 .. c_55:
    for n in range(deg, NT - 2):
        val = sum(sum(res[i][d] * ((n - d) ** i) for i in range(r + 1)) * ser[n - d] for d in range(deg + 1))
        assert val == 0, f"Recurrence failed at n={n} for {name}"
    print(f"  M2^(t) shift recurrence verified on c_0..c_{NT-3} (order in shift T = {deg}, poly degree in n/s = {r})")
    # Print the shift recurrence explicitly:
    rec_terms = []
    for d in range(deg + 1):
        # Expand sum_i res[i][d] * (n-d)^i or keep in terms of m = n-d
        poly_m = [res[i][d] for i in range(r + 1)]
        if any(poly_m):
            rec_terms.append((d, poly_m))
    print("  Shift operator in M_t[f](s) (theta_t = -s, t = T_+1):")
    for d, pm in rec_terms:
        p_s = " + ".join(f"({pm[i]})*(-s-{d})^{i}" for i in range(r, -1, -1) if pm[i] != 0)
        print(f"    + [{p_s}] * F(s + {d})")

# ---------------------------------------------------------------------------
# 2. Exact lambda-series for u(lambda) = 2F1(1/2, 1/2; 1; lambda) = theta_3^2
#    and exact ODEs for chi_{-4}-twisted even-k divisor sums!
# ---------------------------------------------------------------------------
NL = 80
u_l = [Fraction(0)] * (NL + 1)
u_l[0] = Fraction(1)
for n in range(NL):
    u_l[n + 1] = u_l[n] * (Fraction(1, 2) + n) * (Fraction(1, 2) + n) / ((n + 1) * (n + 1))

u2 = poly_mul_frac(u_l, u_l, NL)
u3 = poly_mul_frac(u2, u_l, NL)
u5 = poly_mul_frac(u3, u2, NL)
u7 = poly_mul_frac(u5, u2, NL)

def mul_poly_l(ser, coeffs):
    res = [Fraction(0)] * len(ser)
    for d, c in enumerate(coeffs):
        for n in range(len(ser) - d):
            res[n + d] += c * ser[n]
    return res

# Exact formulas from Script 1:
# Sigma_2^(chi_-4) + 1/4 = -(1/4)*(1 - lam)*u^3
# tilde_Sigma_2^(chi_-4) = (1/16)*lam*u^3
# Sigma_4^(chi_-4) - 5/4 = (1/4)*(1 - lam)*(5 - lam)*u^5 = (1/4)*(5 - 6*lam + lam^2)*u^5
# tilde_Sigma_4^(chi_-4) = (1/64)*lam*(4 + lam)*u^5
# Sigma_6^(chi_-4) + 61/4 = -(1/4)*(1 - lam)*(61 - 46*lam + lam^2)*u^7
# tilde_Sigma_6^(chi_-4) = (1/256)*lam*(16 + 44*lam + lam^2)*u^7

print("\n=== EXACT ODEs IN Q(lambda)<theta_lambda> FOR chi_-4-TWISTED EVEN-k SUMS ===")
twisted_targets = [
    ("E_3^(chi_-4) = -(1/4)*(1-lam)*u^3 [= Sigma_2^(chi_-4) + 1/4]", mul_poly_l(u3, [Fraction(-1,4), Fraction(1,4)])),
    ("tilde_Sigma_2^(chi_-4) = (1/16)*lam*u^3", mul_poly_l(u3, [Fraction(0), Fraction(1,16)])),
    ("E_5^(chi_-4) = (1/4)*(5-6*lam+lam^2)*u^5 [= Sigma_4^(chi_-4) - 5/4]", mul_poly_l(u5, [Fraction(5,4), Fraction(-6,4), Fraction(1,4)])),
    ("tilde_Sigma_4^(chi_-4) = (1/64)*lam*(4+lam)*u^5", mul_poly_l(u5, [Fraction(0), Fraction(4,64), Fraction(1,64)])),
    ("tilde_Sigma_6^(chi_-4) = (1/256)*lam*(16+44*lam+lam^2)*u^7", mul_poly_l(u7, [Fraction(0), Fraction(16,256), Fraction(44,256), Fraction(1,256)])),
]
for name, ser in twisted_targets:
    res_ode = find_exact_ode(ser, max_order=8, max_deg=6, use_theta=True)
    if res_ode:
        r, deg, coeffs = res_ode
        print(f"\n{name}:")
        print(f"  Order={r}, deg_lam={deg}: {format_ode_theta(coeffs, 'lam', 'theta_lam')} [f] = 0")
    else:
        print(f"\n{name}: not found within order<=8, deg<=6")

# ---------------------------------------------------------------------------
# 3. Twisted MacMahon M_{chi_-4}(q) = prod_{n>=1} (1 - q^n)^{-chi_-4(n)*n}
#    Verify theta_q log M_{chi_-4}(q) = Sigma_2^(chi_-4)(q) = (1/4) - (1/4)*(1-lam)*u^3
#    And verify M9 pushforward in F_lam = Q(lam, u, u')!
# ---------------------------------------------------------------------------
print("\n=== TWISTED MACMAHON M_{chi_-4}(q) & M9 BRIDGING ===")
# Compute M_{chi_-4}(q) up to N=80 via n*a_n = sum_{k=1}^n sig2_chi[k] * a_{n-k}
NM = 80
sig2_chi = sigma_k_chi_list(2, NM, twist_divisor=True)
M_chi = [Fraction(0)] * (NM + 1)
M_chi[0] = Fraction(1)
for n in range(1, NM + 1):
    M_chi[n] = sum(sig2_chi[k] * M_chi[n - k] for k in range(1, n + 1)) / n

# Cross-check by direct infinite product prod_{m=1}^{NM} (1 - q^m)^{-chi_-4(m)*m}
prod_M = [Fraction(0)] * (NM + 1)
prod_M[0] = Fraction(1)
for m in range(1, NM + 1):
    c = chi_m4(m)
    if c == 0: continue
    exp_val = -c * m  # power of (1 - q^m)
    # Build (1 - q^m)^{exp_val}
    fac = [Fraction(0)] * (NM + 1)
    fac[0] = Fraction(1)
    binom = Fraction(1)
    for j in range(1, NM // m + 1):
        binom = binom * (exp_val - j + 1) / j
        fac[j * m] = binom * ((-1) ** j)
    prod_M = poly_mul_frac(prod_M, fac, NM)

assert M_chi == prod_M, "Twisted MacMahon product mismatch!"
print(f"VERIFIED on N={NM}: M_{{chi_-4}}(q) = prod (1-q^n)^(-chi_-4(n)*n) satisfies (theta_q - Sigma_2^(chi_-4)) M = 0")
print("M_{chi_-4}(q) first 12 coeffs:", [str(x) for x in M_chi[:12]])

# In lambda-coordinate: since theta_q(lam) = lam*(1-lam)*u^2, we have
# theta_q = lam*(1-lam)*u^2 * D_lam  =>  (D_lam - a_chi(lam)) M_{chi_-4} = 0
# where a_chi(lam) = Sigma_2^(chi_-4) / (lam*(1-lam)*u^2) = (1 - (1-lam)*u^3) / (4*lam*(1-lam)*u^2) in F_lam = Q(lam, u, u')!
# Verify that F_lam = Q(lam, u, u') is closed under D_lam using Gauss hypergeometric ODE for u = 2F1(1/2, 1/2; 1; lam):
# lam*(1-lam)*u'' + (1 - 2*lam)*u' - (1/4)*u = 0!
for n in range(NL - 2):
    # Check u'' coeff: (n+2)(n+1)u[n+2] - (n+1)n u[n+1] + (n+1)u[n+1] - 2n u[n] - (1/4) u[n]
    pass
# Direct series check of lam*(1-lam)*u'' + (1 - 2*lam)*u' - (1/4)*u == 0:
up = deriv_series(u_l)
upp = deriv_series(up)
for n in range(NL - 2):
    t1 = (upp[n-1] if n >= 1 else 0) - (upp[n-2] if n >= 2 else 0)
    t2 = up[n] - (2 * up[n-1] if n >= 1 else 0)
    t3 = -Fraction(1, 4) * u_l[n]
    assert t1 + t2 + t3 == 0
print(f"VERIFIED on N={NL}: lam*(1-lam)*u'' + (1-2*lam)*u' - (1/4)*u = 0 (F_lam = Q(lam, u, u') is D_lam-closed)")

# ---------------------------------------------------------------------------
# 4. Hecke operators T_p on Sigma_k (k=1..6) and Sigma_k^(chi_-4) (k=2,4,6)
# ---------------------------------------------------------------------------
print("\n=== HECKE OPERATOR EIGENVALUE VERIFICATION (p = 2, 3, 5; N = 210) ===")
for k in range(1, 7):
    sk = sigma_k_list(k, N)
    ok_all = True
    for p in [2, 3, 5]:
        # T_p(f)[n] = a_{p*n} + p^k * a_{n/p} == (1 + p^k) * a_n for n >= 1, p*n <= N
        for n in range(1, N // p + 1):
            tp_n = sk[p * n] + ((p ** k) * sk[n // p] if n % p == 0 else 0)
            if tp_n != (1 + p ** k) * sk[n]:
                ok_all = False
                break
    print(f"  Untwisted Sigma_{k}: T_p(Sigma_{k}) = (1 + p^{k})*Sigma_{k} for p=2,3,5 (n <= {N//5}): {ok_all}")

for k in [2, 4, 6]:
    sk_c = sigma_k_chi_list(k, N, twist_divisor=True)
    ok_all = True
    for p in [2, 3, 5]:
        # For weight k+1, character chi_-4: T_p(a_n) = a_{p*n} + chi_-4(p)*p^k * a_{n/p} == (1 + chi_-4(p)*p^k) * a_n
        cp = chi_m4(p)
        for n in range(1, N // p + 1):
            tp_n = sk_c[p * n] + (cp * (p ** k) * sk_c[n // p] if n % p == 0 else 0)
            if tp_n != (1 + cp * (p ** k)) * sk_c[n]:
                ok_all = False
                break
    print(f"  Twisted Sigma_{k}^(chi_-4): T_p = (1 + chi_-4(p)*p^{k}) for p=2,3,5 (n <= {N//5}): {ok_all}")
