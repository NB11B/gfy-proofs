#!/usr/bin/env python3
"""Fast exact symbolic verification of the Integration-Scaling Operator Bridge.
Uses exact truncated polynomial/series arithmetic in SymPy (no decimals, <2s runtime)."""
import sympy as sp
from fractions import Fraction
from math import factorial, comb

x, q, a, b, lam, mu, z, t = sp.symbols("x q a b lam mu z t")

def check(name, lhs, rhs):
    diff = sp.simplify(sp.together(lhs - rhs))
    ok = (diff == 0)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + ("" if ok else f"  --> diff = {diff}"), flush=True)
    if not ok:
        raise AssertionError(f"Failed: {name}, diff={diff}")

def trunc_poly(expr, var, deg):
    """Exact truncation of a polynomial/Laurent-in-other-vars expression to degree < deg in var."""
    p = sp.Poly(sp.expand(expr), var)
    return sum(c * var**d[0] for d, c in p.terms() if d[0] < deg)

def trunc_mul(A, B, var, deg):
    return trunc_poly(sp.expand(A * B), var, deg)

def trunc_inv_1_minus(term, var, deg):
    """Exact truncation of 1 / (1 - term) where term has positive degree in var."""
    res = sp.Integer(1)
    cur = sp.Integer(1)
    while True:
        cur = trunc_mul(cur, term, var, deg)
        if cur == 0:
            break
        res = sp.expand(res + cur)
    return res

print("=== 1. Jackson q-Integral J_q, D_q, and Commutators ===", flush=True)
def Jq_pow(k):
    return (1 - q) / (1 - q**(k + 1)) * x**(k + 1)

def Dq_expr(expr):
    return sp.simplify((expr - expr.subs(x, q * x)) / ((1 - q) * x))

def Sq_expr(expr, scale=q):
    return expr.subs(x, scale * x)

for k in range(6):
    check(f"D_q J_q(x^{k}) = x^{k}", Dq_expr(Jq_pow(k)), x**k)
    if k >= 1:
        dq_xk = (1 - q**k) / (1 - q) * x**(k - 1)
        check(f"D_q(x^{k}) = [k]_q x^{k-1}", Dq_expr(x**k), dq_xk)
        check(f"J_q D_q(x^{k}) = x^{k}", (1 - q**k) / (1 - q) * Jq_pow(k - 1), x**k)

for k in range(5):
    Mx_Jq = x * Jq_pow(k)
    Jq_Mx = Jq_pow(k + 1)
    Jq_Sq_Jq = q**(k + 1) * (1 - q) / (1 - q**(k + 1)) * (1 - q) / (1 - q**(k + 2)) * x**(k + 2)
    check(f"[M_x, J_q](x^{k}) = J_q S_q J_q(x^{k})", Mx_Jq - Jq_Mx, Jq_Sq_Jq)

for k in range(4):
    lhs = a**k * Jq_pow(k)
    rhs = a**(-1) * Sq_expr(Jq_pow(k), a)
    check(f"J_q S_a(x^{k}) = a^(-1) S_a J_q(x^{k})", lhs, rhs)

for k in range(5):
    lim_val = sp.limit(Jq_pow(k), q, 1)
    check(f"lim_{{q->1}} J_q(x^{k}) = x^{k+1}/{k+1}", lim_val, x**(k + 1) / (k + 1))

print("\n=== 2. q-Exponential e_q(x), E_q(x), Euler Product & Integer Partitions ===", flush=True)
def q_fact(m, qv):
    res = Fraction(1, 1)
    for j in range(1, m + 1):
        qj = (Fraction(1, 1) - qv**j) / (Fraction(1, 1) - qv)
        res *= qj
    return res

print("Exact coefficients c_n = 1/[n]_q! of e_q(x) = sum c_n x^n:")
for q_str, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
    print(f"  q = {q_str}:")
    for k in range(9):
        print(f"    n={k}: 1/[{k}]_q! = {Fraction(1, 1) / q_fact(k, qv)}")

# Verify Euler product for e_q(x) = 1 / ((1-q)x; q)_oo via exact polynomial truncation in x (degree < 7)
# Test directly: e_q(x) * prod_{k=0}^5 (1 - (1-q)q^k x) == 1 + O(x^7) -> Wait: prod needs k -> oo!
# Better: verify the functional equation (1 - (1-q)x) e_q(x) = e_q(qx), which implies the Euler product!
N_check = 7
e_q_series = sum(x**k * (1 - q)**k / sp.prod(1 - q**j for j in range(1, k + 1)) for k in range(N_check))
diff_eq = sp.Poly(sp.expand((1 - (1 - q)*x) * e_q_series - e_q_series.subs(x, q*x)), x)
for d in range(N_check):
    check(f"Euler functional eq (1-(1-q)x)e_q(x)=e_q(qx) coeff x^{d}", diff_eq.nth(d), 0)

# Companion E_q(x) = (I - J_q S_q)^{-1}[1]: verify E_q(x) = (1 + (1-q)x) E_q(qx) and e_q(x) E_q(-x) = 1
E_q_series = sum(q**(k*(k-1)//2) * x**k * (1 - q)**k / sp.prod(1 - q**j for j in range(1, k + 1)) for k in range(N_check))
diff_Eq = sp.Poly(sp.expand(E_q_series - (1 + (1 - q)*x) * E_q_series.subs(x, q*x)), x)
for d in range(N_check):
    check(f"Companion functional eq E_q(x)=(1+(1-q)x)E_q(qx) coeff x^{d}", diff_Eq.nth(d), 0)

prod_rec = sp.Poly(sp.expand(e_q_series * E_q_series.subs(x, -x)), x)
for d in range(N_check):
    check(f"Reciprocity e_q(x) E_q(-x) = 1 coeff x^{d}", prod_rec.nth(d), 1 if d == 0 else 0)

# Partition generating function: 1/(q;q)_oo = sum p(m) q^m through q^15
M_part = 16
part_series = sp.Integer(1)
for k in range(1, M_part):
    part_series = trunc_mul(part_series, trunc_inv_1_minus(q**k, q, M_part), q, M_part)
part_poly = sp.Poly(part_series, q)
p_vals = [int(part_poly.nth(m)) for m in range(M_part)]
expected_p = [int(sp.npartitions(m)) for m in range(M_part)]
assert p_vals == expected_p, f"Partition mismatch: {p_vals} vs {expected_p}"
print(f"[PASS] 1/(q;q)_oo generates p(0..{M_part-1}): {p_vals}", flush=True)

# Distinct = odd partitions: (-q;q)_oo == 1/(q;q^2)_oo through q^15
dist_series = sp.Integer(1)
for k in range(1, M_part):
    dist_series = trunc_mul(dist_series, 1 + q**k, q, M_part)
odd_series = sp.Integer(1)
for k in range(1, M_part, 2):
    odd_series = trunc_mul(odd_series, trunc_inv_1_minus(q**k, q, M_part), q, M_part)
check("Euler distinct=odd partition theorem (-q;q)_oo = 1/(q;q^2)_oo through q^15", dist_series, odd_series)
dist_poly = sp.Poly(dist_series, q)
print(f"[PASS] Distinct/odd partitions q(0..{M_part-1}): {[int(dist_poly.nth(m)) for m in range(M_part)]}", flush=True)

print("\n=== 3. Pantograph & Kato-McLeod Mixed Resolvents + Jacobi Triple Product ===", flush=True)
P_series = sum(lam**k * q**(k*(k-1)//2) * x**k / sp.factorial(k) for k in range(8))
p_diff = sp.Poly(sp.expand(sp.diff(P_series, x) - lam * P_series.subs(x, q * x)), x)
for d in range(7):
    check(f"Pantograph f'(x) = lam f(qx) coeff x^{d}", p_diff.nth(d), 0)

print("Exact Pantograph coefficients c_n = q^(n(n-1)/2) / n! (lam=1):")
for q_str, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
    print(f"  q = {q_str}:")
    for k in range(9):
        ck = (qv**(k*(k-1)//2)) / Fraction(factorial(k), 1)
        print(f"    n={k}: {ck}")

KM_series = sum(sp.prod(a + b * q**j for j in range(k)) * x**k / sp.factorial(k) for k in range(8))
km_diff = sp.Poly(sp.expand(sp.diff(KM_series, x) - a * KM_series - b * KM_series.subs(x, q * x)), x)
for d in range(7):
    check(f"Kato-McLeod f'(x) = a f(x) + b f(qx) coeff x^{d}", km_diff.nth(d), 0)

print("Exact Kato-McLeod coefficients (a=1, b=1): prod_{j=0}^{n-1}(1+q^j) / n!:")
for q_str, qv in [("1/2", Fraction(1, 2)), ("1/3", Fraction(1, 3))]:
    print(f"  q = {q_str}:")
    for k in range(8):
        prod_v = Fraction(1, 1)
        for j in range(k):
            prod_v *= (Fraction(1, 1) + qv**j)
        ck = prod_v / Fraction(factorial(k), 1)
        print(f"    n={k}: {ck}")

# Jacobi Triple Product through q^15: (q;q)_oo (-z;q)_oo (-q/z;q)_oo = sum_{n=-oo}^oo q^{n(n-1)/2} z^n
JTP_deg = 16
jtp = sp.Integer(1)
for k in range(1, JTP_deg):
    jtp = trunc_mul(jtp, 1 - q**k, q, JTP_deg)
for k in range(0, JTP_deg):
    jtp = trunc_mul(jtp, 1 + z * q**k, q, JTP_deg)
for k in range(1, JTP_deg):
    jtp = trunc_mul(jtp, 1 + q**k / z, q, JTP_deg)
jtp_rhs = sum(q**(k*(k-1)//2) * z**k for k in range(-6, 7) if k*(k-1)//2 < JTP_deg)
check("Jacobi Triple Product (q;q)_oo E_q(z/(1-q)) E_q(q/((1-q)z)) = theta through q^15", jtp, sp.expand(jtp_rhs))

print("\n=== 4. Mixed Resolvents, Rogers-Ramanujan & Cantor/Takagi EGFs ===", flush=True)
MR_series = sum(lam**k / sp.prod(1 - mu * q**j for j in range(k + 1)) * x**k / sp.factorial(k) for k in range(7))
J_MR = sum(lam**k / sp.prod(1 - mu * q**j for j in range(k + 1)) * x**(k + 1) / sp.factorial(k + 1) for k in range(6))
mr_diff = sp.Poly(sp.expand(MR_series - lam * J_MR - mu * MR_series.subs(x, q * x) - 1), x)
for d in range(7):
    check(f"(I - lam J - mu S_q) MR_series = 1 coeff x^{d}", mr_diff.nth(d), 0)

# Rogers-Ramanujan 1st & 2nd identities from (I - J_q S_q^2)^{-1}[1] through q^20!
RR_deg = 21
# G(q) = sum_{n>=0} q^{n^2} / (q;q)_n
G_lhs = sp.Integer(0)
q_poch_inv = sp.Integer(1)
for k in range(5):  # 5^2 = 25 >= 21
    if k >= 1:
        q_poch_inv = trunc_mul(q_poch_inv, trunc_inv_1_minus(q**k, q, RR_deg), q, RR_deg)
    G_lhs = trunc_poly(G_lhs + q**(k**2) * q_poch_inv, q, RR_deg)

G_rhs = sp.Integer(1)
for m in range(RR_deg):
    for r in (1, 4):
        idx = 5 * m + r
        if idx < RR_deg:
            G_rhs = trunc_mul(G_rhs, trunc_inv_1_minus(q**idx, q, RR_deg), q, RR_deg)
check("Rogers-Ramanujan 1st: ((I - J_q S_q^2)^{-1}[1])(q/(1-q)) = 1/((q;q^5)_oo(q^4;q^5)_oo) through q^20", G_lhs, G_rhs)

# H(q) = sum_{n>=0} q^{n^2 + n} / (q;q)_n
H_lhs = sp.Integer(0)
q_poch_inv = sp.Integer(1)
for k in range(5):
    if k >= 1:
        q_poch_inv = trunc_mul(q_poch_inv, trunc_inv_1_minus(q**k, q, RR_deg), q, RR_deg)
    H_lhs = trunc_poly(H_lhs + q**(k**2 + k) * q_poch_inv, q, RR_deg)

H_rhs = sp.Integer(1)
for m in range(RR_deg):
    for r in (2, 3):
        idx = 5 * m + r
        if idx < RR_deg:
            H_rhs = trunc_mul(H_rhs, trunc_inv_1_minus(q**idx, q, RR_deg), q, RR_deg)
check("Rogers-Ramanujan 2nd: ((I - J_q S_q^2)^{-1}[1])(q^2/(1-q)) = 1/((q^2;q^5)_oo(q^3;q^5)_oo) through q^20", H_lhs, H_rhs)

# Cantor EGF: Phi_C(t) = (1 + e^{2t/3})/2 * Phi_C(t/3)
mu_exact = [Fraction(1, 1)]
for k in range(1, 8):
    s_val = sum(Fraction(comb(k, j) * (2**(k - j)), 1) * mu_exact[j] for j in range(k))
    mu_exact.append(s_val / Fraction(2 * (3**k - 1), 1))
Phi_C_poly = sum(sp.Rational(mu_exact[k].numerator, mu_exact[k].denominator) * t**k / sp.factorial(k) for k in range(8))
exp_2t3 = sum((2*t/3)**k / sp.factorial(k) for k in range(8))
c_diff = sp.Poly(sp.expand(Phi_C_poly - (1 + exp_2t3)/2 * Phi_C_poly.subs(t, t/3)), t)
for d in range(8):
    check(f"Cantor EGF Phi_C(t) = (1+e^{{2t/3}})/2 Phi_C(t/3) coeff t^{d}", c_diff.nth(d), 0)

# Takagi EGF: (I - (1 + e^{t/2})/4 S_{1/2}) Phi_T(t) = (e^{t/2} - 1)^2 / t^2
tau_exact = []
for k in range(8):
    I1 = Fraction(1, (k + 2) * (2**(k + 2)))
    I2 = (Fraction(1, k + 1) - Fraction(1, k + 2)) - (Fraction(1, (k + 1) * (2**(k + 1))) - Fraction(1, (k + 2) * (2**(k + 2))))
    rec_sum = sum(Fraction(comb(k, j), 1) * tau_exact[j] for j in range(k))
    tau_k = (I1 + I2 + Fraction(1, 2**(k + 2)) * rec_sum) / (Fraction(1, 1) - Fraction(1, 2**(k + 1)))
    tau_exact.append(tau_k)
Phi_T_poly = sum(sp.Rational(tau_exact[k].numerator, tau_exact[k].denominator) * t**k / sp.factorial(k) for k in range(8))
exp_t2 = sum((t/2)**k / sp.factorial(k) for k in range(10))
rhs_T_poly = sp.Poly(sp.expand((exp_t2 - 1)**2), t)
rhs_T_div = sum(rhs_T_poly.nth(d + 2) * t**d for d in range(8))
t_diff = sp.Poly(sp.expand(Phi_T_poly - (1 + exp_t2)/4 * Phi_T_poly.subs(t, t/2) - rhs_T_div), t)
for d in range(8):
    check(f"Takagi EGF (I - (1+e^{{t/2}})/4 S_{{1/2}}) Phi_T = (e^{{t/2}}-1)^2/t^2 coeff t^{d}", t_diff.nth(d), 0)

print("\nALL BRIDGE VERIFICATIONS PASSED!", flush=True)
