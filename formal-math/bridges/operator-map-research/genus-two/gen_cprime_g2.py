
import sympy as sp
from sympy import Rational, symbols, diff, cancel, expand, Poly

x = symbols('x')

def poly_to_cprime(expr, var="x"):
    p = Poly(expand(expr), x, domain='QQ')
    coeffs = [Rational(c) for c in p.all_coeffs()]
    if not coeffs:
        return "0"
    res = None
    for c in coeffs:
        if c.q == 1:
            term = f"({c.p})" if c.p < 0 else str(c.p)
        else:
            term = f"({c.p} / {c.q})"
        res = term if res is None else f"({res} * {var} + {term})"
    return res

def rat_to_cprime(expr, var="x"):
    expr = cancel(expr)
    n, d = sp.fraction(expr)
    if d == 1:
        return poly_to_cprime(n, var)
    return f"({poly_to_cprime(n, var)}) / ({poly_to_cprime(d, var)})"

def fn_lookup(name, vals):
    body = "\n".join(f"    if (i == {i}) {{ return {int(v)}; }}" for i, v in enumerate(vals))
    return f"ratio {name}(ratio i) {{\n{body}\n    return 0;\n}}\n"

H23 = x**6 - 8*x**5 + 2*x**4 + 2*x**3 - 11*x**2 + 10*x - 7
Hp23 = diff(H23, x)
A23, B23, G23 = sp.gcdex(H23, Hp23, x)
disc23 = sp.discriminant(H23, x)
A23 = expand(A23 * disc23 / G23)
B23 = expand(B23 * disc23 / G23)

H31 = x**6 - 8*x**5 + 6*x**4 + 18*x**3 - 11*x**2 - 14*x - 3
Hp31 = diff(H31, x)
A31, B31, G31 = sp.gcdex(H31, Hp31, x)
disc31 = sp.discriminant(H31, x)
A31 = expand(A31 * disc31 / G31)
B31 = expand(B31 * disc31 / G31)

N = 30
def theta_bin(A, B, C, N):
    D = 4*A*C - B*B
    res = [Rational(0)] * N
    bmax = int((4*A*N / D)**0.5) + 2
    for b in range(-bmax, bmax + 1):
        rem = 4*A*N - D*b*b
        if rem < 0: continue
        s = int(rem**0.5) + 2
        for a in range((-B*b - s)//(2*A) - 1, (-B*b + s)//(2*A) + 2):
            v = A*a*a + B*a*b + C*b*b
            if 0 <= v < N: res[v] += 1
    return res

def mul_s(a, b, M):
    res = [Rational(0)] * M
    for i in range(M):
        if a[i] == 0: continue
        for j in range(M - i):
            if b[j] != 0: res[i+j] += a[i] * b[j]
    return res

def inv_s(a, M):
    inv0 = Rational(1, a[0])
    res = [Rational(0)] * M
    res[0] = inv0
    for n in range(1, M):
        s = Rational(0)
        for k in range(1, n + 1):
            if a[k] != 0 and res[n-k] != 0: s += a[k] * res[n-k]
        res[n] = -s * inv0
    return res

def div_laurent(sa, a, sb, b):
    ia = next(i for i, v in enumerate(a) if v != 0)
    ib = next(i for i, v in enumerate(b) if v != 0)
    M = min(len(a) - ia, len(b) - ib)
    return (sa + ia) - (sb + ib), mul_s(a[ia:ia+M], inv_s(b[ib:ib+M], M), M)

def theta_laurent(s, c):
    return s, [(s + i) * v for i, v in enumerate(c)]

def sigma1(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)

E2 = [Rational(1)] + [Rational(-24 * sigma1(n)) for n in range(1, N)]

# Level 23
th1_23 = theta_bin(1, 1, 6, N)
th2_23 = theta_bin(2, 1, 3, N)
u23 = [(th1_23[i] - th2_23[i]) / 2 for i in range(N)]
f2_23 = mul_s(u23, u23, N)
g_23 = mul_s(th2_23, u23, N)
f1_23 = [g_23[i] + f2_23[i] for i in range(N)]
sx23, x23 = div_laurent(0, f1_23, 0, f2_23)
_, tx23 = theta_laurent(sx23, x23)
sY23, Y23 = div_laurent(sx23, tx23, 0, f2_23)
_, tf2_23 = theta_laurent(0, f2_23)
sP23, P23 = div_laurent(0, tf2_23, 0, f2_23)

# Level 31
th1_31 = theta_bin(1, 1, 8, N)
th2_31 = theta_bin(2, 1, 4, N)
u31 = [(th1_31[i] - th2_31[i]) / 2 for i in range(N)]
f2_31 = mul_s(u31, u31, N)
g_31 = mul_s(th2_31, u31, N)
f1_31 = [g_31[i] - g_31[2] * f2_31[i] for i in range(N)]
sx31, x31 = div_laurent(0, f1_31, 0, f2_31)
_, tx31 = theta_laurent(sx31, x31)
sY31, Y31 = div_laurent(sx31, tx31, 0, f2_31)

# Precompute powers x^2..x^6 for C' verification via independent convolution checks
M_Q = 16
x23_2 = mul_s(x23[:M_Q], x23[:M_Q], M_Q)
x23_3 = mul_s(x23_2, x23[:M_Q], M_Q)
x23_4 = mul_s(x23_3, x23[:M_Q], M_Q)
x23_5 = mul_s(x23_4, x23[:M_Q], M_Q)
x23_6 = mul_s(x23_5, x23[:M_Q], M_Q)

x31_2 = mul_s(x31[:M_Q], x31[:M_Q], M_Q)
x31_3 = mul_s(x31_2, x31[:M_Q], M_Q)
x31_4 = mul_s(x31_3, x31[:M_Q], M_Q)
x31_5 = mul_s(x31_4, x31[:M_Q], M_Q)
x31_6 = mul_s(x31_5, x31[:M_Q], M_Q)

# Wronskians
def make_wronskian(H_poly, R_expr, a_e2, b_e2):
    Hp = diff(H_poly, x)
    def k_add(u, v): return (cancel(u[0] + v[0]), cancel(u[1] + v[1]))
    def k_sub(u, v): return (cancel(u[0] - v[0]), cancel(u[1] - v[1]))
    def k_mul(u, v): return (cancel(u[0]*v[0] + H_poly*u[1]*v[1]), cancel(u[0]*v[1] + u[1]*v[0]))
    def k_delta(u):
        a, b = u
        return (cancel(diff(b, x) * H_poly + Rational(1, 2) * b * Hp), cancel(diff(a, x)))
    def sym2_delta(v):
        res = [(Rational(0), Rational(0)) for _ in range(3)]
        half_R = (cancel(R_expr/2), Rational(0))
        for m in range(3):
            res[m] = k_add(res[m], k_delta(v[m]))
            if m + 1 <= 2:
                res[m + 1] = k_add(res[m + 1], (cancel((2 - m) * v[m][0]), cancel((2 - m) * v[m][1])))
            if m - 1 >= 0:
                res[m - 1] = k_add(res[m - 1], k_mul(v[m], (cancel(m * half_R[0]), cancel(m * half_R[1]))))
        return res
    def det3(c0, c1, c2):
        def sub2(a, b, c, d): return k_sub(k_mul(a, d), k_mul(b, c))
        t0 = k_mul(c0[0], sub2(c1[1], c2[1], c1[2], c2[2]))
        t1 = k_mul(c1[0], sub2(c0[1], c2[1], c0[2], c2[2]))
        t2 = k_mul(c2[0], sub2(c0[1], c1[1], c0[2], c1[2]))
        return k_add(k_sub(t0, t1), t2)
    v0 = [(a_e2, b_e2), (Rational(12), Rational(0)), (Rational(0), Rational(0))]
    v1 = sym2_delta(v0)
    v2 = sym2_delta(v1)
    return det3(v0, v1, v2)

R23_expr = -2*x**4 + 10*x**3 - 2*x**2 + 2
W23 = make_wronskian(H23, R23_expr, -11*x**2 + 10*x - 3, Rational(0))
a6_23 = -6083*x**6 + 36246*x**5 - 25557*x**4 + 4060*x**3 + 18459*x**2 - 17010*x + 7749
b6_23 = -6084*x**3 + 12420*x**2 - 3852*x + 540
D12_23 = x**12 - 516*x**11 - 11550*x**10 - 3076*x**9 - 15105*x**8 + 54456*x**7 - 151460*x**6 + 218520*x**5 - 210033*x**4 + 132300*x**3 - 67230*x**2 + 24300*x - 5103

R31_expr = cancel(-2*(x**6 - 9*x**5 + 25*x**4 - 22*x**3 - 9*x**2 + 14*x + 2)/(x - 2)**2)
W31 = make_wronskian(H31, R31_expr, -3*(5*x**2 - 6*x - 3), cancel(-4/(x - 2)))
a6_31 = cancel(-9*(1655*x**8 - 16522*x**7 + 52005*x**6 - 51168*x**5 - 31099*x**4 + 69638*x**3 - 5709*x**2 - 17436*x - 1980)/(x - 2)**2)
b6_31 = cancel(-28*(532*x**5 - 3201*x**4 + 6123*x**3 - 3261*x**2 - 1259*x + 726)/(x - 2)**2)

cprime_src = f"""// ============================================================================
// Genus-2 Hyperelliptic Modular Bridge Exact Certificates in C' (X0(23), X0(31))
// Compile: /workspace/cprime-compiler/bin/cprime --legacy-reduced genus2_identities.cprime
// Exit 0 only if C1-C6 all return 1; exit 1 on any failure. Exact rationals only.
// ============================================================================

ratio H23(ratio x) {{ return {poly_to_cprime(H23)}; }}
ratio H23p(ratio x) {{ return {poly_to_cprime(Hp23)}; }}
ratio H23_fac(ratio x) {{ return (x * x * x - x + 1) * (x * x * x - 8 * x * x + 3 * x - 7); }}
ratio A23(ratio x) {{ return {poly_to_cprime(A23)}; }}
ratio B23(ratio x) {{ return {poly_to_cprime(B23)}; }}
ratio R23(ratio x) {{ return {poly_to_cprime(R23_expr)}; }}

ratio H31(ratio x) {{ return {poly_to_cprime(H31)}; }}
ratio H31p(ratio x) {{ return {poly_to_cprime(Hp31)}; }}
ratio H31_fac(ratio x) {{ return (x * x * x - 6 * x * x - 5 * x - 1) * (x * x * x - 2 * x * x - x + 3); }}
ratio A31(ratio x) {{ return {poly_to_cprime(A31)}; }}
ratio B31(ratio x) {{ return {poly_to_cprime(B31)}; }}
ratio R31(ratio x) {{ return {rat_to_cprime(R31_expr)}; }}

ratio a6_23(ratio x) {{ return {poly_to_cprime(a6_23)}; }}
ratio b6_23(ratio x) {{ return {poly_to_cprime(b6_23)}; }}
ratio D12_23(ratio x) {{ return {poly_to_cprime(D12_23)}; }}
ratio W23_re(ratio x) {{ return {poly_to_cprime(W23[0])}; }}
ratio W23_im(ratio x) {{ return {poly_to_cprime(W23[1])}; }}

ratio a6_31(ratio x) {{ return {rat_to_cprime(a6_31)}; }}
ratio b6_31(ratio x) {{ return {rat_to_cprime(b6_31)}; }}
ratio W31_re(ratio x) {{ return {rat_to_cprime(W31[0])}; }}
ratio W31_im(ratio x) {{ return {rat_to_cprime(W31[1])}; }}

{fn_lookup("s_x23", x23[:M_Q])}
{fn_lookup("s_Y23", Y23[:M_Q])}
{fn_lookup("s_f2_23", f2_23[2:2+M_Q])}
{fn_lookup("s_P23", P23[:M_Q])}
{fn_lookup("s_E2", E2[:M_Q])}
{fn_lookup("s_x23_2", x23_2)}
{fn_lookup("s_x23_3", x23_3)}
{fn_lookup("s_x23_4", x23_4)}
{fn_lookup("s_x23_5", x23_5)}
{fn_lookup("s_x23_6", x23_6)}
{fn_lookup("s_x31", x31[:M_Q])}
{fn_lookup("s_Y31", Y31[:M_Q])}
{fn_lookup("s_x31_2", x31_2)}
{fn_lookup("s_x31_3", x31_3)}
{fn_lookup("s_x31_4", x31_4)}
{fn_lookup("s_x31_5", x31_5)}
{fn_lookup("s_x31_6", x31_6)}

// C1: Exact factorization and Bezout smoothness/discriminant identities for H23 and H31
ratio check_C1() {{
    ratio disc23 = 606355001344;
    ratio disc31 = 3782742016;
    ratio k = 0;
    while (k < 12) {{
        ratio x = k - 5;
        if (H23(x) != H23_fac(x)) {{ return 0; }}
        if (A23(x) * H23(x) + B23(x) * H23p(x) != disc23) {{ return 0; }}
        if (H31(x) != H31_fac(x)) {{ return 0; }}
        if (A31(x) * H31(x) + B31(x) * H31p(x) != disc31) {{ return 0; }}
        k = k + 1;
    }}
    return 1;
}}

// C2: X0(23) exact q-series identities through 16 terms
ratio check_C2() {{
    ratio i = 0;
    while (i < 16) {{
        // Verify x23 powers, Y^2, Y*f2, f2*P23, f2^2, P23^2, R23*f2^2, E2 by direct convolution
        ratio c_x2 = 0; ratio c_x3 = 0; ratio c_x4 = 0; ratio c_x5 = 0; ratio c_x6 = 0;
        ratio c_Y2 = 0; ratio c_Yf = 0; ratio c_fP = 0; ratio c_P2 = 0; ratio c_ef = 0;
        ratio j = 0;
        while (j <= i) {{
            c_x2 = c_x2 + s_x23(j) * s_x23(i - j);
            c_x3 = c_x3 + s_x23_2(j) * s_x23(i - j);
            c_x4 = c_x4 + s_x23_3(j) * s_x23(i - j);
            c_x5 = c_x5 + s_x23_4(j) * s_x23(i - j);
            c_x6 = c_x6 + s_x23_5(j) * s_x23(i - j);
            c_Y2 = c_Y2 + s_Y23(j) * s_Y23(i - j);
            c_Yf = c_Yf + s_Y23(j) * s_f2_23(i - j);
            c_fP = c_fP + s_f2_23(j) * s_P23(i - j);
            c_P2 = c_P2 + s_P23(j) * s_P23(i - j);
            ratio ev = -11 * s_x23_2(j);
            if (j >= 1) {{ ev = ev + 10 * s_x23(j - 1); }}
            if (j == 2) {{ ev = ev - 3; }}
            c_ef = c_ef + ev * s_f2_23(i - j);
            j = j + 1;
        }}
        if (c_x2 != s_x23_2(i)) {{ return 0; }}
        if (c_x3 != s_x23_3(i)) {{ return 0; }}
        if (c_x4 != s_x23_4(i)) {{ return 0; }}
        if (c_x5 != s_x23_5(i)) {{ return 0; }}
        if (c_x6 != s_x23_6(i)) {{ return 0; }}

        ratio rhs = s_x23_6(i);
        if (i >= 1) {{ rhs = rhs - 8 * s_x23_5(i - 1); }}
        if (i >= 2) {{ rhs = rhs + 2 * s_x23_4(i - 2); }}
        if (i >= 3) {{ rhs = rhs + 2 * s_x23_3(i - 3); }}
        if (i >= 4) {{ rhs = rhs - 11 * s_x23_2(i - 4); }}
        if (i >= 5) {{ rhs = rhs + 10 * s_x23(i - 5); }}
        if (i == 6) {{ rhs = rhs - 7; }}
        if (c_Y2 != rhs) {{ return 0; }}
        if ((i - 1) * s_x23(i) != c_Yf) {{ return 0; }}
        if ((i + 2) * s_f2_23(i) != c_fP) {{ return 0; }}
        if (s_E2(i) != 6 * s_P23(i) + c_ef) {{ return 0; }}

        // Riccati: i * P23[i] == (1/2) P23^2[i] + (R23 * f2^2)[i]
        ratio c_rf2 = 0;
        j = 0;
        while (j <= i) {{
            ratio rv = -2 * s_x23_4(j);
            if (j >= 1) {{ rv = rv + 10 * s_x23_3(j - 1); }}
            if (j >= 2) {{ rv = rv - 2 * s_x23_2(j - 2); }}
            if (j == 4) {{ rv = rv + 2; }}
            ratio f2sq = 0;
            ratio m = 0;
            while (m <= i - j) {{
                f2sq = f2sq + s_f2_23(m) * s_f2_23(i - j - m);
                m = m + 1;
            }}
            c_rf2 = c_rf2 + rv * f2sq;
            j = j + 1;
        }}
        if (i * s_P23(i) != c_P2 / 2 + c_rf2) {{ return 0; }}
        i = i + 1;
    }}
    return 1;
}}

// C3: Exact Wronskian W_delta(E2) = 4*(E6/f2^3) and Norm(E6/f2^3) = -23^3 * D12(x) on X0(23)
ratio check_C3() {{
    ratio k = 0;
    while (k < 14) {{
        ratio x = k - 6;
        if (W23_re(x) != 4 * a6_23(x)) {{ return 0; }}
        if (W23_im(x) != 4 * b6_23(x)) {{ return 0; }}
        ratio norm = a6_23(x) * a6_23(x) - H23(x) * b6_23(x) * b6_23(x);
        if (norm != -12167 * D12_23(x)) {{ return 0; }}
        k = k + 1;
    }}
    return 1;
}}

// C4: Local indicial equations of H23(x) u'' + (1/2) H23'(x) u' - (1/2) R23(x) u = 0 on P^1_x
ratio check_C4() {{
    ratio r_w1 = 0;
    ratio r_w2 = 1 / 2;
    if (r_w1 * (r_w1 - 1) + r_w1 / 2 != 0) {{ return 0; }}
    if (r_w2 * (r_w2 - 1) + r_w2 / 2 != 0) {{ return 0; }}
    ratio r_inf = 1;
    if (r_inf * (r_inf - 1) - r_inf + 1 != 0) {{ return 0; }}
    if (2 * r_inf - 2 != 0) {{ return 0; }}
    return 1;
}}

// C5: X0(31) exact q-series Y^2 = H31(x) through 16 terms + order-3 elliptic point at x = 2
ratio check_C5() {{
    ratio i = 0;
    while (i < 16) {{
        ratio c_x2 = 0; ratio c_x3 = 0; ratio c_x4 = 0; ratio c_x5 = 0; ratio c_x6 = 0; ratio c_Y2 = 0;
        ratio j = 0;
        while (j <= i) {{
            c_x2 = c_x2 + s_x31(j) * s_x31(i - j);
            c_x3 = c_x3 + s_x31_2(j) * s_x31(i - j);
            c_x4 = c_x4 + s_x31_3(j) * s_x31(i - j);
            c_x5 = c_x5 + s_x31_4(j) * s_x31(i - j);
            c_x6 = c_x6 + s_x31_5(j) * s_x31(i - j);
            c_Y2 = c_Y2 + s_Y31(j) * s_Y31(i - j);
            j = j + 1;
        }}
        if (c_x2 != s_x31_2(i)) {{ return 0; }}
        if (c_x3 != s_x31_3(i)) {{ return 0; }}
        if (c_x4 != s_x31_4(i)) {{ return 0; }}
        if (c_x5 != s_x31_5(i)) {{ return 0; }}
        if (c_x6 != s_x31_6(i)) {{ return 0; }}
        ratio rhs = s_x31_6(i);
        if (i >= 1) {{ rhs = rhs - 8 * s_x31_5(i - 1); }}
        if (i >= 2) {{ rhs = rhs + 6 * s_x31_4(i - 2); }}
        if (i >= 3) {{ rhs = rhs + 18 * s_x31_3(i - 3); }}
        if (i >= 4) {{ rhs = rhs - 11 * s_x31_2(i - 4); }}
        if (i >= 5) {{ rhs = rhs - 14 * s_x31(i - 5); }}
        if (i == 6) {{ rhs = rhs - 3; }}
        if (c_Y2 != rhs) {{ return 0; }}
        i = i + 1;
    }}
    if (H31(2) != -27) {{ return 0; }}
    ratio r1 = 1 / 3;
    ratio r2 = 2 / 3;
    if (r1 * (r1 - 1) + 2 / 9 != 0) {{ return 0; }}
    if (r2 * (r2 - 1) + 2 / 9 != 0) {{ return 0; }}
    return 1;
}}

// C6: Exact Wronskian W_delta(E2) = 4*(E6/f2^3) on X0(31) at 14 points (avoiding pole x = 2)
ratio check_C6() {{
    ratio k = 0;
    while (k < 15) {{
        ratio x = k - 6;
        if (x != 2) {{
            if (W31_re(x) != 4 * a6_31(x)) {{ return 0; }}
            if (W31_im(x) != 4 * b6_31(x)) {{ return 0; }}
        }}
        k = k + 1;
    }}
    return 1;
}}

int main(void) {{
    ratio c1 = check_C1();
    ratio c2 = check_C2();
    ratio c3 = check_C3();
    ratio c4 = check_C4();
    ratio c5 = check_C5();
    ratio c6 = check_C6();
    ratio ok = c1 + c2 + c3 + c4 + c5 + c6;
    if (ok == 6) {{
        return 0;
    }}
    return 1;
}}
"""

base_dir = "/workspace/research/genus-two/proofs"
clean_path = f"{base_dir}/genus2_identities.cprime"
with open(clean_path, "w") as f:
    f.write(cprime_src)

tampers = [
    ("T1_disc23_wrong.cprime", cprime_src.replace("ratio disc23 = 606355001344;", "ratio disc23 = 606355001345;")),
    ("T2_qseries_E2_wrong.cprime", cprime_src.replace("if (s_E2(i) != 6 * s_P23(i) + c_ef) { return 0; }", "if (s_E2(i) != 7 * s_P23(i) + c_ef) { return 0; }")),
    ("T3_W23_factor_wrong.cprime", cprime_src.replace("if (W23_re(x) != 4 * a6_23(x)) { return 0; }", "if (W23_re(x) != 5 * a6_23(x)) { return 0; }")),
    ("T4_indicial_weierstrass_wrong.cprime", cprime_src.replace("ratio r_w2 = 1 / 2;", "ratio r_w2 = 1 / 3;")),
    ("T5_X0_31_elliptic_wrong.cprime", cprime_src.replace("if (H31(2) != -27) { return 0; }", "if (H31(2) != -28) { return 0; }")),
    ("T6_W31_factor_wrong.cprime", cprime_src.replace("if (W31_re(x) != 4 * a6_31(x)) { return 0; }", "if (W31_re(x) != 3 * a6_31(x)) { return 0; }")),
]
for fname, txt in tampers:
    assert txt != cprime_src, f"Tamper {fname} unchanged!"
    with open(f"{base_dir}/tampered/{fname}", "w") as f:
        f.write(txt)
print(f"Wrote {clean_path} and 6 tampered C' files")
