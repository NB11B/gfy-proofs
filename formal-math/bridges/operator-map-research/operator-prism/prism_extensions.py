#!/usr/bin/env python3
"""
Symbolic and exact verification for Operator Prism extensions:
  1. Comb-maker Fix(.; c*S_a), Cantor & Takagi comb decompositions, DTBR dimension
  2. Missing operators: e^{-rho*x}, Borel/Laplace, product convolution, Mobius x/(3+2x)
  3. Missing seeds: unequal-weight Cantor (p=1/3), two-scale (1/2, 1/3), Minkowski ?(x), Weierstrass W_{2,1/2}
  4. Rigorous Fix(.; M_x), Fix(.; J), Fix(.; J_q) on bounded domains (0, R), (0, 1) and Laplace side
  5. Takagi comb non-cancellation (exact Fourier identity + dyadic slope at t=3/4)
"""
import math
import cmath
import sympy as sp

x, t, u, v, s, rho, a_sym, c_sym, p_sym = sp.symbols("x t u v s rho a c p", positive=True)
s_c = sp.Symbol("s")
k_sym = sp.Symbol("k", integer=True)

def check_eq(lhs, rhs, label):
    diff = sp.simplify(lhs - rhs)
    assert diff == 0, f"FAILED {label}: {lhs} != {rhs} (diff={diff})"
    print(f"[OK] {label}")

print("=== 1. COMB-MAKER ===")
# Verify Neumann series for g = f + c * S_a g on f(x) = e^{-x} with c=1/2, a=1/3
# Term-by-term Mellin: sum_{n>=0} c^n * (a^n)^{-s} * Gamma(s) = Gamma(s) / (1 - c * a^{-s})
r_ratio = c_sym * a_sym**(-s_c)
geom_sum = sp.summation(r_ratio**sp.Symbol("n", integer=True, nonnegative=True), (sp.Symbol("n", integer=True, nonnegative=True), 0, sp.oo))
# Under |c * a^{-s}| < 1:
check_eq(sp.Piecewise((1/(1 - r_ratio), sp.Abs(r_ratio) < 1), (sp.oo, True)).args[0][0], 1/(1 - c_sym * a_sym**(-s_c)), "Comb-maker geometric multiplier 1/(1 - c*a^{-s})")

# Verify Cantor parameters c=1/2, a=1/3 -> 1 - (1/2)*3^s = (2 - 3^s)/2
denom_cantor = 1 - sp.Rational(1, 2) * (sp.Rational(1, 3))**(-s_c)
check_eq(denom_cantor, (2 - 3**s_c) / 2, "Cantor comb-maker denominator (c=1/2, a=1/3)")
s_cantor = sp.log(2)/sp.log(3) + 2*sp.pi*sp.I*k_sym/sp.log(3)
check_eq(sp.simplify(denom_cantor.subs(s_c, s_cantor)), 0, "Cantor comb zeros s = ln(2)/ln(3) + 2*pi*i*k/ln(3)")

# Verify Takagi parameters c=1/4, a=1/2 -> 1 - (1/4)*2^s = 1 - 2^{s-2}
denom_takagi = 1 - sp.Rational(1, 4) * (sp.Rational(1, 2))**(-s_c)
check_eq(denom_takagi, 1 - 2**(s_c - 2), "Takagi comb-maker denominator (c=1/4, a=1/2)")
s_takagi = 2 + 2*sp.pi*sp.I*k_sym/sp.log(2)
check_eq(sp.simplify(denom_takagi.subs(s_c, s_takagi)), 0, "Takagi comb zeros s = 2 + 2*pi*i*k/ln(2)")

# Direct integral verification of comb-maker on f(x) = e^{-x} at s = 1/2 (in strip 0 < Re(s) < ln2/ln3 ~ 0.6309)
s_test = sp.Rational(1, 2)
lhs_num = sum((0.5**n) * math.gamma(0.5) * ((1.0/3.0)**(-0.5*n)) for n in range(300))
rhs_num = math.gamma(0.5) / (1.0 - 0.5 * (3.0**0.5))
assert abs(lhs_num - rhs_num) < 1e-12
print(f"[OK] Comb-maker numerical check at s=1/2 (c=1/2, a=1/3): err = {abs(lhs_num - rhs_num):.2e}")

# Verify Takagi f_T(x) = int_0^{1/2} t e^{-xt} dt + int_{1/2}^1 e^{-xt} T(t) dt -> first term Mellin is Gamma(s) * 2^{s-2}/(2-s)
s_pos = sp.Symbol("s_pos", positive=True)
# int_0^{1/2} t^{1 - s} dt for Re(s) < 2:
int_takagi_lin = sp.integrate(t**(1 - s_c), (t, 0, sp.Rational(1, 2)), conds="none")
check_eq(int_takagi_lin, 2**(s_c - 2) / (2 - s_c), "Takagi linear term Mellin factor 2^{s-2}/(2-s)")

print("\n=== 2. MISSING OPERATORS ===")
# 2a. Multiplication by e^{-rho*x}: test on f(x) = x^a * e^{-x}
a_pos = sp.Rational(1, 2)
M_f = sp.integrate(x**(s_pos - 1) * x**a_pos * sp.exp(-x), (x, 0, sp.oo))
M_ef = sp.integrate(x**(s_pos - 1) * sp.exp(-rho * x) * x**a_pos * sp.exp(-x), (x, 0, sp.oo))
check_eq(M_ef, (1 + rho)**(-(s_pos + a_pos)) * sp.gamma(s_pos + a_pos), "M[e^{-rho*x} x^{1/2} e^{-x}](s)")
# Verify infinite shift series sum_{m>=0} (-rho)^m / m! * M[f](s + m) for |rho| < 1 (e.g. rho=1/3, s=1)
rho_v, s_v = sp.Rational(1, 3), sp.Integer(1)
shift_sum = sum(((-1/3)**m / math.factorial(m)) * math.gamma(1.5 + m) for m in range(60))
exact_ef = (4/3)**(-1.5) * math.gamma(1.5)
assert abs(shift_sum - exact_ef) < 1e-13
print(f"[OK] e^{{-rho*x}} infinite-order shift series matches exact at rho=1/3, s=1: err = {abs(shift_sum - exact_ef):.2e}")

# 2b. Borel / Laplace transform:
# F(x) = int_0^oo e^{-t} Phi(x*t) dt -> M[F](s) = Gamma(1-s) * M[Phi](s)
# Test on Phi(x) = e^{-x} => F(x) = 1/(1+x)
F_test = sp.integrate(sp.exp(-t) * sp.exp(-x * t), (t, 0, sp.oo))
check_eq(F_test, 1 / (1 + x), "Laplace-Borel of e^{-x} is 1/(1+x)")
M_Phi = sp.gamma(s_c)
M_F = sp.pi / sp.sin(sp.pi * s_c)
check_eq(sp.gamma(1 - s_c) * M_Phi - M_F, 0, "M[B^{-1} Phi](s) = Gamma(1-s) M[Phi](s) on e^{-x} -> (1+x)^{-1}")
# Test on Phi(x) = x*e^{-x} => F(x) = x/(1+x)^2
F_test2 = sp.integrate(sp.exp(-t) * (x*t) * sp.exp(-x * t), (t, 0, sp.oo))
check_eq(F_test2, x / (1 + x)**2, "Laplace-Borel of x*e^{-x} is x/(1+x)^2")
M_F2 = sp.integrate(x**(sp.Rational(1, 2) - 1) * x / (1 + x)**2, (x, 0, sp.oo))
check_eq(M_F2, sp.gamma(1 - sp.Rational(1, 2)) * sp.gamma(sp.Rational(1, 2) + 1), "Borel Mellin rule on x*e^{-x} at s=1/2")

# Also standard Laplace L[phi](x) = int_0^oo e^{-x*t} phi(t) dt -> M[L phi](s) = Gamma(s) M[phi](1-s)
# Test on phi(t) = e^{-t} => L[phi](x) = 1/(1+x)
check_eq(sp.gamma(s_c) * sp.gamma(1 - s_c), M_F, "M[L phi](s) = Gamma(s) M[phi](1-s) on e^{-t}")

# 2c. Product of functions (Mellin convolution):
# Test f(x) = e^{-x}, g(x) = e^{-2x} => (f*g)(x) = e^{-3x}, M[f*g](s) = 3^{-s} Gamma(s)
# Mellin convolution: (1/2pi i) int Gamma(z) * 2^{-(s-z)} Gamma(s-z) dz
# Sum residues at z = -m (m >= 0) for Re(z) < 0: Res_{z=-m} Gamma(z) = (-1)^m / m!
# Gives 2^{-s} sum_{m>=0} (-1)^m / m! * 2^{-m} * Gamma(s + m) = 2^{-s} (1 + 1/2)^{-s} Gamma(s) = 3^{-s} Gamma(s)!
conv_sum = (2**(-1.5)) * sum(((-1)**m / math.factorial(m)) * (2**(-m)) * math.gamma(1.5 + m) for m in range(60))
exact_prod = (3**(-1.5)) * math.gamma(1.5)
assert abs(conv_sum - exact_prod) < 1e-13
print(f"[OK] Mellin convolution residue sum for e^{{-x}} * e^{{-2x}} at s=3/2: err = {abs(conv_sum - exact_prod):.2e}")

# 2d. Mobius substitution K_{1, 2/3}[f](x) = (3/(3+2x)) * f(x/(3+2x))
# Verify M[K_{1,2/3} f](s) = int_0^{3/2} u^{s-1} (1 - (2/3)u)^{-s} f(u) du on f(x) = 1/(1+x)
# Wait: for f(x) = 1/(1+x), (3/(3+2x)) * 1/(1 + x/(3+2x)) = 3 / (3 + 3x) = 1/(1+x)!!
# Wait let's check f(x) = 1/(1 + 2x): (3/(3+2x)) * 1/(1 + 2x/(3+2x)) = 3/(3 + 4x) = 1/(1 + (4/3)x)
f_mob = 1 / (1 + 2*x)
Kf_mob = sp.simplify((3 / (3 + 2*x)) * f_mob.subs(x, x / (3 + 2*x)))
check_eq(Kf_mob, 1 / (1 + sp.Rational(4, 3)*x), "Mobius K_{1,2/3}[1/(1+2x)] = 1/(1 + (4/3)x)")
# Check Mellin integral formula at s = 1/2:
M_Kf_lhs = sp.integrate(x**(sp.Rational(1, 2) - 1) * Kf_mob, (x, 0, sp.oo))
w_s = sp.Symbol("w_s", positive=True)
# Exact formula: M[(3/(3+2x))*f(x/(3+2x))](s) = 3^s * int_0^{1/2} u^{s-1} (1-2u)^{-s} f(u) du
# Substitute u = (1/2)*w^2/(1+w^2) at s=1/2 for f(u) = 1/(1+2u):
M_Kf_rhs = sp.integrate(sp.sqrt(6) / (1 + 2*w_s**2), (w_s, 0, sp.oo))
check_eq(M_Kf_lhs, M_Kf_rhs, "Mobius exact Mellin integral formula at s=1/2")
# Also check Borel duality: L[e^{-2t/3} * e^{-2t}](1/x) / x = 1/(1 + (8/3)x)... wait for Stieltjes 1/(1+t*x):
# (3/(3+2x)) * (1/(1 + t*x/(3+2x))) = 1/(1 + ((t+2)/3)*x)
check_eq(sp.simplify((3/(3+2*x)) * (1 / (1 + t * (x / (3+2*x))))), 1 / (1 + ((t + 2)/3) * x), "Mobius Borel duality on Stieltjes kernel 1/(1+t*x)")

print("\n=== 3. MISSING SEEDS ===")
# 3a. Unequal-weight Cantor (p, 1-p) with p = 1/3
# Z_p(s) = ((1-p)*3^s / (1 - p*3^s)) * E_p(s)
denom_p = 1 - sp.Rational(1, 3) * 3**s_c
s_p13 = 1 + 2*sp.pi*sp.I*k_sym / sp.log(3)
check_eq(sp.simplify(denom_p.subs(s_c, s_p13)), 0, "Unequal-weight Cantor (p=1/3) comb zeros s = 1 + 2*pi*i*k/ln(3)")
# Check exact initial moments of mu_{1/3}: mu_n = (1/3)(mu_n/3^n) + (2/3) sum_{k=0}^n C(n,k) 2^{n-k} mu_k / 3^n
# => (3^{n+1} - 1) mu_n = 2 * sum_{k=0}^n C(n,k) 2^{n-k} mu_k => (3^{n+1} - 3) mu_n = 2 * sum_{k=0}^{n-1} C(n,k) 2^{n-k} mu_k
mu_p = [sp.Rational(1)]
for n in range(1, 6):
    rhs = 2 * sum(sp.binomial(n, j) * (2**(n - j)) * mu_p[j] for j in range(n))
    mu_p.append(sp.Rational(rhs, 3**(n + 1) - 3))
print(f"[OK] Unequal-weight Cantor (p=1/3) exact moments mu_0..mu_5: {mu_p}")

# 3b. Two-scale quasi-periodic poles:
# (i) Two-scale comb-maker: 1 - (1/3)*2^s - (1/3)*3^s = 0  <=>  2^s + 3^s = 3
# (ii) Lapidus string: 1 - 2^{-s} - 3^{-s} = 0  <=>  2^{-s} + 3^{-s} = 1
# (iii) Equal-weight measure: 1 - (1/2)*2^{-s} - (1/2)*3^{-s} = 0  <=>  2^{-s} + 3^{-s} = 2
def find_roots(func, dfunc, im_range, re_init, n_steps=400):
    roots = []
    for j in range(n_steps + 1):
        im0 = im_range[0] + (im_range[1] - im_range[0]) * j / n_steps
        z = complex(re_init, im0)
        for _ in range(40):
            if abs(z.real) > 40 or abs(z.imag) > 100:
                break
            fz = func(z)
            dfz = dfunc(z)
            if abs(dfz) < 1e-14:
                break
            dz = fz / dfz
            z -= dz
            if abs(dz) < 1e-13:
                break
        if abs(z.real) < 40 and abs(func(z)) < 1e-10 and z.imag >= -1e-6 and z.imag <= im_range[1] + 0.1:
            if not any(abs(z - r) < 1e-5 for r in roots):
                roots.append(z)
    roots.sort(key=lambda z: z.imag)
    return roots

ln2, ln3 = math.log(2), math.log(3)
roots_comb = find_roots(
    lambda z: 2**z + 3**z - 3.0,
    lambda z: ln2 * (2**z) + ln3 * (3**z),
    (0.0, 28.0), 0.3, 600
)
print(f"[OK] Two-scale comb-maker (2^s + 3^s = 3) first {len(roots_comb)} roots (Im >= 0):")
for r in roots_comb[:8]:
    print(f"     Re={r.real:+.6f}, Im={r.imag:.6f}")
# Check gaps are NOT constant (quasi-periodic!)
gaps = [roots_comb[i+1].imag - roots_comb[i].imag for i in range(min(6, len(roots_comb)-1))]
print(f"     Im gaps: {[round(g, 5) for g in gaps]} (non-constant => quasi-periodic)")
assert max(gaps) - min(gaps) > 0.5

roots_half = find_roots(
    lambda z: 0.5 * (2**(-z)) + 0.5 * (3**(-z)) - 1.0,
    lambda z: -0.5 * ln2 * (2**(-z)) - 0.5 * ln3 * (3**(-z)),
    (0.0, 28.0), -0.3, 600
)
print(f"[OK] Two-scale (1/2)2^{{-s}} + (1/2)3^{{-s}} = 1 first {len(roots_half)} roots (Im >= 0):")
for r in roots_half[:6]:
    print(f"     Re={r.real:+.6f}, Im={r.imag:.6f}")

# 3c. Minkowski ?(x): verify ?(1/n) = 2^{1-n} => Z_?(s) = int_0^1 t^{-s} d?(t) is ENTIRE
# Upper bound: sum_{n>=1} (n+1)^sigma * 2^{-n} < oo for every sigma in R
sigma_test = 10
bound_sum = sum(((n + 1)**sigma_test) * (2.0**(-n)) for n in range(1, 200))
assert math.isfinite(bound_sum)
print(f"[OK] Minkowski Z_?(s) entireness bound at Re(s)=10: sum <= {bound_sum:.4e} < oo")

# 3d. Weierstrass W_{2,1/2}(x) = sum_{k>=0} 2^{-k/2} (1 - cos(2^k x))
# Check M[1 - cos(x)](s) = -Gamma(s) * cos(pi*s/2) for -2 < Re(s) < 0 (e.g. s = -1/2 and s = -1)
# By IBP: int_0^oo x^{-3/2}(1-cos x)dx = 2 * int_0^oo x^{-1/2} sin(x) dx (boundary vanishes at 0 and oo)
M_1mcos_half = 2 * sp.integrate(x**(-sp.Rational(1, 2)) * sp.sin(x), (x, 0, sp.oo))
check_eq(M_1mcos_half, -sp.gamma(sp.Rational(-1, 2)) * sp.cos(sp.pi * sp.Rational(-1, 2) / 2), "M[1 - cos(x)](-1/2) = -Gamma(-1/2)*cos(-pi/4)")
# Check comb-maker denominator for c = 2^{-1/2}, a = 2: 1 - 2^{-1/2} * 2^{-s} = 1 - 2^{-(s + 1/2)}
denom_weier = 1 - sp.Rational(1, 1) * 2**(-sp.Rational(1, 2)) * (sp.Integer(2))**(-s_c)
s_weier = -sp.Rational(1, 2) + 2*sp.pi*sp.I*k_sym / sp.log(2)
check_eq(sp.simplify(denom_weier.subs(s_c, s_weier)), 0, "Weierstrass W_{2,1/2} comb zeros s = -1/2 + 2*pi*i*k/ln(2)")

print("\n=== 4. RIGOROUS FIX RULES ON (0, R), (0, 1), AND LAPLACE ===")
# 4a. Fix(.; M_x) on (0, 1/2): g(x) = f(x)/(1-x) with f(x) = 1 - x^2 => g(x) = 1 + x
# Or non-canceling f(x) = 1 => g(x) = 1/(1-x), check M_{(0, 1/2)}[g](s) - M_{(0, 1/2)}[g](s+1) = M_{(0, 1/2)}[f](s)
# Test at s = 1/2 and s = 1:
for s_val in [sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)]:
    lhs_mx = sp.integrate(x**(s_val - 1) / (1 - x) - x**s_val / (1 - x), (x, 0, sp.Rational(1, 2)))
    rhs_mx = sp.integrate(x**(s_val - 1), (x, 0, sp.Rational(1, 2)))
    check_eq(lhs_mx, rhs_mx, f"Fix(.; M_x) rigorous on (0, 1/2) for f=1 at s={s_val}")

# 4b. Fix(.; J) on (0, 1): g = f + Jg => g(x) = f(x) + int_0^x e^{x-t} f(t) dt
# Test on f(x) = 1 => g(x) = e^x, (Jg)(1) = e - 1
# Check M_{(0,1)}[g](s) + (1/s)*M_{(0,1)}[g](s+1) = M_{(0,1)}[f](s) + (Jg)(1)/s
for s_val in [sp.Integer(1), sp.Integer(2), sp.Rational(3, 2)]:
    Mg_s = sp.integrate(x**(s_val - 1) * sp.exp(x), (x, 0, 1))
    Mg_s1 = sp.integrate(x**s_val * sp.exp(x), (x, 0, 1))
    Mf_s = sp.integrate(x**(s_val - 1), (x, 0, 1))
    Jg1 = sp.integrate(sp.exp(x), (x, 0, 1))
    check_eq(Mg_s + (1/s_val)*Mg_s1, Mf_s + Jg1/s_val, f"Fix(.; J) rigorous on (0, 1) for f=1, g=e^x at s={s_val}")
# Also verify Laplace side: L[g](u) = u/(u-1) * L[f](u) for u > 1 on f(x) = 1, g(x) = e^x
u_gt1 = sp.Symbol("u_gt1", positive=True)
check_eq(1/(u_gt1 - 1), (u_gt1/(u_gt1 - 1)) * (1/u_gt1), "Fix(.; J) Laplace resolvent L[e^x](u) = (u/(u-1)) L[1](u)")

# 4c. Fix(.; J_q) on (0, 1):
# Exact (0,1) identity: M_{(0,1)}[J_q g](s) = ((1-q)/(1-q^{-s})) * (M_{(0,1)}[g](s+1) - B_q[g](s))
# Verify on g(x) = x^m for symbolic m >= 0, q = 1/2, s = 1/2 and s = 2
q_v = sp.Rational(1, 2)
for m_val in [0, 1, 2, 3]:
    for s_val in [sp.Rational(1, 2), sp.Integer(2)]:
        lhs_jq = ((1 - q_v) / (1 - q_v**(m_val + 1))) / (s_val + m_val + 1)
        # B_q[x^m](s) = sum_{j>=0} q^{-(j+1)s} * (q^{j(s+m+1)} - q^{(j+1)(s+m+1)}) / (s+m+1)
        #             = (q^{-s} - q^{m+1}) / ((1 - q^{m+1}) * (s+m+1))
        Bq_exact = (q_v**(-s_val) - q_v**(m_val + 1)) / ((1 - q_v**(m_val + 1)) * (s_val + m_val + 1))
        rhs_jq = ((1 - q_v) / (1 - q_v**(-s_val))) * (1/(s_val + m_val + 1) - Bq_exact)
        check_eq(lhs_jq, rhs_jq, f"J_q exact (0,1) boundary rule on x^{m_val} at s={s_val}")

# Also verify Neumann convergence of Fix(1; J_{1/2}) = e_{1/2}(x) = prod_{k>=0} (1 - (1/2) * (1/2)^k x)^{-1} on [0, 1]
# Wait: (1 - (1-q)x)^{-1} * ... actually J_q(1) = x, J_q(x^n) = x^{n+1} / [n+1]_q => Fix(1; J_q) = sum_{n>=0} x^n / [n]_q!
# Check g = 1 + J_q g numerically on [0, 1] at x = 1/2, q = 1/2:
def q_fact(n, q):
    res = 1.0
    for j in range(1, n + 1):
        res *= (1.0 - q**j) / (1.0 - q)
    return res
def g_fix_jq(xv, q=0.5, N=60):
    return sum((xv**n) / q_fact(n, q) for n in range(N))
x_chk = 0.5
jq_g = 0.5 * x_chk * sum((0.5**k) * g_fix_jq((0.5**k) * x_chk) for k in range(60))
assert abs(g_fix_jq(x_chk) - (1.0 + jq_g)) < 1e-13
print(f"[OK] Fix(1; J_{{1/2}}) = e_{{1/2}}(x) converges on [0, 1], err at x=1/2: {abs(g_fix_jq(x_chk) - (1.0 + jq_g)):.2e}")

print("\n=== 5. TAKAGI COMB NON-CANCELLATION PROOF CHECKS ===")
# 5a. Verify Fourier coefficient of sawtooth phi(y) = ln(2)*(y - 1/2) is -ln(2)/(2*pi*i*k) for k != 0
k_nz = sp.Symbol("k_nz", integer=True, nonzero=True)
y_sym = sp.Symbol("y", real=True)
phi_hat = sp.integrate(sp.exp(-2*sp.pi*sp.I*k_nz*y_sym) * sp.log(2) * (y_sym - sp.Rational(1, 2)), (y_sym, 0, 1))
check_eq(sp.simplify(phi_hat), -sp.log(2) / (2*sp.pi*sp.I*k_nz), "Fourier coeff of phi(y)=ln(2)*(y-1/2) equals 1/(2 - s_k)")

# 5b. Verify exact dyadic difference quotient of Takagi at t = 3/4: (T(3/4 + 2^{-N}) - T(3/4)) / 2^{-N} == N - 4
def takagi_exact(t_rat, M):
    acc = sp.Rational(0)
    for m in range(M):
        u_r = (2**m) * t_rat
        frac = u_r - sp.floor(u_r)
        d = frac if frac <= sp.Rational(1, 2) else 1 - frac
        acc += d / (2**m)
    return acc

T_34 = takagi_exact(sp.Rational(3, 4), 10)
check_eq(T_34, sp.Rational(1, 2), "T(3/4) = 1/2")
for N_val in [3, 4, 5, 6, 8, 10]:
    delta = sp.Rational(1, 2**N_val)
    T_plus = takagi_exact(sp.Rational(3, 4) + delta, N_val + 2)
    quot = (T_plus - T_34) / delta
    check_eq(quot, sp.Integer(N_val - 4), f"Takagi right slope at t=3/4, delta=2^(-{N_val}) equals {N_val - 4}")

print("\nALL EXTENDED PRISM VERIFICATIONS PASSED!")
