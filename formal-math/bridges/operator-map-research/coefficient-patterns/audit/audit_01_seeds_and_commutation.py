#!/usr/bin/env python3
"""Audit 1 & 2: Seed equations (Cantor EGF, Takagi EGF) and Ore-algebra commutation rules."""
import sys
from fractions import Fraction
from math import comb, factorial
import sympy as sp

sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import series_ops as so
import ore_engine as oe

x = sp.Symbol("x")
n = sp.Symbol("n", integer=True, nonnegative=True)
k = sp.Symbol("k", integer=True, nonnegative=True)
a, b, rho, sigma = sp.symbols("a b rho sigma", nonzero=True)

print("=== 1A. CANTOR EGF SEED EQUATION ===")
# From series_ops.cantor_moments:
#   mu_0 = 1
#   mu_k = (1 / (2*(3^k - 1))) * sum_{j=0}^{k-1} comb(k,j) 2^{k-j} mu_j   (k >= 1)
# Multiply by 2*(3^k - 1): 2*3^k*mu_k - 2*mu_k = sum_{j=0}^{k-1} comb(k,j) 2^{k-j} mu_j
# Add mu_k to both sides: 2*3^k*mu_k - mu_k = sum_{j=0}^k comb(k,j) 2^{k-j} mu_j
# Divide by 2*3^k*k!:
#   mu_k / k! = (1/2) * (1/3)^k * (mu_k / k!) + (1/2) * sum_{j=0}^k ((2/3)^{k-j}/(k-j)!) * ((1/3)^j * mu_j / j!)
# Check k=0: LHS = mu_0 = 1; RHS = (1/2)*1 + (1/2)*1 = 1.
# Thus C(x) = ((1 + exp(2x/3))/2) C(x/3), i.e. (1 - ((1 + exp(2x/3))/2) S_{1/3}) C(x) = 0.

N = 40
mu = so.cantor_moments(N)
c_egf = [mu[i] / Fraction(factorial(i), 1) for i in range(N)]
# Compute ((1 + exp(2x/3))/2) * C(x/3) coefficient-by-coefficient in exact Fraction
exp23 = [Fraction(2, 3)**i / Fraction(factorial(i), 1) for i in range(N)]
c_dil = [c_egf[i] * Fraction(1, 3)**i for i in range(N)]
cantor_res = []
for m in range(N):
    conv = sum(exp23[m - j] * c_dil[j] for j in range(m + 1))
    rhs_m = Fraction(1, 2) * (c_dil[m] + conv)
    cantor_res.append(c_egf[m] - rhs_m)
assert all(v == 0 for v in cantor_res), f"Cantor residual nonzero!"
print(f"Cantor EGF seed exact check on N={N} terms: PASS (all 0)")

print("\n=== 1B. TAKAGI EGF SEED EQUATION ===")
# From series_ops.takagi_moments:
#   I1(k) = 1 / ((k+2) * 2^{k+2})
#   I2(k) = (1/(k+1) - 1/(k+2)) - (1/((k+1)*2^{k+1}) - 1/((k+2)*2^{k+2}))
# Check symbolically that I1(k) + I2(k) = int_0^1 min(t, 1-t) t^k dt:
t = sp.Symbol("t", positive=True)
I1_sym = sp.Rational(1, 1) / ((k + 2) * 2**(k + 2))
I2_sym = (sp.Rational(1, 1)/(k + 1) - sp.Rational(1, 1)/(k + 2)) - (
    sp.Rational(1, 1)/((k + 1) * 2**(k + 1)) - sp.Rational(1, 1)/((k + 2) * 2**(k + 2))
)
int_tent_tk = sp.integrate(t * t**k, (t, 0, sp.Rational(1, 2))) + sp.integrate((1 - t) * t**k, (t, sp.Rational(1, 2), 1))
diff_tent = sp.simplify(I1_sym + I2_sym - int_tent_tk)
assert diff_tent == 0, f"I1+I2 != int tent(t) t^k dt: {diff_tent}"
print("Symbolic check I1(k) + I2(k) == int_0^1 min(t, 1-t) t^k dt: PASS")

# Check closed form of int_0^1 min(t, 1-t) e^{t x} dt:
int_tent_exp = sp.integrate(t * sp.exp(t * x), (t, 0, sp.Rational(1, 2)), conds="none") + sp.integrate((1 - t) * sp.exp(t * x), (t, sp.Rational(1, 2), 1), conds="none")
rhs_takagi = (1 - sp.exp(x / 2))**2 / x**2
diff_rhs = sp.simplify(int_tent_exp - rhs_takagi)
assert diff_rhs == 0, f"Integral != (1-e^(x/2))^2/x^2: {diff_rhs}"
print("Symbolic check int_0^1 min(t, 1-t) e^{tx} dt == (1 - e^{x/2})^2 / x^2: PASS")

# Check behavior at x = 0 (removable singularity, value 1/4, series coeff match):
lim0 = sp.limit(rhs_takagi, x, 0)
assert lim0 == sp.Rational(1, 4), f"limit at 0 is {lim0}"
series_rhs = sp.series(rhs_takagi, x, 0, 10).removeO()
print(f"Takagi RHS at x=0: limit = {lim0}, Taylor = {series_rhs}")
# Check [x^k] ((1 - e^{x/2})^2 / x^2) == (I1(k) + I2(k)) / k! symbolically:
# (1 - e^{x/2})^2 = 1 - 2 e^{x/2} + e^x = sum_{m>=0} (1 - 2*(1/2)^m) x^m / m! (for m>=1; at m=0 it is 0, at m=1 it is 1 - 1 = 0!)
# For m = k + 2: coeff of x^k in (1 - e^{x/2})^2 / x^2 is (1 - 2*(1/2)^{k+2}) / (k+2)! = (1 - 2^{-k-1}) / (k+2)!
coeff_rhs_k = (1 - sp.Rational(1, 2)**(k + 1)) / sp.factorial(k + 2)
coeff_tent_k = sp.simplify((I1_sym + I2_sym) / sp.factorial(k))
assert sp.simplify(coeff_rhs_k - coeff_tent_k) == 0, "Coeff mismatch!"
print("Symbolic check [x^k]((1-e^{x/2})^2/x^2) == (I1(k)+I2(k))/k! for all k>=0: PASS")

# Exact numerical check on N=40 terms for Takagi EGF:
tau = so.takagi_moments(N)
t_egf = [tau[i] / Fraction(factorial(i), 1) for i in range(N)]
exp12 = [Fraction(1, 2)**i / Fraction(factorial(i), 1) for i in range(N)]
t_dil = [t_egf[i] * Fraction(1, 2)**i for i in range(N)]
takagi_res = []
for m in range(N):
    conv = sum(exp12[m - j] * t_dil[j] for j in range(m + 1))
    lhs_m = t_egf[m] - Fraction(1, 4) * (t_dil[m] + conv)
    rhs_m = (Fraction(1, 1) - Fraction(1, 2)**(m + 1)) / Fraction(factorial(m + 2), 1)
    takagi_res.append(lhs_m - rhs_m)
assert all(v == 0 for v in takagi_res), "Takagi residual nonzero!"
print(f"Takagi EGF seed exact check on N={N} terms: PASS (all 0)")

print("\n=== 2. COMMUTATION RULES & OreOp IMPLEMENTATION ===")
f = sp.Function("f")
C = sp.Function("C")
h = sp.Function("h")

def apply_Sa_Di(expr, scale, order):
    d = sp.diff(expr, x, order)
    return d.subs(x, scale * x)

# Rule 2a: (S_a D^i)(S_b D^j) f = b^i S_{ab} D^{i+j} f
for i in range(4):
    for j in range(4):
        lhs = apply_Sa_Di(apply_Sa_Di(f(x), b, j), a, i)
        rhs = (b**i) * apply_Sa_Di(f(x), a * b, i + j)
        assert sp.simplify(lhs - rhs) == 0, f"Rule 2a failed at i={i}, j={j}"
print("Rule 2a: (S_a D^i)(S_b D^j) = b^i S_{ab} D^{i+j} on generic f(x) for i,j in 0..3: PASS")

# Rule 2b: D(C(x) S_a D^i f) = C'(x) S_a D^i f + a C(x) S_a D^{i+1} f
for i in range(4):
    lhs = sp.diff(C(x) * apply_Sa_Di(f(x), a, i), x)
    rhs = sp.diff(C(x), x) * apply_Sa_Di(f(x), a, i) + a * C(x) * apply_Sa_Di(f(x), a, i + 1)
    assert sp.simplify(lhs - rhs) == 0, f"Rule 2b failed at i={i}"
print("Rule 2b: D(C S_a D^i) = C' S_a D^i + a C S_a D^{i+1} on generic f(x), C(x) for i in 0..3: PASS")

# Rule 2c: S_b(C(x) S_a D^i f) = C(bx) S_{ba} D^i f
for i in range(4):
    lhs = (C(x) * apply_Sa_Di(f(x), a, i)).subs(x, b * x)
    rhs = C(b * x) * apply_Sa_Di(f(x), b * a, i)
    assert sp.simplify(lhs - rhs) == 0, f"Rule 2c failed at i={i}"
print("Rule 2c: S_b(C S_a D^i) = S_b(C) S_{ba} D^i on generic f(x), C(x) for i in 0..3: PASS")

# Rule 2d: (C(x) S_a D^i)(h(x) f(x)) = sum_{m=0}^i binom(i,m) C(x) S_a(h^{(m)}) S_a D^{i-m} f
for i in range(4):
    lhs = C(x) * apply_Sa_Di(h(x) * f(x), a, i)
    rhs = sum(sp.binomial(i, m) * C(x) * sp.diff(h(x), x, m).subs(x, a * x) * apply_Sa_Di(f(x), a, i - m) for m in range(i + 1))
    assert sp.simplify(lhs - rhs) == 0, f"Rule 2d failed at i={i}"
print("Rule 2d (right_mul_expr): (C S_a D^i) h = sum binom(i,m) C S_a(h^{(m)}) S_a D^{i-m}: PASS")

# Test ore_engine.OreOp.compose against direct SymPy application on e^{rho x} x^n
def eval_oreop_on_expr(op: oe.OreOp, expr):
    total = sp.Integer(0)
    for (i, sc), er in op.terms.items():
        coeff_sym = sum(e * sp.exp(oe.frac_to_sp(rt) * x) for rt, e in er.terms.items())
        total += coeff_sym * apply_Sa_Di(expr, oe.frac_to_sp(sc), i)
    return sp.simplify(total)

L1 = oe.OreOp({
    (0, Fraction(1, 3)): oe.ExpRat({Fraction(0): x + 1, Fraction(2, 3): sp.Rational(1, 2) / x}),
    (2, Fraction(1, 2)): oe.ExpRat({Fraction(1, 2): x**2 - 3}),
})
L2 = oe.OreOp({
    (1, Fraction(1, 2)): oe.ExpRat({Fraction(1, 3): x + sp.Rational(2, 5)}),
    (0, Fraction(2, 3)): oe.ExpRat({Fraction(0): sp.Rational(3, 7) / (x + 1), Fraction(1, 4): x}),
})
L12 = L1.compose(L2)
test_fn = sp.exp(rho * x) * x**3
direct = eval_oreop_on_expr(L1, eval_oreop_on_expr(L2, test_fn))
composed = eval_oreop_on_expr(L12, test_fn)
assert sp.simplify(direct - composed) == 0, "OreOp.compose mismatch!"
print("ore_engine.OreOp.compose vs direct SymPy application on e^{rho x} x^3: PASS")
