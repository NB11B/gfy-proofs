#!/usr/bin/env python3
"""Symbolic verification of operator-on-operator compositions, commutators, and conjugations."""
import sympy as sp

x, t, u, s = sp.symbols("x t u s", positive=True)
p, q = sp.symbols("p q", positive=True)
a, b = sp.symbols("a b", positive=True)
alpha, beta = sp.symbols("alpha beta", positive=True)
n = sp.symbols("n", integer=True, positive=True)

# Concrete test functions that separate operators cleanly:
# f(x) = x**p (with p > 0 so f(0) = 0, and p > 1 when needed)
# Also test with f(x) = x**p + c0 to detect boundary/evaluation-at-0 terms E_0!
c0 = sp.Symbol("c0")
f_gen = x**p + c0
f_zero = x**p  # vanishes at 0

def J(expr, var=x):
    return sp.integrate(expr.subs(var, t), (t, 0, var))

def Ja(expr, order, var=x):
    # Riemann-Liouville on linear combinations of powers x**r (r > -1)
    expr_exp = sp.expand(expr)
    terms = sp.Add.make_args(expr_exp)
    res = 0
    for term in terms:
        indep, dep = term.as_independent(var, as_Add=False)
        dep = sp.powsimp(dep)
        if dep == 1:
            power = sp.Integer(0)
        elif dep == var:
            power = sp.Integer(1)
        elif dep.is_Pow and dep.base == var:
            power = dep.exp
        else:
            raise ValueError(f"Unsupported term in Ja: {term} (dep={dep})")
        # J^alpha (x^r) = Gamma(r+1)/Gamma(r+alpha+1) * x**(r+alpha)
        res += indep * sp.gamma(power + 1) / sp.gamma(power + order + 1) * var**(power + order)
    return sp.simplify(res)

def D(expr, var=x):
    return sp.diff(expr, var)

def Mx(expr, var=x):
    return var * expr

def Sa(expr, scale=a, var=x):
    return expr.subs(var, scale * var)

def L(expr, var=x):
    return expr.subs(var, sp.exp(var))

def Linv(expr, var=x):
    return expr.subs(var, sp.log(var))

def theta(expr, var=x):
    return var * sp.diff(expr, var)

def H(expr, var=x):
    # Hadamard integral from 0: int_0^x f(t)/t dt (valid when f(0)=0)
    return sp.integrate(sp.powsimp(sp.expand_power_base(expr.subs(var, t), force=True) / t, force=True), (t, 0, var), conds="none")

def H1(expr, var=x):
    # Hadamard integral from 1: int_1^x f(t)/t dt = L^{-1} J L
    return sp.integrate(sp.powsimp(sp.expand_power_base(expr.subs(var, t), force=True) / t, force=True), (t, 1, var), conds="none")

def check(name, lhs, rhs):
    diff = sp.simplify(sp.gammasimp(lhs - rhs))
    ok = (diff == 0)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + ("" if ok else f"  --> diff = {diff}"))
    if not ok:
        raise AssertionError(f"Failed: {name}, diff={diff}")

print("=== 1. Core Commutators & Compositions on x^p + c0 (or x^p) ===")
# [D, M_x] = I
check("[D, M_x] = I", D(Mx(f_gen)) - Mx(D(f_gen)), f_gen)

# D J = I, J D = I - E_0, [D, J] = E_0
check("D J = I", D(J(f_gen)), f_gen)
check("J D = I - E_0", J(D(f_gen)), f_gen - c0)
check("[D, J] = E_0", D(J(f_gen)) - J(D(f_gen)), c0)

# [M_x, J] = J^2  <=>  [J, M_x] = -J^2
check("[M_x, J] = J^2", Mx(J(f_gen)) - J(Mx(f_gen)), J(J(f_gen)))
check("[J, M_x] = -J^2", J(Mx(f_gen)) - Mx(J(f_gen)), -J(J(f_gen)))

# [M_x, J^alpha] = alpha * J^(alpha+1)
check("[M_x, J^a] = a J^(a+1)", Mx(Ja(f_gen, alpha)) - Ja(Mx(f_gen), alpha), alpha * Ja(f_gen, alpha + 1))

# Semigroup J^alpha J^beta = J^(alpha+beta)
check("J^a J^b = J^(a+b)", Ja(Ja(f_gen, beta), alpha), Ja(f_gen, alpha + beta))

# D J^alpha = J^(alpha-1) for alpha > 1
check("D J^(a+1) = J^a", D(Ja(f_gen, alpha + 1)), Ja(f_gen, alpha))
# J^alpha D = J^(alpha-1) - c0 * x^(alpha-1)/Gamma(alpha)  (for alpha > 1)
check("J^(a+1) D = J^a - E_0 x^a/Gamma(a+1)", Ja(D(f_gen), alpha + 1), Ja(f_gen, alpha) - c0 * x**alpha / sp.gamma(alpha + 1))

# Dilation S_a relations
check("S_a S_b = S_(ab)", Sa(Sa(f_gen, b), a), Sa(f_gen, a * b))
check("D S_a = a S_a D", D(Sa(f_gen, a)), a * Sa(D(f_gen), a))
check("M_x S_a = a^{-1} S_a M_x", Mx(Sa(f_gen, a)), a**(-1) * Sa(Mx(f_gen), a))
check("J S_a = a^{-1} S_a J", J(Sa(f_gen, a)), a**(-1) * Sa(J(f_gen), a))
check("J^alpha S_a = a^{-alpha} S_a J^alpha", Ja(Sa(f_gen, a), alpha), a**(-alpha) * Sa(Ja(f_gen, alpha), a))
check("[theta, S_a] = 0", theta(Sa(f_gen, a)) - Sa(theta(f_gen), a), 0)
check("[H, S_a] = 0", H(Sa(f_zero, a)) - Sa(H(f_zero), a), 0)

# Euler operator theta = M_x D grading
check("[theta, M_x] = M_x", theta(Mx(f_gen)) - Mx(theta(f_gen)), Mx(f_gen))
check("[theta, D] = -D", theta(D(f_gen)) - D(theta(f_gen)), -D(f_gen))
check("[theta, J] = J", theta(J(f_gen)) - J(theta(f_gen)), J(f_gen))
check("[theta, J^alpha] = alpha J^alpha", theta(Ja(f_gen, alpha)) - Ja(theta(f_gen), alpha), alpha * Ja(f_gen, alpha))
check("theta J = M_x", theta(J(f_gen)), Mx(f_gen))
check("J theta = M_x - J", J(theta(f_gen)), Mx(f_gen) - J(f_gen))

# Hadamard integral H
check("theta H = I (on x^p)", theta(H(f_zero)), f_zero)
check("H theta = I (on x^p)", H(theta(f_zero)), f_zero)
check("H M_x = J", H(Mx(f_gen)), J(f_gen))
check("J H = M_x H - J", J(H(f_zero)), Mx(H(f_zero)) - J(f_zero))
check("[H, M_x] = -J H", H(Mx(f_zero)) - Mx(H(f_zero)), -J(H(f_zero)))
check("D H = M_x^{-1} (on x^p)", D(H(f_zero)), f_zero / x)
check("H D = M_x^{-1} - ... -> check (H D)(x^p) = p/(p-1) x^{p-1}", H(D(x**(p+1))), (p+1)/p * x**p)

# Log/exp conjugations L and L^{-1}
check("L^{-1} D L = theta", Linv(D(L(f_gen))), theta(f_gen))
check("L^{-1} J L = H_1", Linv(J(L(f_gen))), H1(f_gen))
check("L S_a L^{-1} = T_{ln a}", L(Sa(Linv(x**p), a)), (x + sp.log(a))**p)
check("L M_x L^{-1} = M_{e^x}", L(Mx(Linv(x**p))), sp.exp(x) * x**p)
check("L^{-1} M_x L = M_{ln x}", Linv(Mx(L(f_gen))), sp.log(x) * f_gen)
check("L D L^{-1} = e^{-x} D", L(D(Linv(x**p))), sp.exp(-x) * D(x**p))

print("\n=== 2. Mellin Transform Intertwining (tested on f(x) = e^{-x}) ===")
# f(x) = e^{-x}, Mellin M[e^{-x}](s) = Gamma(s) for Re(s) > 0
f_m = sp.exp(-x)
M_f = lambda sv: sp.gamma(sv)

def mellin(expr, sv):
    return sp.integrate(x**(sv - 1) * expr, (x, 0, sp.oo), conds="none")

check("M[e^{-x}](s) = Gamma(s)", mellin(f_m, s), sp.gamma(s))
check("M S_a = a^{-s} M", mellin(Sa(f_m, a), s), a**(-s) * M_f(s))
check("M theta = -s M", mellin(theta(f_m), s), -s * M_f(s))
check("M M_x = T_1 M", mellin(Mx(f_m), s), M_f(s + 1))
check("M D = -(s-1) T_{-1} M", mellin(D(f_m), s + 1), -s * M_f(s))

# For J and H, test on f(x) = x^2 e^{-x} with s in (-2, -1) or Weyl integral W^alpha
# Specifically test J(e^{-x}) = 1 - e^{-x} for -1 < Re(s) < 0:
s_neg = sp.Symbol("s_neg", negative=True)
# M[J(e^{-x})](s) = int_0^oo x^{s-1} (1 - e^{-x}) dx = Gamma(s) for -1 < Re(s) < 0 (Wait: -Gamma(s+1)/s = -Gamma(s)!)
# Wait: Gamma(s+1) = s Gamma(s), so -1/s * Gamma(s+1) = -Gamma(s). Let's check with s = -1/2!
val_J = sp.integrate(x**(sp.Rational(-1,2) - 1) * (1 - sp.exp(-x)), (x, 0, sp.oo))
check("M J = -1/s T_1 M at s=-1/2 on e^{-x}", val_J, -1 / sp.Rational(-1,2) * sp.gamma(sp.Rational(-1,2) + 1))

# Test M H = -1/s M at s=-1/2 on f(x) = x e^{-x} (so H f = int_0^x e^{-t} dt = 1 - e^{-x}, M[f](s) = Gamma(s+1))
val_H = sp.integrate(x**(sp.Rational(-1,2) - 1) * (1 - sp.exp(-x)), (x, 0, sp.oo))
check("M H = -1/s M at s=-1/2 on x e^{-x}", val_H, -1 / sp.Rational(-1,2) * sp.gamma(sp.Rational(-1,2) + 1))

# Test M J^alpha = Gamma(1-s-alpha)/Gamma(1-s) T_alpha M at s = -3/2, alpha = 1/2 on f(x) = x e^{-x}
# First compute J^{1/2}(x e^{-x})? Easier: test on f(x) = e^{-x} with s = -3/2, alpha = 1/2?
# Better: test on compactly supported f(x) = (1 - x) on [0,1] for s = -3/2? Wait, J^alpha f(x) ~ const * x^{alpha-1} as x->oo.
# For f(x) = e^{-x} - e^{-2x} or x e^{-x}: let's verify the beta-function kernel identity directly!
# int_t^oo x^{s-1} (x-t)^{alpha-1} dx = t^{s+alpha-1} Gamma(1-s-alpha)Gamma(alpha)/Gamma(1-s)
# Check at s = -3/2, alpha = 1/2, t = 1:
s_val = sp.Rational(-3, 2)
a_val = sp.Rational(1, 2)
kernel_int = sp.integrate(x**(s_val - 1) * (x - 1)**(a_val - 1), (x, 1, sp.oo))
check("Mellin-J^alpha kernel at s=-3/2, alpha=1/2", kernel_int / sp.gamma(a_val), sp.gamma(1 - s_val - a_val) / sp.gamma(1 - s_val))

# Also verify M[ln(x) * f(x)](s) = D_s M[f](s)
check("M M_{ln x} = D_s M", mellin(sp.log(x) * f_m, s), sp.diff(sp.gamma(s), s))

print("\nALL OPERATOR IDENTITIES PASSED!")
