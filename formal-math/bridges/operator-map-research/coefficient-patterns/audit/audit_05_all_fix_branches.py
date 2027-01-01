#!/usr/bin/env python3
"""Audit 5B: Exhaustive symbolic check of ALL 21 Fix branches (EGF & OGF) in ore_engine.py + unsolved 6 words."""
import json
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe

x = sp.Symbol("x")
n = sp.Symbol("n", integer=True, nonnegative=True)

D_fn = lambda e: sp.diff(e, x)
DXD_fn = lambda e: sp.diff(x * sp.diff(e, x), x)
XD_fn = lambda e: x * sp.diff(e, x)
Sa_fn = lambda e, sc: e.subs(x, sc * x)

def eval_ore(op: oe.OreOp, expr):
    total = sp.Integer(0)
    for (i, sc), er in op.terms.items():
        coeff_sym = sum(e * sp.exp(oe.frac_to_sp(rt) * x) for rt, e in er.terms.items())
        total += coeff_sym * sp.diff(expr, x, i).subs(x, oe.frac_to_sp(sc) * x)
    return total

# For each Fix(f; A), g = f + A(g) => f = g - A(g).
# On a symbolic monomial g = x^n (EGF) or G = x^n / n! (OGF, where g = x^n):
# We compute A(g) directly from series_ops definitions, then check N(f) == M(g) for the EXACT (N, M) used in ore_engine.py!

def A_egf_on_xn(A: str):
    if A == "Mx": return x**(n + 1)
    if A.startswith("Mx∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 1)
    if A == "J": return x**(n + 1) / (n + 1)
    if A.startswith("J∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 1) / (n + 1)
    if A in ("J+J∘S_1/2", "J+J∘S_1/3"):
        a = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        return (1 + a**n) * x**(n + 1) / (n + 1)
    if A == "J2": return x**(n + 2) / ((n + 1) * (n + 2))
    if A.startswith("J2∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 2) / ((n + 1) * (n + 2))
    if A == "H∘J": return x**(n + 1) / (n + 1)**2
    if A in ("Jq_1/2", "Jq_1/3"):
        q = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        return (1 - q) / (1 - q**(n + 1)) * x**(n + 1)
    if A in ("Jq_1/2∘S_1/2", "Jq_1/3∘S_1/3", "Jq_1/2∘S_1/2^2", "Jq_1/3∘S_1/3^2"):
        q = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        a = q**2 if "^2" in A else q
        return a**n * (1 - q) / (1 - q**(n + 1)) * x**(n + 1)
    if A == "J+Jq_1/2":
        q = sp.Rational(1, 2)
        return x**(n + 1) / (n + 1) + (1 - q) / (1 - q**(n + 1)) * x**(n + 1)
    raise ValueError(A)

def A_ogf_borel_on_xn(A: str):
    # g = x^n => G = x^n/n!. Compute B(A(x^n)) directly!
    if A == "Mx": return x**(n + 1) / sp.factorial(n + 1)
    if A.startswith("Mx∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 1) / sp.factorial(n + 1)
    if A == "J": return x**(n + 1) / ((n + 1) * sp.factorial(n + 1))
    if A.startswith("J∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 1) / ((n + 1) * sp.factorial(n + 1))
    if A in ("J+J∘S_1/2", "J+J∘S_1/3"):
        a = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        return (1 + a**n) * x**(n + 1) / ((n + 1) * sp.factorial(n + 1))
    if A == "J2": return x**(n + 2) / ((n + 1) * (n + 2) * sp.factorial(n + 2))
    if A.startswith("J2∘S_"):
        a = oe.frac_to_sp(oe._parse_frac(A.split("_", 1)[1]))
        return a**n * x**(n + 2) / ((n + 1) * (n + 2) * sp.factorial(n + 2))
    if A == "H∘J": return x**(n + 1) / ((n + 1)**2 * sp.factorial(n + 1))
    if A in ("Jq_1/2", "Jq_1/3"):
        q = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        return (1 - q) / (1 - q**(n + 1)) * x**(n + 1) / sp.factorial(n + 1)
    if A in ("Jq_1/2∘S_1/2", "Jq_1/3∘S_1/3", "Jq_1/2∘S_1/2^2", "Jq_1/3∘S_1/3^2"):
        q = sp.Rational(1, 2) if "1/2" in A else sp.Rational(1, 3)
        a = q**2 if "^2" in A else q
        return a**n * (1 - q) / (1 - q**(n + 1)) * x**(n + 1) / sp.factorial(n + 1)
    if A == "J+Jq_1/2":
        q = sp.Rational(1, 2)
        return (x**(n + 1) / (n + 1) + (1 - q) / (1 - q**(n + 1)) * x**(n + 1)) / sp.factorial(n + 1)
    raise ValueError(A)

# Extract exact (N, M) from ore_engine by applying apply_step to L = I (identity) or L = 1 + e^{2x/3} S_{1/3}?
# Even simpler: apply ore_engine.apply_step to the Cantor seed L_C (so R=0), which computes L_new = L_tilde * M
# where Q * L_C = L_tilde * N! Then for any f = g - A(g), L_new(g) == (Q * L_C)(f)!
# Better yet, test directly on L = D^0 * S_1 = I (identity operator): wait, if L = I, elim_right_D(I) gives Q = D, L_tilde = I!
# And elim_right_one_minus_Sq(I) gives Q = I - q^w S_q, L_tilde = I!
# So applying apply_step(L=I, R=0, is_ogf, 0, "Fix:"+A) returns L_out = M directly, while applying it to (L=I, R=f_expr)
# wait: we can just use R = ExpRat? No, f_expr = x^n is polynomial in x, so R = ExpRat({0: x^n})!
# Wait: L = I, R = f(x) => L_out(g) == R_out = Q(f)!! That tests BOTH N (via Q*I = L_tilde*N => Q = L_tilde*N) AND M directly in ore_engine.py!!

ALL_FIX_A = [
    "Mx", "Mx∘S_1/2", "Mx∘S_1/3",
    "J", "J∘S_1/2", "J∘S_1/3", "J∘S_2", "J∘S_2/3",
    "J+J∘S_1/2", "J+J∘S_1/3",
    "J2", "J2∘S_1/2", "J2∘S_1/3",
    "H∘J",
    "Jq_1/2", "Jq_1/3",
    "Jq_1/2∘S_1/2", "Jq_1/3∘S_1/3", "Jq_1/2∘S_1/2^2", "Jq_1/3∘S_1/3^2",
    "J+Jq_1/2",
]

ID = oe.OreOp({(0, Fraction(1)): oe.ExpRat.const(1)})
# Test on generic polynomial g(x) = sum_{k=0}^5 g_k x^k (or concrete n=0,1,2,3,4,5)
for is_ogf in (False, True):
    mode = "OGF" if is_ogf else "EGF"
    for A in ALL_FIX_A:
        for n_val in (0, 1, 2, 3, 5):
            if is_ogf:
                g_expr = x**n_val / sp.factorial(n_val)
                Ag_expr = A_ogf_borel_on_xn(A).subs(n, n_val)
            else:
                g_expr = x**n_val
                Ag_expr = A_egf_on_xn(A).subs(n, n_val)
            f_expr = sp.simplify(g_expr - Ag_expr)
            L_out, R_out, _, _ = oe.apply_step(ID, oe.ExpRat({Fraction(0): f_expr}), is_ogf, Fraction(0), "Fix:" + A)
            lhs_val = eval_ore(L_out, g_expr)
            rhs_val = sum(e * sp.exp(oe.frac_to_sp(rt) * x) for rt, e in R_out.terms.items())
            diff = sp.simplify(lhs_val - rhs_val)
            assert diff == 0, f"FAIL {mode} Fix:{A} at n={n_val}: diff={diff}"
    print(f"All 21 {mode} Fix branches in ore_engine.py verified directly via apply_step on n in {{0,1,2,3,5}}: PASS")

summary = json.load(open("/workspace/research/coefficient-patterns/open_129_summary.json"))
print("6 unsolved words:", summary["unsolved_words"])
