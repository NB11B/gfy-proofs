"""Symbolic semantics for Stage 8 expressions (sympy), with numeric lambdify for signatures."""
import sympy as sp
import mpmath as mp
from fractions import Fraction

X, Y = sp.symbols("x y", real=True)
T = sp.symbols("_t", real=True)

def tree_to_sympy(t, level_ops=None):
    h = t[0]
    if h == "1": return sp.Integer(1)
    if h == "x": return X
    if h == "y": return Y
    if h == "sub": return tree_to_sympy(t[1]) - tree_to_sympy(t[2])
    if h == "mul": return tree_to_sympy(t[1]) * tree_to_sympy(t[2])
    if h == "div": return tree_to_sympy(t[1]) / tree_to_sympy(t[2])
    if h == "J":
        f = tree_to_sympy(t[1])
        return sp.integrate(f.subs(X, T), (T, 0, X))
    if h == "comp":
        f = tree_to_sympy(t[1]); g = tree_to_sympy(t[2])
        return f.subs(X, g)
    raise ValueError(h)
