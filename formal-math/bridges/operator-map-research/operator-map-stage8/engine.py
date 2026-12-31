"""Enumeration engine for Stage 8 description lengths.

Grammar (levels are cumulative):
  L0  E ::= 1 | x | y | sub(E,E) | mul(E,E) | div(E,E)
  L1  + E ::= J(E) | E∘E          J(f)(x) = ∫_0^x f(t) dt  (y held fixed);
                                   (f∘g)(x) = f(g(x))  (x-slot substitution; y held fixed)
  L2  + E ::= Fix(E, O)            Fix(g, O) = the solution of f = g + O f, i.e. (I − O)^{-1} g
              O ::= Jp(k) (k = 1..4)  |  scale(c, O)  |  oadd(O,O)  |  osub(O,O)
              c ::= a constant L0 expression (no x, no y)
              so O ranges over polynomials Q(J) with zero constant term and constant coefficients.
  L3  + O ::= ocomp(O,O) | Jα(p,q) (J^{p/q}, Riemann–Liouville, 0 < p/q ≤ 3, p,q ≤ 4)
              | oexp(c)  (e^{cJ})  |  Res(O) = (I − O)^{-1}
              + E ::= app(O, E)    apply an operator to a function
Size: every node counts 1 (leaves 1, x, y; each operation; Jp(k) counts k; Jα(p,q) counts 1+p+q;
Fix, app, scale, ocomp, Res, oexp count 1 plus children). Composition ∘ is charged 1 node.
"""
import sys, time, heapq, json
from fractions import Fraction
import mpmath as mp
from catalog import *

mp.mp.dps = 25

# ------------------------------------------------------------------ trees
# tree = (head, children...) ; head in leaves or ops. Operator trees use 'O:' heads.

def size(t):
    h = t[0]
    if h in ("1","x","y"): return 1
    if h == "Jp": return 2*t[1] - 1
    if h == "Ja": return 1 + t[1] + t[2]
    return 1 + sum(size(c) for c in t[1:])

def show(t):
    h = t[0]
    if h in ("1","x","y"): return h
    if h == "Jp": return "J" if t[1] == 1 else "J^%d" % t[1]
    if h == "Ja": return "J^(%d/%d)" % (t[1], t[2])
    if h == "oexp": return "e^(%s·J)" % show(t[1])
    if h == "comp": return "(%s∘%s)" % (show(t[1]), show(t[2]))
    if h == "scale": return "(%s·%s)" % (show(t[1]), show(t[2]))
    if h in ("sub","mul","div","oadd","osub"):
        sym = {"sub":"−","mul":"·","div":"/","oadd":"+","osub":"−"}[h]
        return "(%s%s%s)" % (show(t[1]), sym, show(t[2]))
    if h == "ocomp": return "(%s∘%s)" % (show(t[1]), show(t[2]))
    if h == "Fix": return "Fix(%s; %s)" % (show(t[1]), show(t[2]))
    if h == "Res": return "(I−%s)^-1" % show(t[1])
    if h == "app": return "%s[%s]" % (show(t[1]), show(t[2]))
    return "%s(%s)" % (h, ", ".join(show(c) for c in t[1:]))

# ------------------------------------------------------------------ numeric semantics
# A value is a callable f(x, y) -> mp number or None. x, y are mp numbers.

def safe(fn):
    def g(x, y):
        try:
            v = fn(x, y)
            if v is None: return None
            if isinstance(v, mp.mpc):
                if abs(v.imag) > mp.mpf(10)**(-16): return None
                v = v.real
            if not mp.isfinite(v): return None
            return v
        except Exception:
            return None
    return g

def binop(kind, f, g):
    if kind == "sub": return safe(lambda x,y: None if f(x,y) is None or g(x,y) is None else f(x,y)-g(x,y))
    if kind == "mul": return safe(lambda x,y: None if f(x,y) is None or g(x,y) is None else f(x,y)*g(x,y))
    if kind == "div":
        def d(x,y):
            a, b = f(x,y), g(x,y)
            if a is None or b is None or b == 0: return None
            return a/b
        return safe(d)

def integ_J(f):
    def J(x, y):
        if x == 0: return mp.mpf(0)
        pts = [0, x/2, x]
        v = mp.quad(lambda t: f(t, y) if f(t, y) is not None else mp.nan, pts)
        return v
    return safe(J)

def comp(f, g):
    return safe(lambda x, y: None if g(x,y) is None else f(g(x,y), y))

# Operators: callable Op(f) -> function. Implemented via power series in J where possible,
# but generic numeric approach: represent operator as kernel combination.
# We represent an operator by its action computed through repeated integration with weights.
# For polynomials Q(J) = sum c_k J^k: action = sum c_k J^k f.
# For J^a: RL integral. For e^{cJ}: sum c^n J^n / n!.
# Composition: apply sequentially. Resolvent: Neumann / Picard iteration.

def Jk(f, k, x, y):
    """J^k f (x) via Cauchy formula 1/(k-1)! ∫_0^x (x-t)^{k-1} f(t) dt"""
    if k == 0: return f(x, y)
    if x == 0: return mp.mpf(0)
    def ker(t):
        v = f(t, y)
        if v is None: return mp.nan
        return (x-t)**(k-1) * v
    return mp.quad(ker, [0, x]) / mp.factorial(k-1)

def Jalpha(f, a, x, y):
    if x == 0: return mp.mpf(0)
    def ker(t):
        v = f(t, y)
        if v is None: return mp.nan
        if t == x: return mp.nan if a < 1 else 0
        return (x-t)**(a-1) * v
    # singularity at t = x when a < 1: tanh-sinh handles endpoint singularities
    return mp.quad(ker, [0, x]) / mp.gamma(a)

class Op:
    """Operator represented by a list of terms; each term is ('poly', coeff, k) integer power,
    ('frac', coeff, alpha), or a generic callable action for compositions/resolvents/exponentials."""
    def __init__(self, action, linear=True):
        self.action = action  # action(f) -> function

def op_poly(terms):
    # terms: list of (coeff_value, k)
    def action(f):
        def out(x, y):
            s = mp.mpf(0)
            for c, k in terms:
                v = Jk(f, k, x, y)
                s += c * v
            return s
        return safe(out)
    return action

def op_terms_action(terms):
    """terms: list of (coeff, kind, param) with kind 'int' or 'frac'"""
    def action(f):
        def out(x, y):
            s = mp.mpf(0)
            for c, kind, p in terms:
                v = Jk(f, p, x, y) if kind == "int" else Jalpha(f, p, x, y)
                s += c * v
            return s
        return safe(out)
    return action
