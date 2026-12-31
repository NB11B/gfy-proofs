"""Stage 8: description-length search for the 28-function catalog at levels L0..L3.
Exploratory computation only (sympy / mpmath). No Lean.

Size = number of nodes of the syntax tree (every leaf and every operator occurrence counts 1).
"""
import sys, time, itertools
from fractions import Fraction
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
PREC_DIGITS = 18  # signature rounding

# ---------------------------------------------------------------- catalog
UNARY = ["arccos","arcosh","arcsin","arctan","arsinh","artanh","cos","cosh","exp",
         "half","inv","ln","minus","sigma","sin","sinh","sqr","sqrt","tan","tanh"]
BINARY = ["add","avg","div","hypot","logx","mul","pow","sub"]
ALL_OPS = ["add","arccos","arcosh","arcsin","arctan","arsinh","artanh","avg","cos","cosh",
           "div","exp","half","hypot","inv","ln","logx","minus","mul","pow","sigma","sin",
           "sinh","sqr","sqrt","sub","tan","tanh"]

def catalog_value(name, x, y=None):
    try:
        if name == "arccos": return mp.acos(x)
        if name == "arcosh": return mp.acosh(x)
        if name == "arcsin": return mp.asin(x)
        if name == "arctan": return mp.atan(x)
        if name == "arsinh": return mp.asinh(x)
        if name == "artanh": return mp.atanh(x)
        if name == "cos": return mp.cos(x)
        if name == "cosh": return mp.cosh(x)
        if name == "exp": return mp.exp(x)
        if name == "half": return x/2
        if name == "inv": return 1/x
        if name == "ln": return mp.log(x)
        if name == "minus": return -x
        if name == "sigma": return 1/(1+mp.exp(-x))
        if name == "sin": return mp.sin(x)
        if name == "sinh": return mp.sinh(x)
        if name == "sqr": return x*x
        if name == "sqrt": return mp.sqrt(x)
        if name == "tan": return mp.tan(x)
        if name == "tanh": return mp.tanh(x)
        if name == "add": return x+y
        if name == "avg": return (x+y)/2
        if name == "div": return x/y
        if name == "hypot": return mp.sqrt(x*x+y*y)
        if name == "logx": return mp.log(y)/mp.log(x)
        if name == "mul": return x*y
        if name == "pow": return mp.power(x, y)
        if name == "sub": return x-y
    except Exception:
        return None
    raise KeyError(name)

# Sample points. Unary: positive and negative, inside (-1,1) and outside, and >1 for arcosh.
U_POINTS = [Fraction(1,3), Fraction(1,2), Fraction(2,3), Fraction(3,2), Fraction(5,2),
            Fraction(-1,3), Fraction(-1,2), Fraction(-2,3), Fraction(7,5)]
B_POINTS = [(Fraction(1,3),Fraction(1,2)), (Fraction(1,2),Fraction(1,3)), (Fraction(2,3),Fraction(3,4)),
            (Fraction(3,4),Fraction(2,3)), (Fraction(5,4),Fraction(3,2)), (Fraction(3,2),Fraction(5,4)),
            (Fraction(1,2),Fraction(5,2)), (Fraction(5,2),Fraction(1,2)), (Fraction(7,3),Fraction(2,5)),
            (Fraction(-1,3),Fraction(1,2)), (Fraction(2,5),Fraction(-3,4))]

def mpf(fr):
    return mp.mpf(fr.numerator)/fr.denominator

def rnd(v):
    if v is None: return None
    try:
        if isinstance(v, mp.mpc):
            if abs(v.imag) > mp.mpf(10)**(-PREC_DIGITS+4): return None
            v = v.real
        if not mp.isfinite(v): return None
        if abs(v) > mp.mpf(10)**12: return None
        s = mp.nstr(v, PREC_DIGITS, strip_zeros=False)
        if s in ("-0.0", "-0"): s = "0.0"
        # normalize zero
        if abs(v) < mp.mpf(10)**(-PREC_DIGITS+2): s = "0.0"
        return s
    except Exception:
        return None
