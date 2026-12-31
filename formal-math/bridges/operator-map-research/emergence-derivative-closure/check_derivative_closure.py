import sys
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
from fractions import Fraction as F
from math import factorial
import json
import sympy as sp
from series_ops import make_seeds

N = 36
seeds = make_seeds(N + 5)

def add(*args):
    return [sum((a[n] for a in args), F(0)) for n in range(N)]

def scale(a, c):
    return [c*v for v in a]

def mul(a, b):
    return [sum((a[j]*b[n-j] for j in range(n+1)), F(0)) for n in range(N)]

def mono(k, c=F(1)):
    return [F(c) if n == k else F(0) for n in range(N)]

def ex(r):
    return [F(r)**n / factorial(n) for n in range(N)]

def der(a):
    assert len(a) > N
    return [(n+1)*a[n+1] for n in range(N)]

def deriv(c, k):
    c = list(c)
    for _ in range(k):
        c = [(n+1)*c[n+1] for n in range(len(c)-1)]
    return c[:N]

def dil(a, q):
    return [a[n]*F(q)**n for n in range(N)]

one = mono(0)
u = ex(F(1,2))
u2 = mul(u,u)
f = list(seeds["takagi_egf"].coeffs[:N])
g = deriv(seeds["takagi_egf"].coeffs, 1)
g2 = deriv(seeds["takagi_egf"].coeffs, 2)
x2, x4 = mono(2), mono(4)

base_l = add(mul(x2,f), scale(mul(x2,mul(add(one,u), dil(f,F(1,2)))), F(-1,4)))
base_r = mul(add(one,scale(u,-1)),add(one,scale(u,-1)))
assert base_l == base_r

lhs = mul(x4, add(
    scale(g,8),
    mul(add(u,scale(one,-1)),dil(g,F(1,2))),
    scale(g2,-16),
    mul(add(u,one),dil(g2,F(1,2)))
))
p1 = add(mono(2),mono(1,-6),mono(0,12))
p2 = add(mono(0,-24),mono(1,4))
p3 = add(mono(1,2),mono(0,12))
rhs = scale(add(mul(p1,u2),mul(p2,u),p3),-8)
assert lhs == rhs

X, U = sp.symbols("X U", nonzero=True)
Q = sp.symbols("Q", nonzero=True)
FF, SF = sp.symbols("FF SF")
a = sp.Function("a")(X)
b = sp.Function("b")(X)

# Generic symbolic elimination, valid for every nonconstant a.
# g = a' S(f) + Q a S(g) + b', and f = a S(f) + b.
sg = sp.symbols("sg")
gexpr = sp.diff(a,X)*SF + Q*a*sg + sp.diff(b,X)
recovered = b + a/sp.diff(a,X)*(gexpr - Q*a*sg - sp.diff(b,X))
assert sp.simplify(recovered-SF*a-b) == 0

# Cantor: the same rule gives a homogeneous equation.
v = ex(F(2,3))
cg = deriv(seeds["cantor_egf"].coeffs,1)
chg = deriv(seeds["cantor_egf"].coeffs,2)

# a=(1+v)/2, a/a'=3(1+v)/(2v)
# f = 3(1+v)/(2v) * [g - (1+v)/6 * Sg]
# Differentiate and clear denominators using v.
gS,hS,dgS,dhS,w=sp.symbols("gS hS dgS dhS w")
def Dw(e,qq,r):
    return sp.diff(e,w)*r*w + sp.diff(e,gS)*dgS + sp.diff(e,hS)*qq*dhS

ac=(1+w)/2
rec_c=sp.cancel((ac/(sp.diff(ac,w)*sp.Rational(2,3)*w))*(gS-sp.Rational(1,3)*ac*hS))
eqc=sp.cancel(gS-Dw(rec_c,sp.Rational(1,3),sp.Rational(2,3)))
nc,dc=sp.fraction(eqc)
print("Cantor numerator:",sp.factor(nc))
print("Cantor denominator:",sp.factor(dc))

# Check factorizations of Takagi forcing.
x,u=sp.symbols("x u")
P=u**2*(x**2-6*x+12)+u*(4*x-24)+(2*x+12)
print("Takagi forcing:",sp.factor(P))
print("Takagi coefficients:",sp.collect(sp.expand(P),[u]))

# Evaluate Cantor equation exactly.
poly=sp.expand(nc)
acc=[F(0)]*N
for term in sp.Add.make_args(poly):
    pw=sp.Poly(term,w,gS,hS,dgS,dhS)
    (iw,ig,ih,idg,idh),coef=pw.terms()[0]
    assert iw>=0
    term_s=[F(int(sp.numer(coef)),int(sp.denom(coef)))*z for z in ex(F(2,3)*iw)]
    if ig: term_s=mul(term_s,cg)
    if ih: term_s=mul(term_s,dil(cg,F(1,3)))
    if idg: term_s=mul(term_s,chg)
    if idh: term_s=mul(term_s,dil(chg,F(1,3)))
    acc=add(acc,term_s)
assert all(z==0 for z in acc)
print("Verified Takagi and Cantor on",N,"exact coefficients.")
