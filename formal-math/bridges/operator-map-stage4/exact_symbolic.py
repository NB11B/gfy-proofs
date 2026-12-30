
"""Exact rational-function and refusal-locus checks for small catalog expressions."""
from fractions import Fraction
from math import gcd
from functools import reduce

VARS = ("a", "b", "x", "t", "n")
ZERO = tuple(0 for _ in VARS)

def const(c):
    c = Fraction(c)
    return {} if c == 0 else {ZERO: c}

def var(v):
    e = [0] * len(VARS); e[VARS.index(v)] = 1
    return {tuple(e): Fraction(1)}

def add(p, q):
    r = dict(p)
    for k, v in q.items():
        w = r.get(k, 0) + v
        if w: r[k] = w
        else: r.pop(k, None)
    return r

def neg(p):
    return {k: -v for k, v in p.items()}

def mul(p, q):
    r = {}
    for k, v in p.items():
        for l, w in q.items():
            m = tuple(a+b for a,b in zip(k,l))
            r[m] = r.get(m, 0) + v*w
    return {k:v for k,v in r.items() if v}

def lead(p):
    return max(p, key=lambda k: (sum(k), k))

def normalize(p):
    if not p: return {}
    c = p[lead(p)]
    return {k:v/c for k,v in p.items()}

def divide(p, q):
    """Divide p by q; return quotient or None if not an exact divisor. Uses a simple
    multivariate division; failure is inconclusive for some choices of divisor."""
    if not q: raise ZeroDivisionError
    if not p: return {}
    p = dict(p); out = {}
    lq = lead(q); cq = q[lq]
    while p:
        lp = lead(p)
        if any(a < b for a,b in zip(lp,lq)):
            return None
        m = tuple(a-b for a,b in zip(lp,lq))
        c = p[lp]/cq
        term = {m:c}
        out = add(out, term)
        p = add(p, neg(mul(term,q)))
    return out

def is_const(p):
    return bool(p) and set(p) == {ZERO}

def gcd_poly(p,q):
    """Find a common divisor by testing each against the other and extracting
    common monomial factors. Sufficient for the small expressions here."""
    if not p: return normalize(q)
    if not q: return normalize(p)
    d = divide(p,q)
    if d is not None: return normalize(q)
    d = divide(q,p)
    if d is not None: return normalize(p)
    # monomial common divisors
    common = tuple(min(min(k[i] for k in p),min(k[i] for k in q)) for i in range(len(VARS)))
    if any(common):
        return {common:Fraction(1)}
    return const(1)

def fraction(n,d):
    if not d: raise ZeroDivisionError
    if not n: return ({},const(1))
    for _ in range(8):
        g=gcd_poly(n,d)
        if is_const(g): break
        n2,d2=divide(n,g),divide(d,g)
        if n2 is None or d2 is None: break
        n,d=n2,d2
    c=d[lead(d)]
    scale=const(1/c)
    return mul(n,scale),mul(d,scale)

def fadd(f,g):
    return fraction(add(mul(f[0],g[1]),mul(g[0],f[1])),mul(f[1],g[1]))

def fneg(f):
    return neg(f[0]),f[1]

def fmul(f,g):
    return fraction(mul(f[0],g[0]),mul(f[1],g[1]))

def factors(p):
    """Group refusal factors: extract monomial factors and absorb powers when
    nearby factors divide one another. Returns a list normalized for display."""
    if not p: return [{}]
    p=normalize(p)
    if is_const(p): return []
    out=[]
    for i in range(len(VARS)):
        m=min(k[i] for k in p)
        if m:
            e=[0]*len(VARS);e[i]=m
            mon={tuple(e):Fraction(1)}
            p=divide(p,mon)
            out.append({tuple(1 if j==i else 0 for j in range(len(VARS))):Fraction(1)})
    if p and not is_const(p):
        out.append(normalize(p))
    return out

def symbolic(node):
    """Return (fraction or None, list of refusal polynomials).
    The expression is refused exactly when at least one refusal polynomial is zero."""
    tag=node[0]
    if tag=="leaf":
        name=node[1]
        if name in VARS: return (var(name),const(1)),[]
        return (const(Fraction(name)),const(1)),[]
    if tag=="u":
        f,r=symbolic(node[2])
        if f is None: return None,r
        op=node[1]
        if op=="half": return fmul(f,(const(Fraction(1,2)),const(1))),r
        if op=="minus": return fneg(f),r
        if op=="sqr": return fmul(f,f),r
        if op=="inv":
            rr=r+factors(f[0])
            if not f[0]: return None,rr
            return fraction(f[1],f[0]),rr
        raise ValueError(op)
    f,r1=symbolic(node[2]); g,r2=symbolic(node[3])
    r=r1+r2
    if f is None or g is None: return None,r
    op=node[1]
    if op=="add": return fadd(f,g),r
    if op=="sub": return fadd(f,fneg(g)),r
    if op=="mul": return fmul(f,g),r
    if op=="avg": return fmul(fadd(f,g),(const(Fraction(1,2)),const(1))),r
    if op=="div":
        rr=r+factors(g[0])
        if not g[0]: return None,rr
        return fraction(mul(f[0],g[1]),mul(f[1],g[0])),rr
    raise ValueError(op)

def key(p):
    return tuple(sorted(normalize(p).items())) if p else ()

def implies_zero(p, qs):
    """Sufficient exact tests that p=0 implies some q in qs is zero."""
    if not p:
        return any(not q for q in qs)
    # If p is a power of one q, or q's ... : p=0 => q=0 if some power of q
    # is divisible? Use: every real zero of p is a zero of q.
    # Test 1: q equals a constant multiple of a divisor? 
    # If p^k divides... better direction:
    # q vanishes whenever p vanishes if p divides q^k.
    for q in qs:
        if not q: return True
        power=const(1)
        for k in range(1,4):
            power=mul(power,q)
            if divide(power,p) is not None:
                return True
    # Collective: p divides a product of powers of several qs.
    prod=const(1)
    for k in range(1,3):
        for q in qs:
            prod=mul(prod,q)
            if len(prod)>2000: return False
        if divide(prod,p) is not None:
            return True
    return False

def same_locus(r1,r2):
    s1={key(p):p for p in r1}
    s2={key(p):p for p in r2}
    if set(s1)==set(s2): return True
    return all(implies_zero(p,list(s2.values())) for p in s1.values()) and \
           all(implies_zero(p,list(s1.values())) for p in s2.values())

def equal_functions(f,g):
    if f is None or g is None: return f is None and g is None
    return mul(f[0],g[1]) == mul(g[0],f[1])

def poly_str(p):
    if not p:return "0"
    terms=[]
    for k in sorted(p,key=lambda z:(sum(z),z),reverse=True):
        c=p[k]; parts=[]
        for v,e in zip(VARS,k):
            if e: parts.append(v if e==1 else f"{v}^{e}")
        mon="*".join(parts)
        if not mon: terms.append(str(c))
        elif c==1: terms.append(mon)
        elif c==-1: terms.append("-"+mon)
        else: terms.append(f"{c}*{mon}")
    return " + ".join(terms).replace("+ -","- ")

def locus_str(r):
    vals=sorted({poly_str(p) for p in r})
    return " or ".join(f"({v})=0" for v in vals) if vals else "never"

def compare(n1,n2):
    f,r=symbolic(n1);g,s=symbolic(n2)
    return equal_functions(f,g),same_locus(r,s)
