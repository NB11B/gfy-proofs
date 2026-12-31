"""Symbolic evaluation of grammar trees. Integration is in the x coordinate, y fixed."""
import sympy as sp

X,Y=sp.symbols("x y",positive=True)

def const(t):
    h=t[0]
    if h=="1": return sp.Integer(1)
    if h=="sub": return const(t[1])-const(t[2])
    if h=="mul": return const(t[1])*const(t[2])
    if h=="div": return const(t[1])/const(t[2])
    raise ValueError(t)

def power(e,a):
    e=sp.expand_power_base(e) if False else e
    # Use fractional formula on sums of monomials when possible
    ee=sp.expand(e)
    out=0
    t=sp.Symbol("_t",positive=True)
    ok=True
    for term in sp.Add.make_args(ee):
        c,p=term.as_coeff_exponent(X)
        if p.is_Rational and not c.has(X) and p>-1:
            if a.is_Integer:
                fac=sp.Integer(1)
                for j in range(1,int(a)+1): fac/=p+j
            else:
                fac=sp.gamma(p+1)/sp.gamma(p+a+1)
            out += c*fac*X**(p+a)
        else:
            ok=False;break
    if ok: return out
    if a==1:
        return sp.integrate(e.subs(X,t),(t,0,X))
    if a.is_Integer:
        r=e
        for _ in range(int(a)): r=power(r,sp.Integer(1))
        return r
    return sp.integrate((X-t)**(a-1)*e.subs(X,t),(t,0,X))/sp.gamma(a)

def apply(o,e):
    h=o[0]
    if h=="Jp": return power(e,sp.Integer(o[1]))
    if h=="Ja": return power(e,sp.Rational(o[1],o[2]))
    if h=="scale": return const(o[1])*apply(o[2],e)
    if h=="oadd": return apply(o[1],e)+apply(o[2],e)
    if h=="osub": return apply(o[1],e)-apply(o[2],e)
    if h=="ocomp": return apply(o[1],apply(o[2],e))
    if h=="Res": return resolve(o[1],e)
    if h=="oexp":
        c=const(o[1])
        # closed form for constant seed
        if not e.has(X):
            return e*sp.besseli(0,2*sp.sqrt(c*X))
        t=sp.Symbol("_t",positive=True)
        ker=sp.sqrt(c/(X-t))*sp.besseli(1,2*sp.sqrt(c*(X-t)))
        return e+sp.integrate(ker*e.subs(X,t),(t,0,X))
    raise ValueError(h)

def resolve(o,g):
    terms={}
    def collect(o,c=1):
        h=o[0]
        if h=="Jp": terms[o[1]]=terms.get(o[1],0)+c
        elif h=="scale": collect(o[2],c*const(o[1]))
        elif h=="oadd": collect(o[1],c);collect(o[2],c)
        elif h=="osub": collect(o[1],c);collect(o[2],-c)
        else: raise ValueError("unsupported resolvent")
    collect(o)
    terms={k:sp.simplify(v) for k,v in terms.items() if sp.simplify(v)!=0}
    if not terms: return g
    m=max(terms)
    f=sp.Function("f")
    lhs=sp.diff(f(X),X,m)-sum(c*sp.diff(f(X),X,m-k) for k,c in terms.items())
    vals={};ics={}
    for j in range(m):
        v=sp.diff(g,X,j).subs(X,0)
        for k,c in terms.items():
            if k<=j: v+=c*vals[j-k]
        vals[j]=v
        ics[sp.diff(f(X),X,j).subs(X,0)]=v
    return sp.dsolve(sp.Eq(lhs,sp.diff(g,X,m)),f(X),ics=ics).rhs

MEMO={}
def ev(t):
    if t in MEMO: return MEMO[t]
    h=t[0]
    if h=="1": r=sp.Integer(1)
    elif h=="x": r=X
    elif h=="y": r=Y
    elif h=="sub": r=ev(t[1])-ev(t[2])
    elif h=="mul": r=ev(t[1])*ev(t[2])
    elif h=="div": r=ev(t[1])/ev(t[2])
    elif h=="J": r=power(ev(t[1]),sp.Integer(1))
    elif h=="comp": r=ev(t[1]).subs(X,ev(t[2]))
    elif h=="Fix": r=resolve(t[2],ev(t[1]))
    elif h=="app": r=apply(t[1],ev(t[2]))
    else: raise ValueError(h)
    MEMO[t]=r
    return r
