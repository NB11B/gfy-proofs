"""Structured bounded search for L2 and L3.
Candidates are screened by exact Taylor/Puiseux coefficients; final witnesses are verified in verify.py.
"""
import sys, time, json, itertools, signal
from fractions import Fraction
import sympy as sp
from catalog import ALL_OPS, UNARY, BINARY
from engine import size, show

X, Y = sp.symbols("x y", positive=True)
LEVEL = int(sys.argv[1])
LIMIT_TIME = 240
t0 = time.time()
N = 10

class TO(Exception): pass
def handler(*a): raise TO()
signal.signal(signal.SIGALRM, handler)

O = ("1",); x = ("x",); y = ("y",)
def sub(a,b): return ("sub",a,b)
def mul(a,b): return ("mul",a,b)
def div(a,b): return ("div",a,b)
def J(a): return ("J",a)
def comp(a,b): return ("comp",a,b)
def Fix(g,o): return ("Fix",g,o)
def app(o,g): return ("app",o,g)

def load_level(l, arity):
    try:
        d = json.load(open("result_L%d_%s.json" % (l, arity)))
    except FileNotFoundError:
        return {}
    return d.get("found", {})

# Exact series: exponent (Fraction) -> coefficient (sympy expr, may contain y)
def coeffs_add(a,b,s=1):
    out=dict(a)
    for k,v in b.items():
        out[k]=sp.simplify(out.get(k,0)+s*v) if not isinstance(v, sp.Rational) else out.get(k,0)+s*v
        if out[k]==0: del out[k]
    return out

def trunc(a):
    return {k:v for k,v in a.items() if k < N and v != 0}

def smul(a,b):
    out={}
    for i,u in a.items():
        for j,v in b.items():
            k=i+j
            if k<N:
                out[k]=out.get(k,0)+u*v
    return {k:sp.expand(v) for k,v in out.items() if sp.expand(v)!=0}

def sinv(a):
    if not a: raise ZeroDivisionError
    ks=sorted(a); m=ks[0]
    c=a[m]
    # a = c x^m (1 + r)
    r={k-m: v/c for k,v in a.items() if k!=m}
    inv={Fraction(0):sp.Integer(1)}
    term=dict(inv)
    for _ in range(1, 2*N+1):
        if not term: break
        term={k:-v for k,v in smul(term,r).items()}
        inv=coeffs_add_fast(inv,term)
    out={k-m: sp.expand(v/c) for k,v in inv.items()}
    return trunc(out)

def coeffs_add_fast(a,b,s=1):
    out=dict(a)
    for k,v in b.items():
        nv=out.get(k,0)+s*v
        if isinstance(nv,sp.Basic) and nv.has(sp.gamma): nv=sp.expand(nv)
        elif isinstance(nv,sp.Basic) and nv.has(Y): nv=sp.expand(nv)
        if nv==0: out.pop(k,None)
        else: out[k]=nv
    return out

def frac_exp(c):
    return sp.simplify(c)

def apply_power(a, alpha):
    out={}
    for k,v in a.items():
        if k <= -1: raise ValueError("nonintegrable")
        nk=k+alpha
        if nk >= N: continue
        if isinstance(alpha,int) or alpha.denominator==1:
            ai=int(alpha)
            fac=sp.Integer(1)
            for j in range(1,ai+1):
                fac /= (sp.Rational(k.numerator,k.denominator)+j)
        else:
            al=sp.Rational(alpha.numerator,alpha.denominator)
            kk=sp.Rational(k.numerator,k.denominator)
            fac=sp.gamma(kk+1)/sp.gamma(kk+al+1)
        nv=v*fac
        out[nk]=nv
    return out

def opapply(o,a):
    h=o[0]
    if h=="Jp": return apply_power(a,Fraction(o[1]))
    if h=="Ja": return apply_power(a,Fraction(o[1],o[2]))
    if h=="scale":
        c=const_value(o[1])
        return {k:c*v for k,v in opapply(o[2],a).items()}
    if h in ("oadd","osub"):
        return coeffs_add_fast(opapply(o[1],a),opapply(o[2],a), -1 if h=="osub" else 1)
    if h=="ocomp": return opapply(o[1],opapply(o[2],a))
    if h=="oexp":
        c=const_value(o[1]); out=dict(a); cur=dict(a)
        for n in range(1,N):
            cur=apply_power(cur,Fraction(1))
            if not cur: break
            out=coeffs_add_fast(out,{k:c**n*v/sp.factorial(n) for k,v in cur.items()})
        return out
    if h=="Res": return resolve(o[1],a)
    raise ValueError(h)

def resolve(o,g):
    out=dict(g); cur=dict(g)
    for n in range(1,2*N+1):
        cur=opapply(o,cur)
        if not cur: break
        out=coeffs_add_fast(out,cur)
        if len(out)>40: raise ValueError("too many terms")
    else:
        raise ValueError("series did not truncate")
    return out

def const_value(t):
    h=t[0]
    if h=="1": return sp.Integer(1)
    if h=="sub": return const_value(t[1])-const_value(t[2])
    if h=="mul": return const_value(t[1])*const_value(t[2])
    if h=="div": return const_value(t[1])/const_value(t[2])
    raise ValueError(h)

CACHE = {}
def ser(t):
    if t in CACHE: return CACHE[t]
    v = _ser(t)
    CACHE[t]=v
    return v

def _ser(t):
    h=t[0]
    if h=="1": return {Fraction(0):sp.Integer(1)}
    if h=="x": return {Fraction(1):sp.Integer(1)}
    if h=="y": return {Fraction(0):Y}
    if h=="J": return apply_power(ser(t[1]),Fraction(1))
    if h=="Fix": return resolve(t[2],ser(t[1]))
    if h=="app": return opapply(t[1],ser(t[2]))
    if h in ("sub","mul","div"):
        a,b=ser(t[1]),ser(t[2])
        if h=="sub": return coeffs_add_fast(a,b,-1)
        if h=="mul": return smul(a,b)
        return smul(a,sinv(b))
    if h=="comp":
        return compose(t[1],t[2])
    raise ValueError(h)

def compose(f,g):
    # Compose symbolic closed forms is done in verify; for series, only g with g(0)=0.
    a=ser(f); b=ser(g)
    if not b: return dict((k,v) for k,v in a.items() if k==0)
    m=min(b)
    if m<=0: raise ValueError("inner function not zero at origin")
    out={}
    for k,v in sorted(a.items()):
        if k.denominator != 1: raise ValueError("fractional outer series")
        if k<0: raise ValueError("negative power")
        p={Fraction(0):sp.Integer(1)}
        for _ in range(int(k)):
            p=smul(p,b)
            if not p: break
        out=coeffs_add_fast(out,{e:v*c for e,c in p.items()})
    return out

def key(a):
    return tuple((k, str(a[k])) for k in sorted(a))

def target_expr(n):
    return {
    "add":X+Y,"arccos":sp.acos(X),"arcosh":sp.acosh(X),"arcsin":sp.asin(X),"arctan":sp.atan(X),
    "arsinh":sp.asinh(X),"artanh":sp.atanh(X),"avg":(X+Y)/2,"cos":sp.cos(X),"cosh":sp.cosh(X),
    "div":X/Y,"exp":sp.exp(X),"half":X/2,"hypot":sp.sqrt(X**2+Y**2),"inv":1/X,"ln":sp.log(X),
    "logx":sp.log(Y)/sp.log(X),"minus":-X,"mul":X*Y,"pow":X**Y,"sigma":1/(1+sp.exp(-X)),
    "sin":sp.sin(X),"sinh":sp.sinh(X),"sqr":X**2,"sqrt":sp.sqrt(X),"sub":X-Y,
    "tan":sp.tan(X),"tanh":sp.tanh(X)}[n]

def target_key(n):
    try:
        s=sp.series(target_expr(n),X,0,N).removeO()
    except Exception:
        return None
    d={}
    for term in sp.Add.make_args(sp.expand(s)):
        c,p=term.as_coeff_exponent(X)
        if not p.is_Rational: return None
        d[Fraction(int(p.p),int(p.q))]=c
    # analytic or Laurent only; skip ln-containing targets
    if any(v.has(sp.log) for v in d.values()): return None
    return key(d)

def main():
    best={}
    def offer(n,t,source):
        s=size(t)
        if n not in best or s<best[n]["size"]:
            best[n]={"size":s,"expr":show(t),"tree":repr(t),"source":source}

    # inherit lower-level witnesses
    for arity in ("unary","binary"):
        for l in range(LEVEL):
            for n,v in load_level(l,arity).items():
                if l==1 and arity=="binary" and n=="avg" and v["size"]>9:
                    continue
                offer(n,eval(v["tree"]) if "tree" in v else parse_infix(v["expr"]), "inherited from L%d"%l)

    # constants
    Z=sub(O,O); M=sub(Z,O)
    two=sub(O,M)
    consts=[O,M,two,div(O,two),sub(Z,two)]
    # div(1, two): 1 + 7 =? two is 7 nodes -> 9. ok

    seeds=[O,x,y,div(O,x),mul(x,x),mul(J(x),O),sub(Z,x),J(x),div(O,sub(O,mul(x,x))),
           sub(x,O),div(O,sub(O,x))]
    seeds += [consts[2]]

    def scaled(c,op):
        return op if c==O else ("scale",c,op)

    ops2=[]
    for k in range(1,5):
        for c in consts:
            ops2.append(scaled(c,("Jp",k)))
    for k1 in range(1,3):
        for k2 in range(1,3):
            ops2.append(("oadd",("Jp",k1),("Jp",k2)))
            ops2.append(("osub",("Jp",k1),("Jp",k2)))
            ops2.append(("osub",("Jp",k1),scaled(M,("Jp",k2))))

    cands=[]
    for g in seeds:
        for q in ops2:
            if size(Fix(g,q))<=18:
                cands.append(Fix(g,q))

    if LEVEL>=3:
        ops3=list(ops2)
        fracs=[]
        for q in (2,3,4):
            for p in range(1,4):
                if Fraction(p,q).denominator==q:
                    fracs.append(("Ja",p,q))
        ops3 += fracs
        exps=[]
        for c in consts:
            exps.append(("oexp",c))
        ops3 += exps
        baseops=[("Jp",1),("Jp",2),("Ja",1,2),("oexp",O)]
        for a in baseops:
            for b in baseops:
                ops3.append(("ocomp",a,b))
        for q in ops2:
            ops3.append(("Res",q))
        for f in fracs[:3]:
            ops3.append(("Res",f))
            cands.append(Fix(O,f))
        for e in exps:
            # e^{cJ} contains identity; Fix not used for it
            pass
        for g in seeds:
            for op in ops3:
                t=app(op,g)
                if size(t)<=18:
                    cands.append(t)

    # compute series, dedupe by exact key
    pool={}
    targets={}
    for n in ALL_OPS:
        tk=target_key(n)
        if tk is not None: targets[n]=tk

    sig_of={}
    def add(t):
        try:
            signal.setitimer(signal.ITIMER_REAL,2)
            a=ser(t)
            k=key(a)
        except Exception:
            return
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
        if k in pool and size(pool[k])<=size(t): return
        pool[k]=t
        for n,tk in targets.items():
            if k==tk:
                offer(n,t,"structured L%d"%LEVEL)

    for s in [O,x,y]: add(s)
    for s in seeds: add(s)
    for l in [best[n] for n in list(best)]:
        add(eval(l["tree"]))

    cands.sort(key=size)
    for t in cands:
        if time.time()-t0>LIMIT_TIME:
            print("time limit in core enumeration",flush=True); break
        add(t)
    print("core candidates",len(cands),"pool",len(pool),"found",sorted(best), "time",int(time.time()-t0),flush=True)

    # structural combinations over a small set of recognized functions
    small=[O,x,y,sub(O,x),sub(x,O),mul(x,x),sub(Z,x),sub(O,mul(x,x)),
           sub(O,sub(Z,mul(x,x))),sub(O,sub(Z,x))]

    def combine_round():
        known=[]
        for n,v in best.items():
            known.append(eval(v["tree"]))
        # include core exp-like and root-like values
        extra=[]
        for k,t in pool.items():
            if t[0] in ("Fix","app") and size(t)<=11:
                extra.append(t)
        extra.sort(key=size)
        extra=extra[:15]
        base=[]
        seen=set()
        for t in known+extra:
            if t not in seen:
                seen.add(t); base.append(t)

        def gen():
            for a in base:
                yield J(a)
                for b in small+[O,two,div(O,two)]:
                    yield comp(a,b)
                    yield comp(b,a)
                    for op in (sub,mul,div):
                        yield op(a,b)
                        yield op(b,a)
            for a in base:
                for b in known:
                    if a==b: continue
                    yield comp(a,b)
                    for op in (sub,mul,div):
                        yield op(a,b)
            # normalize fractional powers by their value at 1
            for a in base:
                if a[0]=="app" and a[1][0]=="Ja":
                    yield div(a,comp(a,O))
        gs=list(gen())
        gs.sort(key=size)
        for t in gs:
            if time.time()-t0>LIMIT_TIME:
                print("time limit in combinations",flush=True); return
            add(t)
        print("combined",len(gs),"pool",len(pool),"found",sorted(best),"time",int(time.time()-t0),flush=True)

    for _ in range(3):
        before={n:v["size"] for n,v in best.items()}
        combine_round()
        after={n:v["size"] for n,v in best.items()}
        if before==after or time.time()-t0>LIMIT_TIME: break

    # Additional targeted constructions for non-analytic-at-zero targets;
    # verified later by verify.py.
    def get(n):
        return eval(best[n]["tree"]) if n in best else None
    additional=[]
    for rnd_i in range(2):
        E=get("exp"); L=get("ln"); S=get("sqrt")
        if E is not None:
            # exp(-x)
            neg=sub(Z,x)
            add(comp(E,neg))
        if L is not None:
            offer("logx",div(comp(L,y),L),"derived combination L%d"%LEVEL)
            if E is not None:
                offer("pow",comp(E,mul(L,y)),"derived combination L%d"%LEVEL)
        if S is not None:
            offer("hypot",comp(S,sub(mul(x,x),sub(Z,mul(y,y)))),"derived combination L%d"%LEVEL)
        if S is not None and L is not None:
            # arcosh x = ln(x + sqrt(x^2-1))
            r=comp(S,sub(mul(x,x),O))
            offer("arcosh",comp(L,sub(x,sub(Z,r))),"derived combination L%d"%LEVEL)
        AS=get("arcsin")
        if AS is not None:
            offer("arccos",sub(comp(AS,O),AS),"derived combination L%d"%LEVEL)

    # pass constructed values through pool and repeat combinations once
    for n,v in list(best.items()):
        pass
    if time.time()-t0<LIMIT_TIME:
        combine_round()

    out={"level":LEVEL,"found":best,"missing":[n for n in ALL_OPS if n not in best],
         "core_candidates":len(cands),"pool":len(pool)}
    json.dump(out,open("result_L%d.json"%(LEVEL),"w"),indent=1,ensure_ascii=False)
    for n in ALL_OPS:
        if n in best: print(n,best[n]["size"],best[n]["expr"],flush=True)
        else: print(n,"missing",flush=True)

def parse_infix(s):
    s=s.replace("−","-").replace("·","*")
    toks=[]; i=0
    while i<len(s):
        c=s[i]
        if c in "xy1()+-*/":
            toks.append(c)
        elif c.isspace(): pass
        else: raise ValueError(s)
        i+=1
    pos=0
    def parse():
        nonlocal pos
        c=toks[pos]; pos+=1
        if c in ("x","y","1"): return (c,)
        if c=="(":
            a=parse(); op=toks[pos]; pos+=1; b=parse()
            assert toks[pos]==")"; pos+=1
            return ({"-":"sub","*":"mul","/":"div"}[op],a,b)
        raise ValueError(s)
    return parse()

if __name__=="__main__":
    main()
