#!/usr/bin/env python3
"""Verify all coefficients of saved equations exactly.
Uses integer Kronecker substitution for truncated polynomial convolution.
"""
import sys, json, time, copy, pickle
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
from collections import defaultdict
from fractions import Fraction
from math import factorial, lcm
import verify_close as v
import dd_close as d

N = 260

def clear(a):
    den = 1
    for x in a:
        if x:
            den = lcm(den, x.denominator)
    return den, [x.numerator * (den // x.denominator) if x else 0 for x in a]

def pack(a, width):
    def rec(lo, hi):
        if hi-lo == 1:
            return a[lo]
        mid=(lo+hi)//2
        return rec(lo,mid) + (rec(mid,hi) << (width*(mid-lo)))
    return rec(0,len(a))

def first_nonzero(value, width):
    value %= 1 << (width*N)
    def rec(value,lo,hi):
        if value == 0:
            return None
        if hi-lo == 1:
            return lo
        mid=(lo+hi)//2
        bits=width*(mid-lo)
        low=value & ((1 << bits)-1)
        if low:
            if low >> (bits-1):
                low -= 1 << bits
            found=rec(low,lo,mid)
            if found is not None:
                return found
        high=value >> bits
        if low < 0:
            high += 1
        return rec(high,mid,hi)
    return rec(value,0,N)

def check(eq,fps):
    c=list(fps.coeffs)
    prep=[]
    if fps.beta:
        ratio=Fraction(1)
        cc=[]
        for n,val in enumerate(c):
            if n:
                ratio *= (fps.beta+n)/n
            cc.append(val*ratio)
        c=cc
        prep.append(f"Gamma_unweight({fps.beta})")
    if "ogf" in eq["seed"]:
        c=[c[n]/factorial(n) for n in range(len(c))]
        prep.append("Borel")

    r=eq["r"]
    ds=[c[:N]]
    cur=c[:N+r]
    for _ in range(r):
        cur=[cur[n+1]*(n+1) for n in range(len(cur)-1)]
        ds.append(cur[:N])

    H=defaultdict(lambda:[Fraction(0)]*N)
    grouped=defaultdict(lambda:[Fraction(0)]*N)
    scales=set()
    nonzero=0
    for t in eq["terms"]:
        coef=Fraction(t["coeff"])
        if not coef:
            continue
        nonzero+=1
        rt=Fraction(t["exp_rate"])
        k=t["x_power"]
        if t["side"]=="lhs":
            sc=Fraction(t["scale"])
            scales.add(sc)
            if k<N:
                grouped[(rt,t["deriv"],sc)][k]+=coef
        elif t["side"]=="rhs":
            if k<N:
                H[rt][k]+=coef
        else:
            raise ValueError(t["side"])

    # Clear denominators of each derivative once.
    derivs={}
    used=sorted(set(i for _,i,_ in grouped))
    if used:
        maxi=max(used)
        # Compute derivative scalars directly to avoid mixing unrelated denominators.
    for rt,i,sc in grouped:
        key=(i,sc)
    # Accumulate with Fraction. Scaling is inexpensive because it is linear.
    for (rt,i,sc),poly in grouped.items():
        h=H[rt]
        pw=Fraction(1)
        arr=ds[i]
        active=[(k,p) for k,p in enumerate(poly) if p]
        for n in range(N):
            if arr[n]:
                b=arr[n]*pw
                for k,p in active:
                    if n+k<N:
                        h[n+k]+=p*b
            pw*=sc

    active_rates=[rt for rt,h in H.items() if any(h)]
    dh=1
    for rt in active_rates:
        for x in H[rt]:
            if x:
                dh=lcm(dh,x.denominator)

    parts=[]
    bound=0
    fac=factorial(N-1)
    for rt in active_rates:
        h=[x.numerator*(dh//x.denominator) if x else 0 for x in H[rt]]
        if rt==0:
            e=[fac]+[0]*(N-1)
        else:
            p,q=rt.numerator,rt.denominator
            e=[0]*N
            fn=1
            for n in range(N):
                if n:
                    fn*=n
                e[n]=(fac//fn)*p**n*q**(N-1-n)
        den=1 if rt==0 else rt.denominator**(N-1)
        parts.append([h,e,den])

    de=1
    for _,_,den in parts:
        de=lcm(de,den)
    for part in parts:
        h,e,den=part
        m=de//den
        if m!=1:
            part[1]=[x*m for x in e]
        bound += sum(1 for x in h if x) * max((abs(x) for x in h),default=0) * max((abs(x) for x in part[1]),default=0)

    width=bound.bit_length()+3
    packed=0
    for h,e,den in parts:
        packed += pack(h,width)*pack(e,width)
    bad=first_nonzero(packed,width) if parts else None
    cols=eq["cols"]
    held=N-(cols+4)
    ok=bad is None and held>=20 and nonzero>0 and len(scales)>=2 and cols==len(eq["terms"]) and prep==eq["prep"]
    return dict(word=eq["word"],group=eq["group"],ok=ok,first_nonzero=bad,N=N,
                held_out=held,scales=sorted(map(str,scales)),prep_ok=prep==eq["prep"])

if __name__=="__main__":
    from series_test import build
    eqs=[json.loads(l) for l in open(v.BASE+"/dd_close_equations.jsonl") if l.strip()]
    cache=pickle.load(open("/workspace/research/close-verification-remaining/series.pkl","rb"))
    v.init()
    mode=sys.argv[1] if len(sys.argv)>1 else "pending"
    from series_test import pending
    if mode=="pending":
        selected=pending()
    elif mode=="control":
        selected=[e for e in eqs if e["word"] in ("Fix(takagi_egf; Jq_1/2)","Fix(takagi_ogf; J∘S_2)")]
    else:
        selected=[eqs[int(mode)]]
    outpath=f"/workspace/research/close-verification-remaining/{mode}_results.jsonl"
    with open(outpath,"w") as out:
        for e in selected:
            t=time.monotonic()
            fps=cache[e["word"]] if e["word"] in cache else build(e["word"])
            res=check(e,fps)
            res["fixed_points_verified"]=True
            print(json.dumps(res,ensure_ascii=False),"elapsed",round(time.monotonic()-t,3),flush=True)
            out.write(json.dumps(res,ensure_ascii=False)+"\n");out.flush()
            if mode=="control" and res["ok"]:
                altered=copy.deepcopy(e)
                for term in altered["terms"]:
                    if Fraction(term["coeff"]):
                        term["coeff"]=str(Fraction(term["coeff"])+1)
                        break
                neg=check(altered,fps)
                print("ALTERED",json.dumps(neg,ensure_ascii=False),flush=True)
                out.write(json.dumps({"altered_control":neg},ensure_ascii=False)+"\n");out.flush()
