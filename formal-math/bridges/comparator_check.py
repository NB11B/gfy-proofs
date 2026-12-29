#!/usr/bin/env python3
"""Concrete checks for ComparatorModel.lean. Reuses the set-based live-graph model of
fanforest_check.py (copied here so that importing does not rerun that script)."""
import itertools, random, math
from fractions import Fraction as Fr
from collections import defaultdict

class F:
    def __init__(s, k):
        s.live=set(range(k)); s.fans={}; s.bonds=set(); s.nxt=k
    def copy(s):
        g=F(0); g.live=set(s.live); g.fans=dict(s.fans); g.bonds=set(s.bonds); g.nxt=s.nxt; return g
    def key(s): return (frozenset(s.live), frozenset(s.fans.items()), frozenset(s.bonds), s.nxt)
    def split(s, k, v):
        if v not in s.live: return False
        C=frozenset(range(s.nxt,s.nxt+k)); s.nxt+=k
        s.live.remove(v); s.live|=C; s.fans[v]=C; return True
    def bond(s, o, E):
        E=frozenset(E)
        if not E or not E<=s.live: return False
        if o is not None and o not in s.live and o not in s.fans: return False
        s.bonds.add((o,E)); return True
    def enabled(s, v, C):
        D=s.fans.get(v)
        return D is not None and D==frozenset(C) and D<=s.live and all(o==v or not (E&D) for o,E in s.bonds)
    def ret(s, v, C):
        if not s.enabled(v,C): return False
        s.live-=s.fans.pop(v); s.live.add(v); s.bonds={b for b in s.bonds if b[0]!=v}; return True
    def rec(s, c):
        return (c in s.live, s.fans.get(c), frozenset(o for o,E in s.bonds if c in E))

def local(r, v, C):
    D=r(v)[1]
    return D is not None and D==frozenset(C) and all(r(c)[0] and r(c)[2]<={v} for c in D)

def knows(fam, view, lab):
    seen={}
    for x in fam:
        k=view(x); l=lab(x)
        if seen.setdefault(k,l)!=l: return False
    return True

TOTAL=[0]
class Tally:
    def __init__(s,name): s.name=name; s.n=0; s.m=0
    def __call__(s,ok):
        s.n+=1
        if not ok: s.m+=1
    def done(s,unit="cases"):
        TOTAL[0]+=s.m; print(f"{s.name}: {s.n} {unit}, {s.m} mismatches")

class Cmp:
    """Two-rail comparator. M=None gives the tight layout, M an int the fixed board."""
    def __init__(s,P,Q,M=None,arity=2,extra=1):
        s.P,s.Q=P,Q
        if M is None:
            o=1+P+Q; s.K=o+1+Q+extra+P
            rails=[(0,list(range(1,1+P)),list(range(1+P,1+P+Q))),
                   (o,list(range(o+1,o+1+Q+extra)),list(range(o+1+Q+extra,s.K)))]
        else:
            o=1+2*M; s.K=3+4*M
            rails=[(0,[1+i for i in range(P)],[1+M+i for i in range(Q)]),
                   (o,[o+1+i for i in range(Q+extra)],[3+3*M+i for i in range(P)])]
        s.rails=rails; s.exits=(0,o); s.arity=arity
        g=F(s.K)
        for j in range(s.K): assert g.split(arity,j)
        for e,L,R in rails:
            for i,l in enumerate(L):
                assert g.bond(l,[s.pin(e)])
                assert g.bond(R[i] if i<len(R) else None,[s.pin(l)])
        s.g0=g
    def pin(s,j): return s.K+s.arity*j
    def coh(s,j): return range(s.pin(j),s.pin(j)+s.arity)
    def open(s,g,j): return g.enabled(j,s.coh(j))
    def toks(s,g): return [j for j in range(s.K) if j not in s.exits and s.open(g,j)]
    def settle(s,order):
        g=s.g0.copy()
        while True:
            moved=False
            for j in order:
                if j not in s.exits and s.open(g,j):
                    g.ret(j,s.coh(j)); moved=True
            if not moved: return g
    def verdict(s,g): return (s.open(g,s.exits[0]),s.open(g,s.exits[1]))
    def forecast(s,g): return all(None not in g.rec(s.pin(l))[2] for l in s.rails[0][1])

def expect(P,Q): return (P<=Q, Q+1<=P)
rng=random.Random(7)

# 1. Sweeps
t=Tally("forward, reverse and random sweeps, P,Q in 0..8")
for P in range(9):
    for Q in range(9):
        c=Cmp(P,Q); base=list(range(c.K)); keys=set()
        for order in (base, base[::-1], rng.sample(base,c.K)):
            g=c.settle(order); keys.add(g.key()); t(c.verdict(g)==expect(P,Q))
        t(len(keys)==1)
t.done()

t=Tally("49-pair grid 0..6 under two sweep orders (size of the paper's replay)")
for P in range(7):
    for Q in range(7):
        c=Cmp(P,Q)
        for order in (range(c.K), range(c.K-1,-1,-1)): t(c.verdict(c.settle(order))==expect(P,Q))
t.done()

t=Tally("ternary cells instead of binary, P,Q in 0..4")
for P in range(5):
    for Q in range(5):
        c=Cmp(P,Q,arity=3); t(c.verdict(c.settle(range(c.K)))==expect(P,Q))
t.done()

# 2. Every reachable state
ts=Tally("soundness at every reachable state, P,Q in 0..3")
tm=Tally("correctness and confluence at every maximal state")
tf=Tally("forecast from left-token holds at every reachable state")
tl=Tally("local guard and single-pin guard vs global guard")
td=Tally("deleting the comparison bonds opens both exits")
for P in range(4):
    for Q in range(4):
        c=Cmp(P,Q); seen={c.g0.key()}; stack=[c.g0]; finals=set()
        while stack:
            g=stack.pop(); a,b=c.verdict(g)
            ts((not a or P<=Q) and (not b or Q+1<=P) and not (a and b))
            tf(c.forecast(g)==(P<=Q))
            for j in range(c.K):
                r=g.rec(c.pin(j)); o=c.open(g,j)
                tl(local(g.rec,j,c.coh(j))==o and (r[0] and r[2]<={j})==o)
            h=g.copy(); h.bonds=set(); td(c.verdict(h)==(True,True))
            nx=c.toks(g)
            if not nx: tm((a,b)==expect(P,Q)); finals.add(g.key())
            for j in nx:
                h=g.copy(); h.ret(j,c.coh(j))
                if h.key() not in seen: seen.add(h.key()); stack.append(h)
        tm(len(finals)==1)
for x in (ts,tm,tf,tl,td): x.done()

# 3. Dispatch
t=Tally("dispatch restores exactly the expected exit")
for P in range(6):
    for Q in range(6):
        c=Cmp(P,Q); g=c.settle(range(c.K))
        for e in c.exits: g.ret(e,c.coh(e))
        t([e for e in c.exits if e in g.live]==[c.exits[0] if P<=Q else c.exits[1]])
t.done()
both=sum(Cmp(n,n,extra=0).verdict(Cmp(n,n,extra=0).settle(range(4*n+2)))==(True,True) for n in range(5))
print(f"control without the extra token: both exits open on {both}/5 ties (expected 5)")

# 4. Knowledge on the fixed board
def family(M,stage):
    fam=[]
    for P in range(M+1):
        for Q in range(M+1):
            c=Cmp(P,Q,M); g=c.g0.copy()
            if stage=='end': g=c.settle(range(c.K))
            elif stage=='mid':
                for _ in range(rng.randrange(c.K)):
                    nx=c.toks(g)
                    if not nx: break
                    j=rng.choice(nx); g.ret(j,c.coh(j))
            fam.append((c,g))
    return fam
lab=lambda x:x[0].P<=x[0].Q
view=lambda K:(lambda x:tuple(x[1].rec(a) for a in K))
t=Tally("board verdicts agree with the tight circuit")
k1=Tally("left-slot records know the verdict (load, mid-run, end)")
k2=Tally("either exit's held child knows the verdict after the run")
k3=Tally("exact characterization over all two-point placements")
k4=Tally("dropping any one slot loses the verdict")
k5=Tally("counterexamples (exit fan before run, all sources, P alone, verdict vs P)")
for M in range(1,6):
    pin=lambda j:3+4*M+2*j; slots=[pin(1+i) for i in range(M)]
    for st in ('load','mid','end'):
        fam=family(M,st); k1(knows(fam,view(slots),lab))
        if st=='end':
            for c,g in fam: t(c.verdict(g)==expect(c.P,c.Q))
            k2(knows(fam,view([pin(0)]),lab)); k2(knows(fam,view([pin(1+2*M)]),lab))
        if st=='load':
            cache=[{a:g.rec(a) for a in slots} for _,g in fam]
            idx=list(range(len(fam))); L=lambda i:lab(fam[i])
            for mask in itertools.product((0,1),repeat=M):
                vis=[a for a,m in zip(slots,mask) if m]
                k3(knows(idx,lambda i:tuple(cache[i][a] for a in vis),L)==all(mask))
            for a in slots: k4(not knows(idx,lambda i:tuple(cache[i][b] for b in slots if b!=a),L))
            k5(not knows(fam,view([0,pin(0),pin(0)+1]),lab))
            k5(not knows(fam,view(range(3+4*M)),lab))
            k5(not knows(fam,lambda x:x[0].P,lab))
            k5(not knows(fam,lab,lambda x:x[0].P))
for x in (t,k1,k2,k3,k4,k5): x.done()

# 5. Signed lanes
def below(g,c): return [c] if c in g.live else [d for e in sorted(g.fans.get(c,())) for d in below(g,e)]
def V(P,Q):
    c=Cmp(P,Q); return c.verdict(c.settle(range(c.K)))[0]
t=Tally("signed lanes on random forests")
memo={}
def Vm(P,Q):
    if (P,Q) not in memo: memo[P,Q]=V(P,Q)
    return memo[P,Q]
for _ in range(200):
    g=F(2)
    for _ in range(rng.randrange(6)): g.split(rng.choice((2,3)),rng.choice(sorted(g.live)))
    p,n=len(below(g,0)),len(below(g,1)); k=p-n
    sg=1 if not Vm(p,n) else (-1 if not Vm(n,p) else 0)
    t(Vm(p,n)==(k<=0) and sg==(k>0)-(k<0))
t.done()

# 6. Certified bounds
def cross(a,b,c,d): return Vm(a*d,b*c)
t=Tally("cross-product comparison of fractions")
for a,b,c,d in itertools.product(range(4),range(1,4),range(4),range(1,4)):
    t(cross(a,b,c,d)==(Fr(a,b)<=Fr(c,d)))
t.done()

def series(u,n):
    tt=Fr(1); S=Fr(1)
    for j in range(n): tt=u*tt/(j+1); S+=tt
    return S, (u*tt/(n+1))/(1-Fr(u)/(n+2))
def ref(u):  # tight independent bracket
    s=sum(Fr(u)**j/math.factorial(j) for j in range(60)); return s, s+Fr(1,10**60)
t=Tally("exp enclosure for u in {0,1/3,1/2,1}, n in 0..12")
for u in map(Fr,("0","1/3","1/2","1")):
    lo,hi=ref(u)
    if u==0: hi=lo
    for n in range(13):
        S,W=series(u,n); t(S<=lo and hi<=S+W)
t.done()
t=Tally("degree-two values of section 09")
S,W=series(Fr(1),2)
for x,y in ((S,Fr(5,2)),(W,Fr(2,9)),(S+W,Fr(49,18)),(W,Fr(4,18)),(S+W,Fr(98,36))): t(x==y)
t.done()

def loop(tol):
    n=0
    while True:
        S,W=series(Fr(1),n); P,Q=W.numerator*tol.denominator, W.denominator*tol.numerator
        c=Cmp(P,Q); g=c.settle(range(c.K))
        for e in c.exits: g.ret(e,c.coh(e))
        if c.exits[0] in g.live: return n,S,W,(P,Q)
        assert c.exits[1] in g.live
        n+=1
t=Tally("worked stopping loop of section 10, run on the live graph")
for tol,n,W,pq in ((Fr(1,4),2,Fr(2,9),(8,9)),(Fr(2,9),2,Fr(2,9),(18,18)),(Fr(1,16),3,Fr(5,96),(80,96))):
    m,S,w,l=loop(tol); lo,hi=ref(1); t((m,w,l)==(n,W,pq) and S<=lo and hi<=S+w and w<=tol)
    print(f"  tolerance {tol}: degree {m}, width {w}, load {l[0]} <= {l[1]}")
t.done()
t=Tally("ceil encoding and the rounded-box caveat of section A.3")
for w in (Fr(i,24) for i in range(25)):
    for e in (Fr(1,4),Fr(1,3),Fr(1,2)): t(Vm(min(3,math.ceil(w/e)),1)==(w<=e))
lo,hi=Fr(159,32),Fr(161,32)
box=(Fr(math.floor(lo*16),16),Fr(math.ceil(hi*16),16))
t(box==(Fr(79,16),Fr(81,16)) and cross(1,16,1,16) and not cross(1,8,1,16))
t.done()
print(f"TOTAL MISMATCHES {TOTAL[0]}")
