#!/usr/bin/env python3
"""Independent checks for the seven formerly Assumed links (Assumed*.lean)."""
import itertools, math, random, sys
from fractions import Fraction as F
from collections import Counter

rng = random.Random(20261229)
tot = bad = 0
class Sec:
    def __init__(s, name): s.name, s.n, s.b = name, 0, 0
    def __enter__(s): return s
    def ok(s, c):
        s.n += 1
        if not c: s.b += 1
    def __exit__(s, *a):
        global tot, bad
        tot += s.n; bad += s.b
        print(f"{s.name}: {s.n} checks, {s.b} mismatches")

# ---------- live forest, set based
class G:
    def __init__(s, k): s.live=set(range(k)); s.fans={}; s.bonds=set(); s.next=k
    def split(s, v, a):
        assert v in s.live
        c=tuple(range(s.next, s.next+a)); s.next+=a; s.live.remove(v); s.live|=set(c); s.fans[v]=c; return c
    def bond(s, o, E): s.bonds.add((o, frozenset(E)))
    def en(s, v):
        return v in s.fans and all(c in s.live for c in s.fans[v]) and all(o==v or not (E & set(s.fans[v])) for o,E in s.bonds)
    def ret(s, v):
        assert s.en(v); c=s.fans.pop(v); s.live-=set(c); s.live.add(v); s.bonds={b for b in s.bonds if b[0]!=v}

def randg(k=2, steps=8):
    g=G(k)
    for _ in range(steps): g.split(rng.choice(sorted(g.live)), rng.choice([2,3]))
    return g

# ---------- 1 shadow: brute-force maximizers of d(Z) - t|Z|
def subsets(n): return [frozenset(i for i in range(n) if m>>i & 1) for m in range(1<<n)]
def shadow_steps(P, d, ts):
    out=[]
    for t in ts:
        best=max(d(Z)-t*len(Z) for Z in P)
        out.append({Z for Z in P if d(Z)-t*len(Z)==best})
    return out
with Sec("shadow flag") as S:
    N=5; ALL=subsets(N); top=frozenset(range(N)); C=[frozenset(), top]
    ts=[F(2*i+1, 4*N) for i in range(-2, 2*N+2)]
    for _ in range(150):
        A=frozenset(rng.sample(range(N), rng.randint(0,N)))
        B=frozenset(rng.sample(range(N), len(A)))
        dA=lambda Z: len(A&Z); dB=lambda Z: len(B&Z)
        full=shadow_steps(ALL, dA, [F(1,2)])[0]
        S.ok(full=={A})
        ca=shadow_steps(C, dA, ts); cb=shadow_steps(C, dB, ts)
        S.ok(ca==cb)
        S.ok(all(st==({top} if t*N<len(A) else {frozenset()}) for t,st in zip(ts,ca)))
        if A!=B: S.ok(full!=shadow_steps(ALL, dB, [F(1,2)])[0])

# ---------- 2 doubling
with Sec("doubling") as S:
    for k in range(1, 40):
        g=G(k); g.split(0,2); S.ok(len(g.live)==k+1); S.ok((len(g.live)==2*k)==(k==1))
        g=G(k)
        for r in range(1,5):
            for v in sorted(g.live): g.split(v,2)
            S.ok(len(g.live)==2**r*k)
        S.ok((2*k==k*k)==(k==2))
    S.ok(all(3*2**r!=9 for r in range(60)))
    for _ in range(200):
        q=rng.choice([2,3,5,7]); x=rng.uniform(0.1,50); h=math.log(x)/math.log(q)
        S.ok(abs(math.log(x*x)/math.log(q)-2*h)<1e-9)
        n=rng.randint(2,6)
        w=complex(math.cos(2*math.pi/n), math.sin(2*math.pi/n))
        chi=[w**i for i in range(n)]
        R=lambda: [complex(rng.uniform(-1,1), rng.uniform(-1,1)) for _ in range(n)]
        p,s_,f=R(),R(),R()
        lhs=sum(sum(chi[g]*p[(l+g)%n]*s_[l] for l in range(n))*f[g] for g in range(n))
        rhs=sum(p[u]*chi[u]*s_[l]/chi[l]*f[(u-l)%n] for l in range(n) for u in range(n))
        S.ok(abs(lhs-rhs)<1e-9)

# ---------- 3 bonds
with Sec("bonds") as S:
    for _ in range(300):
        g=randg(3,5); v=rng.choice(list(g.fans)); L=sorted(g.live)
        mk=lambda: {(rng.choice([None,v,0,1,2]), frozenset(rng.sample(L, rng.randint(1,3)))) for _ in range(rng.randint(0,2))}
        b1,b2=mk(),mk()
        g.bonds=set(); e0=g.en(v)
        g.bonds=b1; e1=g.en(v); g.bonds=b2; e2=g.en(v); g.bonds=b1|b2; e12=g.en(v)
        S.ok(e12==(e1 and e2)); S.ok(e0 or not e12)
        live=set(g.live); g.bond(v, L[:1]); g.bond(v, L[:1]); S.ok(g.live==live and len(g.bonds)<=len(b1|b2)+1)
    # rank of equality test
    def rank(M):
        M=[[F(x) for x in r] for r in M]; r=0
        for c in range(len(M[0])):
            p=next((i for i in range(r,len(M)) if M[i][c]), None)
            if p is None: continue
            M[r],M[p]=M[p],M[r]
            for i in range(len(M)):
                if i!=r and M[i][c]:
                    f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
            r+=1
        return r
    for n in range(1,8):
        S.ok(rank([[int(i==j) for j in range(n)] for i in range(n)])==n)
        for k in range(1,n):
            A=[[rng.randint(-3,3) for _ in range(k)] for _ in range(n)]
            B=[[rng.randint(-3,3) for _ in range(n)] for _ in range(k)]
            S.ok(rank([[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(n)] for i in range(n)])<n)

# ---------- 4 product
def rplan(d=3):
    if d==0 or rng.random()<0.3: return ()
    return tuple(rplan(d-1) for _ in range(rng.choice([2,3])))
size=lambda p: 1 if not p else sum(map(size,p))
ev=lambda p: 0 if not p else 1+sum(map(ev,p))
sub=lambda p,u: u if not p else tuple(sub(c,u) for c in p)
def build(g,v,p):
    if p:
        for c,q in zip(g.split(v,len(p)),p): build(g,c,q)
with Sec("product") as S:
    for _ in range(300):
        p,u=rplan(),rplan(2); r=sub(p,u)
        S.ok(size(r)==size(p)*size(u)); S.ok(ev(r)==ev(p)+size(p)*ev(u))
        g=G(1); build(g,0,p); sock=sorted(g.live)
        for v in sock: build(g,v,u)
        S.ok(len(g.live)==size(r) and len(g.fans)==ev(r))
        # tenP with random dimensions and decompositions
        dim={i:(1 if i==0 else rng.randint(1,3)) for i in range(4)}
        def ten(a,b):
            t=dim[a]*dim[b]; out=[]
            while t:
                c=rng.choice([i for i in dim if dim[i]<=t]); out.append(c); t-=dim[c]
            return out
        phi=[rng.randrange(4) for _ in range(rng.randint(0,4))]; psi=[rng.randrange(4) for _ in range(rng.randint(0,4))]
        S.ok(sum(dim[c] for a in phi for b in psi for c in ten(a,b))==sum(dim[a] for a in phi)*sum(dim[b] for b in psi))
        A=(rng.randint(0,6),rng.randint(0,6)); C=(rng.randint(0,6),rng.randint(0,6))
        cnt=Counter((a^c) for a in [0]*A[0]+[1]*A[1] for c in [0]*C[0]+[1]*C[1])
        S.ok((cnt[0],cnt[1])==(A[0]*C[0]+A[1]*C[1], A[0]*C[1]+A[1]*C[0]))
        S.ok(cnt[0]-cnt[1]==(A[0]-A[1])*(C[0]-C[1]))
    S.ok(ev(sub(((),()),((),(),())))==3 and ev(sub(((),(),()),((),())))==4)

# ---------- 5 certificates
with Sec("certificates") as S:
    t=[F(1, math.factorial(j)) for j in range(80)]
    W=lambda n: t[n+1]/(1-F(1,n+2))
    # reference bracket for e from a much higher degree
    lo=sum(t[:61]); hi=lo+W(60)
    for n in range(40):
        s_=sum(t[:n+1]); S.ok(s_<lo and hi<=s_+W(n)); S.ok(n==0 or W(n)<1)
    for l in range(2000):
        tol=F(1,l+1); d=3*(l+1); S.ok(F(3,d+1)<=tol)
        n=next(n for n in range(80) if W(n)<=tol); S.ok(n<=d)
    for tol,n in [(F(1,4),2),(F(2,9),2),(F(1,16),3)]:
        S.ok(next(m for m in range(20) if W(m)<=tol)==n)
    for _ in range(200):
        a=F(rng.randint(0,50),7); w=F(rng.randint(0,20),9); x=a+w*F(rng.randint(0,10),10)
        S.ok(0<=x*x-a*a<=(a+w)**2-a*a)

# ---------- 6 ladder
def ladder(n, mu, b, g, h):
    if (h>>mu)&1==b or g!=(h ^ (1<<mu)): return 0
    return -1 if bin(h & ((1<<mu)-1)).count('1')%2 else 1
def mat(n,mu,b): return [[ladder(n,mu,b,g,h) for h in range(1<<n)] for g in range(1<<n)]
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(A))) for j in range(len(A))] for i in range(len(A))]
with Sec("ladder operators") as S:
    n=3; M={(m,b):mat(n,m,b) for m in range(n) for b in (0,1)}
    for (m,b),(v,c) in itertools.product(M,M):
        X,Y=mm(M[m,b],M[v,c]),mm(M[v,c],M[m,b])
        S.ok(all(X[i][j]+Y[i][j]==int(m==v and b!=c and i==j) for i in range(8) for j in range(8)))
    X=mm(mm(M[2,1],M[1,1]),M[0,0]); S.ok(X[6][1]!=0)
    for _ in range(100):
        g=randg(2,4); dead=set()
        for _ in range(30):
            r=rng.random()
            if r<0.5: g.split(rng.choice(sorted(g.live)), rng.choice([2,3]))
            else:
                e=[v for v in g.fans if g.en(v)]
                if e:
                    v=rng.choice(e); dead|=set(g.fans[v]); g.ret(v)
            S.ok(not (dead & (g.live|set(g.fans))))
    g1=G(2); g1.split(0,2); g1.split(1,2); g2=G(2); g2.split(1,2); g2.split(0,2)
    S.ok(g1.live==g2.live and g1.fans!=g2.fans)

# ---------- 7 grammar
def arity(g):
    if g[0]=='B': return 2
    if g[1:3]=='DD': return 0
    if g[1:4]=='TTT': return 2
    return 1
class Bad(Exception): pass
def pN(w,i):
    j=i
    while j<len(w) and w[j] in 'DT': j+=1
    if j>=len(w) or w[j]!='B': raise Bad
    return w[i:j], j+1
def pO(w,i):
    if i>=len(w): raise Bad
    if w[i]!='R':
        b,i=pN(w,i); return ('L',b),i
    if w[i+1:i+2]=='R':
        e,i=pE(w,i+2); return ('S',e),i
    n,i=pN(w,i+1); d,i=pN(w,i); return ('F',n,d),i
def pE(w,i):
    if w[i:i+1]=='B' and i+1<len(w): g=w[i:i+2]
    elif w[i:i+1]=='R' and len(w)>=i+6 and set(w[i+1:i+6])<=set('DT'): g=w[i:i+6]
    else: raise Bad
    i+=len(g); a=[]
    for _ in range(arity(g)):
        o,i=pO(w,i); a.append(o)
    return (g,tuple(a)),i
encO=lambda o: o[1]+'B' if o[0]=='L' else 'R'+o[1]+'B'+o[2]+'B' if o[0]=='F' else 'RR'+encE(o[1])
encE=lambda e: e[0]+''.join(map(encO,e[1]))
def parse(w,m):
    try:
        t,i=(pO if m=='O' else pE)(w,0)
    except Bad: return None
    return t if i==len(w) else None
val=lambda b: 1+b.count('D')+2*b.count('T')
def evO(o): return F(val(o[1])) if o[0]=='L' else F(val(o[1]),val(o[2])) if o[0]=='F' else evE(o[1])
def evE(e):
    a,b=map(evO,e[1]); return {'BD':a+b,'BT':a-b,'BB':a*b,'BR':a/b}[e[0]]
D1="""RDDTTD RDDTTD
RDDTTT RDDTTT
RDDTDD RDDTDD
RDDDTT RDDDTT
RDDTDT RDDTDT
RDDDTD RDDDTD
RDDDDT RDDDDT
RDDDDD RDDDDD
RDTDDDB RDTDDDRRRDDTTD
RDTDDTB RDTDDTRRRDDTTD
RDTDTDB RDTDTDRRRDDTTD
RDTDTTB RDTDTTRRRDDTTD
RDTTDDB RDTTDDRRRDDTTD
RDTTDTB RDTTDTRRRDDTTD
RDTTTDB RDTTTDRRRDDTTD
RDTTTTB RDTTTTRRRDDTTD
RTDDDDB RTDDDDRRRDDTTD
RTDDDTB RTDDDTRRRDDTTD
RTDDTDB RTDDTDRRRDDTTD
RTDDTTB RTDDTTRRRDDTTD
RTDTDDB RTDTDDRRRDDTTD
RTDTDTB RTDTDTRRRDDTTD
RTDTTDB RTDTTDRRRDDTTD
RTDTTTB RTDTTTRRRDDTTD
RTTDDDB RTTDDDRRRDDTTD
RTTDDTB RTTDDTRRRDDTTD
RTTDTDB RTTDTDRRRDDTTD
RTTDTTRBDB RTTDTTRRRDDTTD
BDBB BDRRRDDTTDRRRDDTTT
BTBB BTRRRDDTTDRRRDDTTT
BBBB BBRRRDDTTDRRRDDTTT
BRBB BRRRRDDTTDRRRDDTTT
RTTTDDDBB RTTTDDRRRDDTTDRRRDDTTT
RTTTDTBB RTTTDTRRRDDTTDRRRDDTTT
RTTTTDBB RTTTTDRRRDDTTDRRRDDTTT
RTTTTTBB RTTTTTRRRDDTTDRRRDDTTT""".split()
WORDS=[('O','B',1),('O','TDB',4),('E','BTBB',0),('E','BTBTTTB',-6),('O','RBTB',F(1,3)),('O','RBDB',F(1,2)),
('E','BDRBTBRBDB',F(5,6)),('E','BRRRBBRRBDRRBRBTBRRBRBDBDBRRBTRRBRTBTDBRRBRBTDB',F(10,3)),('O','B',1),('E','BRBB',1),
('E','BRRRBRBBDB',F(1,2)),('E','BRRRBRRRBRBBDBTB',F(1,6)),('E','BDRRBDBRRBRBBRRBRRRBRBBDB',F(5,2)),
('E','BRRRBRRRBRRRBRBBDBTBRRBTBRRBRBTDB',F(2,9)),
('E','BDRRBDRRBDBRRBRBBRRBRRRBRBBDBRRBRRRBRRRBRRRBRBBDBTBRRBTBRRBRBTDB',F(49,18)),('E','RDTDDDB',None),
('E','BBRRBDRBTBRBDBDB',F(5,3)),('E','BDRBTBRRBBRBDBDB',F(4,3)),('E','BDRRBBRBTBDBRRBBRBDBDB',F(5,3)),
('E','BDRRBBRBTBRDTBDBRRBBRBDBRDTBDB',F(5,3)),('E','RDTDTDRRBDRBTBRBDB',None),('E','RTDDDDRRRDTDTDRRBDRBTBRBDB',None),
('E','RDTTTDRRBDBRRRDDDTD',None),('E','RTTTTDRRRDTTTDRRBDBRRRDDDTDRRRDTDTTRTBDB',None),
('E','RTTTTDRRRDTTTDRRBDBRRRDDDTDRRRDTDTTRDTTBDTB',None),('E','RTTTTTTBTDB',None),('E','BBRDBTBRBDB',F(1,3)),
('E','BDRRBBRBDBRRBBRDBTBRBDBRRBBRDBTBRRBBRDBTBRBDB',F(7,18)),('E','RDTDTDRRRDDTTD',None),('O','RDBDB',1),
('E','BBDBTB',6),('E','BBTBDB',6)]
# brute-force enumeration of all parses, to confirm uniqueness independently
def allN(w):
    return [(w[:j],j+1) for j in range(len(w)) if w[j]=='B' and set(w[:j])<=set('DT')]
def allO(w):
    r=[(('L',b),k) for b,k in allN(w)]
    if w[:1]=='R':
        r+=[(('S',e),k+2) for e,k in allE(w[2:])] if w[1:2]=='R' else []
        r+=[(('F',n,d),1+k+l) for n,k in allN(w[1:]) for d,l in allN(w[1+k:])]
    return r
def allL(w,m):
    if m==0: return [((),0)]
    return [((o,)+os,k+l) for o,k in allO(w) for os,l in allL(w[k:],m-1)]
def allE(w):
    r=[]
    for g in TAGS:
        if w.startswith(g): r+=[((g,a),len(g)+k) for a,k in allL(w[len(g):],arity(g))]
    return r
TAGS=['B'+c for c in 'DTBR']+['R'+''.join(p) for p in itertools.product('DT',repeat=5)]
with Sec("wire grammar") as S:
    S.ok(Counter(map(arity,TAGS))==Counter({0:8,1:20,2:8}))
    for w in D1: S.ok(parse(w,'E') is not None and encE(parse(w,'E'))==w)
    for m,w,v in WORDS:
        t=parse(w,m); S.ok(t is not None and (encO if m=='O' else encE)(t)==w)
        if v is not None: S.ok((evO if m=='O' else evE)(t)==v)
    for L in range(1,6):
        for p in itertools.product('DTBR',repeat=L):
            w=''.join(p)
            for m,A in (('O',allO),('E',allE)):
                full=[t for t,k in A(w) if k==L]
                S.ok(len(full)<=1 and (full[0] if full else None)==parse(w,m))
    S.ok(parse('RTTTTDBDB','E') is not None and evO(parse('RTTTTDBDB','O'))==5)

print(f"TOTAL checks: {tot}, mismatches: {bad}")
sys.exit(1 if bad else 0)
