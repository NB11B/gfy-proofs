#!/usr/bin/env python3
"""Concrete checks for FanForestKnowsAt.lean, using an independent set-based model."""
import itertools, random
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

def knows_at(fam, legs, y, p, lab):
    return knows(fam, lambda x: tuple(x.rec(c) for c in legs if y[c]==p), lab)

# Fixtures
f=F(3); assert f.split(2,0) and f.bond(1,[3]) and f.bond(2,[4])
a=f.copy(); assert not f.ret(0,[3,4])
assert f.split(2,1) and f.ret(1,[5,6]) and not f.ret(0,[3,4])
b=f.copy(); assert f.split(2,2) and f.ret(2,[7,8]) and not f.ret(0,[3])
c=f.copy(); assert f.ret(0,[3,4]) and f.live=={0,1,2} and not f.fans and not f.bonds and f.nxt==9
p23=F(1); p23.split(2,0); p23.split(3,1); p23.split(3,2)
p32=F(1); p32.split(3,0); [p32.split(2,i) for i in (1,2,3)]
assert len(p23.live)==len(p32.live)==6
assert not knows([b,c], lambda x:len(x.live), lambda x:x.enabled(0,[3,4]))
assert not knows([p23,p32], lambda x:len(x.live), lambda x:frozenset(x.fans.items()))
print("fixtures: ok")

# Exhaustive small universe: seeds 0,1, all split/bond moves up to depth 3 on a bounded menu.
def menu(g):
    out=[]
    for v in sorted(g.live):
        if g.nxt<=5:
            for k in (2,3):
                h=g.copy(); h.split(k,v); out.append((('D' if k==2 else 'T'),h))
        for o in (0,1,None):
            h=g.copy()
            if (o,frozenset([v])) not in g.bonds and h.bond(o,[v]): out.append(('B',h))
    for v,C in g.fans.items():
        h=g.copy()
        if h.ret(v,C): out.append(('R',h))
    return out
start=F(2); states={start.key():start}; frontier=[('',start)]; words=defaultdict(set); hist=defaultdict(set)
for _ in range(3):
    nxt=[]
    for w,g in frontier:
        for m,h in menu(g):
            words[w+m].add(h.key()); hist[h.key()].add(w+m)
            states[h.key()]=h; nxt.append((w+m,h))
    frontier=nxt
U=list(states.values())
queries=sorted({(v,C) for g in U for v,C in g.fans.items()}, key=lambda q:(q[0],sorted(q[1])))
checks=0
for v,C in queries:
    lab=lambda g:g.enabled(v,C)
    for g in U:
        assert local(g.rec,v,C)==lab(g); checks+=1
    legs=list(range(8))
    y={c:(0 if c==v or c in C else 1) for c in legs}
    assert knows_at(U,legs,y,0,lab)
print(f"exhaustive universe: {len(U)} states, {len(queries)} return queries, {checks} local/global guard comparisons, 0 mismatches")
cnt=sum(not knows(U,lambda g:len(g.live),lambda g,v=v,C=C:g.enabled(v,C)) for v,C in queries)
own=sum(not knows(U,lambda g:g.rec(v),lambda g,v=v,C=C:g.enabled(v,C)) for v,C in queries)
print(f"queries whose guard the leaf count does not determine: {cnt}/{len(queries)}")
print(f"queries whose guard the source's own record does not determine: {own}/{len(queries)}")
print(f"bare words reaching more than one state: {sum(len(s)>1 for s in words.values())}/{len(words)}")

# Exact characterization over every placement of the exits and source on 3 points.
rng=random.Random(0); cases=0; fams=0
def rand_forest():
    g=F(3)
    for _ in range(12):
        L=sorted(g.live); r=rng.random()
        if r<0.4 and g.nxt<14: g.split(rng.choice((2,3)),rng.choice(L))
        elif r<0.7: g.bond(rng.choice([0,1,2,None]),rng.sample(L,min(len(L),rng.choice((1,2)))))
        elif g.fans:
            v=rng.choice(sorted(g.fans)); g.ret(v,g.fans[v])
    return g
for _ in range(300):
    g=rand_forest()
    for v,C in g.fans.items():
        for D in (C, frozenset(list(C)[:1])):
            assert local(g.rec,v,D)==g.enabled(v,D); checks+=1
        if not g.enabled(v,C) or fams>=60: continue
        fams+=1; C=sorted(C); fam=[g]
        for c in C:
            h=g.copy(); assert h.bond(None,[c]); fam.append(h)
        legs=[v]+C
        for pl in itertools.product(range(3),repeat=len(legs)):
            y=dict(zip(legs,pl))
            for p in range(3):
                assert knows_at(fam,legs,y,p,lambda x:x.enabled(v,C))==all(y[c]==p for c in C); cases+=1
print(f"total local/global guard comparisons: {checks}, 0 mismatches")
print(f"hold-family characterization: {fams} fans, {cases} (placement, point) cases, 0 mismatches")

# ---------------- Generalized statements ----------------
rng2=random.Random(1)
def mism(n): return f"{n} mismatches"

def sep(fam, legs, c, lab):
    return not knows(fam, lambda x: tuple(x.rec(d) for d in legs if d!=c), lab)

def det(fam, K, lab):
    return knows(fam, lambda x: tuple(x.rec(d) for d in K), lab)

def hits(fam, vis, lab):
    T=[x for x in fam if lab(x)]; N=[x for x in fam if not lab(x)]
    return all(any(s.rec(c)!=t.rec(c) for c in vis) for s in T for t in N)

def placements(legs, k=2):
    for pl in itertools.product(range(k),repeat=len(legs)):
        yield dict(zip(legs,pl))

# (1) cube family: every subset of exits held, by varied obstructions.
cube_f=cube_n=cube_m=0
for _ in range(400):
    if cube_f>=40: break
    g=rand_forest()
    for v,C in sorted(g.fans.items()):
        if not g.enabled(v,C) or cube_f>=40: continue
        cube_f+=1; C=sorted(C); fam=[]
        for mask in itertools.product((0,1),repeat=len(C)):
            h=g.copy()
            for c,mk in zip(C,mask):
                if mk:
                    kind=rng2.choice(('unowned','owned','split'))
                    o=rng2.choice([x for x in (0,1,2) if x!=v])
                    if kind=='unowned': assert h.bond(None,[c])
                    elif kind=='owned': assert h.bond(o,[c])
                    else: assert h.split(2,c)
            fam.append(h)
        lab=lambda x,v=v,C=C:x.enabled(v,C)
        legs=[v]+C
        assert det(fam,C,lab) and all(sep(fam,legs,c,lab) for c in C)
        for y in placements(legs,3):
            for p in range(3):
                cube_n+=1
                cube_m+= knows_at(fam,legs,y,p,lab)!=all(y[c]==p for c in C)
print(f"all-subsets families (unowned/owned holds, split exits): {cube_f} fans, {cube_n} cases, {mism(cube_m)}")

# (2) arbitrary families drawn from the exhaustive universe.
gen_n=gen_m=hit_n=hit_m=naive_bad=naive_n=0
byq={}
for v,C in queries:
    C=sorted(C); lab=lambda x,v=v,C=C:x.enabled(v,C)
    T=[x for x in U if lab(x)]; N=[x for x in U if not lab(x)]
    if not T: continue
    for _ in range(60):
        fam=rng2.sample(T,min(len(T),rng2.randint(1,3)))+rng2.sample(N,rng2.randint(1,8))
        extra=[c for c in range(8) if c!=v and c not in C]
        legs=[v]+C+rng2.sample(extra,1)
        S=[c for c in legs if sep(fam,legs,c,lab)]
        good=det(fam,S,lab)
        naive=all(c in S for c in C)
        for y in placements(legs,2):
            for p in range(2):
                k=knows_at(fam,legs,y,p,lab)
                hit_n+=1; hit_m+= k!=hits(fam,[c for c in legs if y[c]==p],lab)
                if good:
                    gen_n+=1; gen_m+= k!=all(y[c]==p for c in S)
                if naive:
                    naive_n+=1; naive_bad+= k!=all(y[c]==p for c in C)
print(f"hitting-set characterization, arbitrary families: {hit_n} cases, {mism(hit_m)}")
# Families where each exit is separated but the same addresses have another parent elsewhere.
for v,C in queries:
    C=sorted(C); lab=lambda x,v=v,C=C:x.enabled(v,C)
    T=[x for x in U if lab(x)]
    for g in T[:5]:
        fam=[g]
        for c in C:
            h=g.copy(); h.bond(None,[c]); fam.append(h)
        O=[x for x in U if x.fans.get(v)!=frozenset(C) and all(x.rec(c)==g.rec(c) for c in C)]
        if not O: continue
        fam.append(rng2.choice(O)); legs=[v]+C
        assert all(sep(fam,legs,c,lab) for c in C)
        S=[c for c in legs if sep(fam,legs,c,lab)]
        assert det(fam,S,lab)
        for y in placements(legs,2):
            for p in range(2):
                k=knows_at(fam,legs,y,p,lab)
                gen_n+=1; gen_m+= k!=all(y[c]==p for c in S)
                naive_n+=1; naive_bad+= k!=all(y[c]==p for c in C)
print(f"general separation characterization, incl. cross-parent families: {gen_n} cases, {mism(gen_m)}")
print(f"naive 'all exits' rule without the Determines hypothesis: wrong in {naive_bad} of {naive_n} cases (expected > 0)")
assert naive_bad>0

# (3) the two counterexamples.
A=F(2); A.split(2,0); B=F(2); B.split(2,1)
A2=A.copy(); A2.bond(None,[2]); A3=A.copy(); A3.bond(None,[3])
fam=[A,A2,A3,B]; legs=[0,2,3]; lab=lambda x:x.enabled(0,[2,3])
assert all(sep(fam,legs,c,lab) for c in legs)
assert not knows_at(fam,legs,{0:1,2:0,3:0},0,lab)
for y in placements(legs,3):
    for p in range(3): assert knows_at(fam,legs,y,p,lab)==all(y[c]==p for c in legs)
Sh=A.copy(); Sh.bond(None,[2,3]); fam=[Sh,A]
assert not any(sep(fam,legs,c,lab) for c in (2,3)) and knows_at(fam,legs,{0:1,2:0,3:1},0,lab)
print("counterexamples: ok")

# (4) refusals, invariants, commuting returns.
def refusal(g,v,C):
    D=g.fans.get(v)
    if D is None: return ('none',v)
    if D!=frozenset(C): return ('cohort',v)
    dead=sorted(D-g.live)
    if dead: return ('child',dead[0])
    for o,E in sorted(g.bonds,key=lambda b:(str(b[0]),sorted(b[1]))):
        if o==v or not (E&D): continue
        return ('held',o)
    return None
def wf(g):
    par={}
    for v,D in g.fans.items():
        if v in g.live or v>=g.nxt or len(D) not in (2,3): return False
        for c in D:
            if not (v<c<g.nxt) or c in par or not (c in g.live or c in g.fans): return False
            par[c]=v
    return all(c<g.nxt for c in g.live)
def skey(g): return g.key()[:3]
ref_n=ref_m=wf_m=com_n=com_m=0
W=U+[rand_forest() for _ in range(200)]
for g in W:
    wf_m+= not wf(g)
    qs=list(g.fans.items())+[(v,frozenset(sorted(D)[:1])) for v,D in g.fans.items()]+[(min(g.live),frozenset())]
    for v,C in qs:
        r=refusal(g,v,C); ref_n+=1
        bad=(r is None)!=g.enabled(v,C)
        if r and r[0]=='held': bad|= r[1]==v or not any(o==r[1] and E&g.fans[v] for o,E in g.bonds)
        ref_m+=bad
    en=[(v,D) for v,D in g.fans.items() if g.enabled(v,D)]
    for (v,D),(u,E) in itertools.combinations(en,2):
        x=g.copy(); y2=g.copy()
        ok=x.ret(v,D) and x.ret(u,E) and y2.ret(u,E) and y2.ret(v,D)
        com_n+=1; com_m+= not (ok and skey(x)==skey(y2))
print(f"refusal reasons vs guard: {ref_n} cases, {mism(ref_m)}")
print(f"well-formedness invariants: {len(W)} states, {mism(wf_m)}")
print(f"commuting pairs of enabled returns: {com_n} pairs, {mism(com_m)}")

# (5) signed lanes.
def below(g,r):
    if r in g.live: return {r}
    return set().union(*[below(g,c) for c in g.fans.get(r,())]) if r in g.fans else set()
def sgn(g,P=0,N=1): return len(below(g,P))-len(below(g,N))
m6=F(2); m6.split(3,1); m6.split(3,4); m6.split(3,7)
assert sgn(m6)==-6 and m6.ret(7,[8,9,10]) and m6.ret(4,[5,6,7]) and m6.ret(1,[2,3,4]) and skey(m6)==skey(F(2))
sg_m=sum(sgn(g,1,0)!=-sgn(g) or len(below(g,0))+len(below(g,1))!=len(g.live) for g in U)
assert knows_at(U,list(range(8)),{c:0 for c in range(8)},0,sgn)
assert not knows(U,lambda g:len(g.live),sgn) and not knows(U,lambda g:len(below(g,0)),sgn)
print(f"signed lanes: {len(U)} states, {mism(sg_m)}; records at one point know the readout, total count and one port do not")
tot=cube_m+hit_m+gen_m+ref_m+wf_m+com_m+sg_m
print(f"TOTAL MISMATCHES {tot}")
assert tot==0
