#!/usr/bin/env python3
"""Reverse-engineering the two-rail comparator of Bocker, rev. 04, section 10.
Enumerates a parametric family of layouts on a set-based live graph and records
which of the paper's claims each layout satisfies."""
import itertools, random, math, sys
from fractions import Fraction as Fr
from collections import defaultdict, Counter

TOTAL = [0, 0]
def check(cond, msg=""):
    TOTAL[0] += 1
    if not cond:
        TOTAL[1] += 1
        print("MISMATCH", msg)
def section(s): print("\n== " + s)

# ---------------------------------------------------------------- live graph
class G:
    def __init__(s, k):
        s.live = set(range(k)); s.fans = {}; s.bonds = {}; s.nxt = k
        s.at = defaultdict(set); s.own = defaultdict(set); s.nb = 0
    def copy(s):
        g = G.__new__(G)
        g.live = set(s.live); g.fans = dict(s.fans); g.bonds = dict(s.bonds); g.nxt = s.nxt; g.nb = s.nb
        g.at = defaultdict(set, {k: set(v) for k, v in s.at.items()})
        g.own = defaultdict(set, {k: set(v) for k, v in s.own.items()})
        return g
    def key(s): return (frozenset(s.live), frozenset(s.fans.items()), frozenset(s.bonds.values()))
    def split(s, k, v):
        assert v in s.live
        C = tuple(range(s.nxt, s.nxt + k)); s.nxt += k
        s.live.remove(v); s.live.update(C); s.fans[v] = C; return C
    def bond(s, o, E, tag):
        E = frozenset(E)
        assert E and E <= s.live and (o is None or o in s.live or o in s.fans)
        i = s.nb; s.nb += 1; s.bonds[i] = (o, E, tag)
        for c in E: s.at[c].add(i)
        if o is not None: s.own[o].add(i)
        return i
    def drop(s, i):
        o, E, _ = s.bonds.pop(i)
        for c in E: s.at[c].discard(i)
        if o is not None: s.own[o].discard(i)
    def blockers(s, v):
        return {i for c in s.fans[v] for i in s.at.get(c, ()) if s.bonds[i][0] != v}
    def enabled(s, v):
        D = s.fans.get(v)
        return D is not None and all(c in s.live for c in D) and not s.blockers(v)
    def ret(s, v):
        assert s.enabled(v)
        D = s.fans.pop(v); s.live.difference_update(D); s.live.add(v)
        for i in list(s.own.get(v, ())): s.drop(i)

# ---------------------------------------------------------------- family
def pairing(rule, L, R):
    """List of (left index, right index)."""
    m = min(L, R)
    if rule == 'zipper':   return [(i, i) for i in range(m)]
    if rule == 'reversed': return [(i, R - 1 - i) for i in range(m)]
    if rule == 'tail':     return [(L - 1 - i, R - 1 - i) for i in range(m)]
    if rule == 'tailL':    return [(L - 1 - i, i) for i in range(m)]
    if rule == 'perm':
        r = random.Random(1000 * L + R)
        return list(zip(r.sample(range(L), m), r.sample(range(R), m)))
    if rule == 'partial_ok':   # leaves a pair out only when L > R anyway
        return [(i, i) for i in range(m if L <= R else max(m - 1, 0))]
    if rule == 'short':        # always drops one pair
        return [(i, i) for i in range(max(m - 1, 0))]
    if rule == 'shared':       # every left token mated to right 0
        return [(i, 0) for i in range(L)] if R else []
    if rule == 'double':       # zipper plus a second holder on each mated left
        return [(i, i) for i in range(m)] + [(i, (i + 1) % R) for i in range(m) if R > 1]
    raise ValueError(rule)

PAIR = ['zipper', 'reversed', 'tail', 'tailL', 'perm', 'partial_ok', 'short', 'shared', 'double']
# where the hold of an unmatched left token sits, and who owns it
SITE = ['left', 'left_shared', 'both', 'exit', 'source', 'none',
        'own_self', 'own_exit', 'own_mate', 'own_outside']
SPARE = ['free', 'omit', 'bare', 'pinned', 'extra_on_left', 'on_exit', 'held_by_exit', 'holds_other_exit']
SHAPE = ['D', 'T', 'mixed', 'DD', 'leaf']
ENDS = ['first', 'last', 'all', 'spread']
MODE = ['dispatch', 'inline', 'probe']
BASE = dict(pair='zipper', site='left', spare='free', shape='D', ends='first', mode='dispatch')

class Layout:
    def __init__(s, P, Q, pair, site, spare, shape, ends, mode):
        s.P, s.Q, s.mode = P, Q, mode
        specs = [(P, Q), (Q + 1, P)]
        K = 1 + sum(1 + L + R for L, R in specs)
        s.outside = K - 1
        g = G(K); s.cells = []; s.inner = {}; s.pins = {}
        s.splits = 0
        def cell(v, role):
            if shape == 'leaf' and role != 'exit':
                s.pins[v] = (v,); return
            k = 3 if shape == 'T' or (shape == 'mixed' and v % 2) else 2
            C = g.split(k, v); s.splits += 1; s.cells.append(v)
            if shape == 'DD' and role != 'exit':
                D = g.split(2, C[0]); s.splits += 1; s.inner[v] = C[0]; s.pins[v] = D
            else:
                s.pins[v] = C
        def E(v, i=0):
            C = s.pins[v]
            if ends == 'first': return [C[0]]
            if ends == 'last': return [C[-1]]
            if ends == 'all': return list(C)
            return [C[i % len(C)]]
        s.rails = []; nxt = 0
        for L, R in specs:
            e = nxt; lefts = list(range(e + 1, e + 1 + L)); rights = list(range(e + 1 + L, e + 1 + L + R))
            nxt += 1 + L + R
            prs = pairing(pair, L, R)
            ml = {i for i, _ in prs}; mr = {j for _, j in prs}
            s.rails.append(dict(e=e, L=lefts, R=rights, pairs=[(lefts[i], rights[j]) for i, j in prs],
                                ul=[lefts[i] for i in range(L) if i not in ml],
                                ur=[rights[j] for j in range(R) if j not in mr]))
        s.exits = (s.rails[0]['e'], s.rails[1]['e'])
        for n, r in enumerate(s.rails):
            e = r['e']; cell(e, 'exit')
            for l in r['L']:
                cell(l, 'tok')
            for x in r['R']:
                if x in r['ur'] and spare in ('omit', 'bare'): continue
                cell(x, 'tok')
            for i, l in enumerate(r['L']): g.bond(l, E(e, i), 'exit')
            for i, (l, x) in enumerate(r['pairs']): g.bond(x, E(l, i), 'mate')
            for i, l in enumerate(r['ul']):
                if site == 'left': g.bond(None, E(l, i), 'pin')
                elif site == 'both': g.bond(None, E(l, i) + E(e, i), 'pin')
                elif site == 'exit': g.bond(None, E(e, i), 'pin')
                elif site == 'source':
                    # a bond on the source address itself: not a legal live endpoint in this model
                    # when l is a fan; record it directly so its effect can be observed
                    b = g.nb; g.nb += 1; g.bonds[b] = (None, frozenset([l]), 'pin'); g.at[l].add(b)
                elif site == 'own_self': g.bond(l, E(l, i), 'pin')
                elif site == 'own_exit': g.bond(e, E(l, i), 'pin')
                elif site == 'own_mate':
                    g.bond(r['pairs'][0][1] if r['pairs'] else None, E(l, i), 'pin')
                elif site == 'own_outside': g.bond(s.outside, E(l, i), 'pin')
            if site == 'left_shared' and r['ul']:
                g.bond(None, [c for i, l in enumerate(r['ul']) for c in E(l, i)], 'pin')
            other = s.exits[1 - n]
            r['other'] = other
        for r in s.rails:
            e = r['e']
            for i, x in enumerate(r['ur']):
                if spare == 'pinned': g.bond(None, E(x, i), 'spare')
                elif spare == 'extra_on_left' and r['pairs']: g.bond(x, E(r['pairs'][i % len(r['pairs'])][0], i), 'spare')
                elif spare == 'on_exit': g.bond(x, E(e, i), 'spare')
                elif spare == 'held_by_exit': g.bond(e, E(x, i), 'spare')
                elif spare == 'holds_other_exit': g.bond(x, E(r['other'], i), 'spare')
        s.g0 = g; s.nbonds = len(g.bonds)

    def menu(s):
        m = []
        for v in s.cells:
            if v in s.exits and s.mode != 'inline': continue
            if v in s.inner: m.append(s.inner[v])
            m.append(v)
        return m
    def run(s, order, g=None):
        g = (g or s.g0).copy(); n = 0
        moved = True
        while moved:
            moved = False
            for v in order:
                if g.enabled(v): g.ret(v); n += 1; moved = True
        return g, n
    def opened(s, g):
        return tuple((e in g.live) if s.mode == 'inline' else g.enabled(e) for e in s.exits)
    def finish(s, g):
        g = g.copy()
        if s.mode == 'dispatch':
            for e in s.exits:
                if g.enabled(e): g.ret(e)
        return tuple(e in g.live for e in s.exits)

def expect(P, Q): return (P <= Q, Q + 1 <= P)

CLAIMS = {
 'C_correct': 'exits open iff P<=Q / Q+1<=P',
 'C_order': 'two sweep orders agree',
 'C_fan': 'every mated token has a returnable fan',
 'C_release': 'each matched right return releases a left return',
 'C_onehold': 'that left return removes one exit hold',
 'C_local': 'each left token guard reads a local hold',
 'C_unowned': 'the hold of an unmatched left token is unowned',
 'C_returned': 'the chosen exit is returned',
 'C_delete': 'deleting the bonds opens both exits',
}

def evaluate(cfg, pairs):
    bad = {}
    def need(c, ok, pq):
        if not ok and c not in bad: bad[c] = pq
    for P, Q in pairs:
        pq = (P, Q); X = Layout(P, Q, **cfg); m = X.menu()
        g1, n1 = X.run(m); g2, n2 = X.run(m[::-1])
        need('C_correct', X.opened(g1) == expect(P, Q), pq)
        need('C_order', g1.key() == g2.key() and n1 == n2, pq)
        need('C_returned', X.finish(g1) == expect(P, Q), pq)
        g0 = X.g0
        for r in X.rails:
            e = r['e']
            for l in r['L']:
                need('C_local', l in g0.fans and bool(g0.blockers(X.inner.get(l, l))), pq)
            for l in r['ul']:
                if l in g0.fans:
                    bl = g0.blockers(X.inner.get(l, l))
                    need('C_unowned', all(g0.bonds[b][0] is None for b in bl), pq)
            for l, x in r['pairs']:
                ok = l in g0.fans and x in g0.fans
                need('C_fan', ok, pq)
                if not ok: continue
                h = g0.copy()
                if x in X.inner: h.ret(X.inner[x])
                h.ret(x)
                if l in X.inner and h.enabled(X.inner[l]): h.ret(X.inner[l])
                rel = h.enabled(l)
                need('C_release', rel, pq)
                if rel:
                    before = len(h.blockers(e)); h.ret(l)
                    need('C_onehold', before - len(h.blockers(e)) == 1, pq)
        h = g0.copy()
        for b in list(h.bonds): h.drop(b)
        need('C_delete', all(h.enabled(e) for e in X.exits), pq)
    return bad

GRID = [(p, q) for p in range(5) for q in range(5)]

# ---------------------------------------------------------------- 1. one axis at a time
section("1. One axis at a time around the current model (P,Q in 0..4)")
axes = dict(pair=PAIR, site=SITE, spare=SPARE, shape=SHAPE, ends=ENDS, mode=MODE)
EXPECT_OK = dict(pair={'zipper','reversed','tail','tailL','perm','partial_ok'},
                 site={'left','left_shared','both'},
                 spare={'free','omit','bare','pinned','on_exit','held_by_exit','holds_other_exit'},
                 shape={'D','T','mixed','DD'}, ends=set(ENDS), mode={'dispatch','inline'})
single = {}
for ax, vals in axes.items():
    for v in vals:
        cfg = dict(BASE); cfg[ax] = v
        bad = evaluate(cfg, GRID); single[ax, v] = bad
        print(f"  {ax:5} {v:16} " + ("PASS" if not bad else "FAIL " + ", ".join(f"{c}@{pq}" for c, pq in bad.items())))
        check((not bad) == (v in EXPECT_OK[ax]), f"{ax}={v}")

# ---------------------------------------------------------------- 2. cross product
section("2. Cross product of the structural family")
# Exhaustive over every combination of the alternatives that survive alone, plus a
# deterministic sample of combinations containing a failing alternative.
small = [(0,0),(0,2),(2,0),(1,1),(2,2),(1,3),(3,1),(3,2),(2,3),(3,3)]
ok_axes = {ax: [v for v in vals if v in EXPECT_OK[ax]] for ax, vals in axes.items()}
combos = list(itertools.product(*ok_axes.values()))
npass = 0
for c in combos:
    cfg = dict(zip(ok_axes, c)); bad = evaluate(cfg, small); npass += not bad
    check(not bad, f"{cfg} {bad}")
print(f"  combinations of individually passing choices: {len(combos)}, passing: {npass}")
rng = random.Random(49)
nfail = 0; nsamp = 400
for _ in range(nsamp):
    while True:
        cfg = {ax: rng.choice(vals) for ax, vals in axes.items()}
        if any(cfg[a] not in EXPECT_OK[a] for a in axes): break
    bad = evaluate(cfg, small); nfail += bool(bad)
    check(bool(bad), f"unexpected pass {cfg}")
print(f"  sampled combinations with a failing choice: {nsamp}, failing: {nfail}")
print(f"  size of the whole family: {math.prod(len(v) for v in axes.values())}")

# ---------------------------------------------------------------- 3. every matching
section("3. Every one-to-one matching for L,R in 0..4")
def matchings(L, R):
    def rec(i, used):
        if i == L: yield []; return
        yield from rec(i + 1, used)
        for j in range(R):
            if j not in used:
                for rest in rec(i + 1, used | {j}): yield [(i, j)] + rest
    yield from rec(0, frozenset())
def rail_open(L, R, prs):
    g = G(1 + L + R)
    for v in range(1 + L + R): g.split(2, v)
    mate = {i: j for i, j in prs}
    for i in range(L):
        g.bond(1 + i, [g.fans[0][0]], 'e')
        g.bond(1 + L + mate[i] if i in mate else None, [g.fans[1 + i][0]], 'm')
    for x in range(1 + L, 1 + L + R): g.ret(x)
    for l in range(1, 1 + L):
        if g.enabled(l): g.ret(l)
    return g.enabled(0)
tot = agree = nonmax_agree = 0
for L in range(5):
    for R in range(5):
        for prs in matchings(L, R):
            o = rail_open(L, R, prs); tot += 1
            check(o == (len(prs) == L))
            check((o == (L <= R)) == (L > R or len(prs) == L))
            if o == (L <= R):
                agree += 1; nonmax_agree += len(prs) < min(L, R)
print(f"  {tot} matchings; {agree} give the right answer, {nonmax_agree} of them non-maximal (all with L > R)")

# ---------------------------------------------------------------- 4. exhaustive state exploration
section("4. All reachable states, exits inside the run vs dispatched afterwards (P,Q in 0..2)")
def explore(X):
    m = X.menu(); seen = {X.g0.key()}; stack = [X.g0]; finals = set(); n = 0
    while stack:
        g = stack.pop(); n += 1
        en = [v for v in m if g.enabled(v)]
        for e, want in zip(X.exits, expect(X.P, X.Q)):
            if g.enabled(e) or e in g.live: check(want)
        if not en: finals.add(g.key())
        for v in en:
            h = g.copy(); h.ret(v); k = h.key()
            if k not in seen: seen.add(k); stack.append(h)
    return n, finals
for spare in ('free', 'omit', 'held_by_exit'):
    for P, Q in itertools.product(range(3), repeat=2):
        A = Layout(P, Q, **dict(BASE, spare=spare)); B = Layout(P, Q, **dict(BASE, spare=spare, mode='inline'))
        _, fa = explore(A); _, fb = explore(B)
        check(len(fa) == 1 and len(fb) == 1)
        ga, _ = A.run(A.menu())
        for e in A.exits:
            if ga.enabled(e): ga.ret(e)
        gb, _ = B.run(B.menu())
        same = ga.key() == gb.key()
        check(same == (spare != 'held_by_exit' or not any(r['ur'] for r in A.rails)))
print("  confluence and soundness hold in both modes; final states coincide unless a spare right token is held by an exit")

# ---------------------------------------------------------------- 5. readings of 'the comparison bonds'
section("5. Readings of 'Deleting only the comparison bonds opens both exits'")
for name, tags, rerun in [("all bonds, read at once", {'exit','mate','pin'}, False),
                          ("all bonds, then run", {'exit','mate','pin'}, True),
                          ("exit holds only, at once", {'exit'}, False),
                          ("holds on left tokens only, at once", {'mate','pin'}, False),
                          ("holds on left tokens only, then run", {'mate','pin'}, True),
                          ("mate holds only, then run", {'mate'}, True),
                          ("unowned holds only, then run", {'pin'}, True)]:
    ok = 0
    for P, Q in GRID:
        X = Layout(P, Q, **BASE); h = X.g0.copy()
        for b in [b for b, (_, _, t) in h.bonds.items() if t in tags]: h.drop(b)
        if rerun: h, _ = X.run(X.menu(), h)
        ok += X.opened(h) == (True, True)
    print(f"  {name:38} both open in {ok}/{len(GRID)}")
    check((ok == len(GRID)) == (name in ("all bonds, read at once", "all bonds, then run", "exit holds only, at once", "holds on left tokens only, then run", "unowned holds only, then run")), name)

# ---------------------------------------------------------------- 6. event counts
section("6. Event counts implied by each surviving layout")
def formula(P, Q, spare, mode):
    m = min(P, Q) + min(Q + 1, P)
    sp = (P + Q) - m
    built_r = m + (0 if spare in ('omit', 'bare') else sp)
    build = 2 + (P + Q + 1) + built_r
    bonds = 2 * (P + Q + 1) + (sp if spare == 'pinned' else 0)
    run = 2 * m + (sp if spare == 'free' else 0) + (1 if mode == 'inline' else 0)
    return build, bonds, run
for spare, mode in itertools.product(('free', 'omit', 'pinned'), ('dispatch', 'inline')):
    for P, Q in GRID:
        X = Layout(P, Q, **dict(BASE, spare=spare, mode=mode)); _, n = X.run(X.menu())
        check((X.splits, X.nbonds, n) == formula(P, Q, spare, mode))
print("  (P,Q)      spare   mode      splits bonds returns")
for P, Q in [(8, 9), (18, 18), (80, 96)]:
    for spare, mode in itertools.product(('free', 'omit', 'pinned'), ('dispatch', 'inline')):
        b, k, r = formula(P, Q, spare, mode)
        print(f"  ({P:2},{Q:2})   {spare:7} {mode:9} {b:6} {k:5} {r:7}")

# ---------------------------------------------------------------- 7. fractions
section("7. Raw vs reduced fractions in the worked loop")
def raw_w(n):  # t_{n+1} = 1/(n+1)!, divided by 1 - 1/(n+2) = (n+1)/(n+2)
    return (n + 2, math.factorial(n + 1) * (n + 1))
def red(a, b):
    g = math.gcd(a, b); return (a // g, b // g)
def W(n): return Fr(*raw_w(n))
check(raw_w(2) == (4, 18)); check(raw_w(3) == (5, 96))
print("  raw widths n=0..5:", [f"{a}/{b}" for a, b in map(raw_w, range(6))])
ROWS = [((1, 4), 2, Fr(2, 9), (8, 9)), ((2, 9), 2, Fr(2, 9), (18, 18)), ((1, 16), 3, Fr(5, 96), (80, 96))]
def stop(tol, start=0):
    n = start
    while W(n) > tol: n += 1
    return n
def load(n, tol, how):
    a, b = raw_w(n); c, d = tol
    if how in ('reduced', 'both_reduced'): a, b = red(a, b)
    P, Q = a * d, b * c
    if how in ('cross_reduced', 'both_reduced'): P, Q = red(P, Q)
    if how == 'capped': P, Q = min(2, math.ceil(Fr(P, Q))), 1
    return P, Q
for how in ('reduced', 'raw', 'cross_reduced', 'both_reduced', 'capped'):
    got = [load(stop(Fr(*t)), t, how) for t, *_ in ROWS]
    same_deg = all(stop(Fr(*t)) == n and (load(n, t, how)[0] <= load(n, t, how)[1]) for t, n, *_ in ROWS)
    exact = got == [r[3] for r in ROWS]
    print(f"  {how:14} loads {got}  same verdicts={same_deg}  matches printed checks={exact}")
    check(same_deg); check(exact == (how == 'reduced'))
for t, n, w, pq in ROWS:
    check(stop(Fr(*t)) == n and W(n) == w)
    X = Layout(*pq, **BASE); g, _ = X.run(X.menu()); check(X.finish(g) == (True, False))
starts = [s for s in range(5) if all(stop(Fr(*t), s) == n for t, n, *_ in ROWS)]
print("  loop start degrees consistent with the table:", starts); check(starts == [0, 1, 2])
# the whole loop on the live graph for several surviving layouts
for cfg in [BASE, dict(pair='reversed', site='both', spare='omit', shape='T', ends='all', mode='inline'),
            dict(pair='perm', site='left_shared', spare='pinned', shape='mixed', ends='spread', mode='dispatch')]:
    for t, n, w, pq in ROWS:
        k = 0
        while True:
            X = Layout(*load(k, t, 'reduced'), **cfg); g, _ = X.run(X.menu()); a, b = X.finish(g)
            if a: break
            assert b; k += 1
        check(k == n)

# ---------------------------------------------------------------- 8. the 49 pairs
section("8. Candidates for '127 finite D/T words, 49 comparison pairs'")
cum = {k: sum(2 ** i for i in range(k + 1)) for k in range(10)}
check([k for k, v in cum.items() if v == 127] == [6])
print("  127 = all D/T words of length 0..6 (1+2+...+64)")
cands = {
 "{0..6} x {0..6}": [(p, q) for p in range(7) for q in range(7)],
 "{1..7} x {1..7}": [(p, q) for p in range(1, 8) for q in range(1, 8)],
 "ordered pairs from 0..9 with p != q": [(p, q) for p in range(10) for q in range(10) if p != q],
 "unordered p <= q in 0..9": [(p, q) for p in range(10) for q in range(p, 10)],
 "p+q <= 9": [(p, s - p) for s in range(10) for p in range(s + 1)],
}
cands = {k: v for k, v in cands.items() if v}
cands["{0..48} x {fixed}"] = [(p, 24) for p in range(49)]
cands["p in 3..9, q in p-3..p+3"] = [(p + 3, p + d) for p in range(7) for d in range(7)]
for k, v in cands.items():
    print(f"  {k:40} size {len(v)}{'  <-- 49' if len(v) == 49 else ''}")
# exhaustive search over natural families
fam = []
for lo in range(3):
    for hi in range(lo, 60):
        n = hi - lo + 1
        for name, sz in [("square grid", n * n), ("p != q", n * (n - 1)), ("p <= q", n * (n + 1) // 2), ("p < q", n * (n - 1) // 2)]:
            if sz == 49: fam.append(f"{name} on {lo}..{hi}")
for s in range(60):
    if (s + 1) * (s + 2) // 2 == 49: fam.append(f"p+q <= {s}")
for a in range(1, 50):
    if 49 % a == 0 and a != 7: fam.append(f"rectangle {a} x {49 // a}")
print("  natural families with exactly 49 members:", "; ".join(fam))
check("square grid on 0..6" in fam)
for lo in (0, 1):
    for p, q in itertools.product(range(lo, lo + 7), repeat=2):
        X = Layout(p, q, **BASE); m = X.menu()
        g1, _ = X.run(m); g2, _ = X.run(m[::-1])
        check(X.opened(g1) == expect(p, q) and g1.key() == g2.key())

# ---------------------------------------------------------------- 9. section 09 counts
section("9. The event counts of section 09")
def parse(w, i, sort):
    def N(i):
        j = w.index('B', i); return ('n', 1 + w[i:j].count('D') + 2 * w[i:j].count('T'), 1), j + 1
    if sort == 'O':
        if w[i] != 'R': return N(i)
        if w[i + 1] == 'R': return parse(w, i + 2, 'E')
        a, i = N(i + 1); b, i = N(i); return ('n', a[1], b[1]), i
    op = w[i:i + 2]; a, i = parse(w, i + 2, 'O'); b, i = parse(w, i, 'O'); return (op, a, b), i
def ev(t):
    if t[0] == 'n': return t[1:]
    (a, b), (c, d) = ev(t[1]), ev(t[2])
    return {'BD': (a*d + c*b, b*d), 'BT': (a*d - c*b, b*d), 'BB': (a*c, b*d), 'BR': (a*d, b*c)}[t[0]]
def ops(t): return [] if t[0] == 'n' else ops(t[1]) + ops(t[2]) + [t]
S09 = [('S2', 'BDRRBDBRRBRBBRRBRRRBRBBDB', (5, 2), 14, 25),
       ('W2', 'BRRRBRRRBRRRBRBBDBTBRRBTBRRBRBTDB', (4, 18), 32, 44),
       ('S2+W2', 'BDRRBDRRBDBRRBRBBRRBRRRBRBBDBRRBRRRBRRRBRRRBRBBDBTBRRBTBRRBRBTDB', (98, 36), 171, 204)]
for name, w, raw, c, r in S09:
    t, i = parse(w, 0, 'E'); check(i == len(w) and ev(t) == raw)
    print(f"  {name:6} raw {raw[0]}/{raw[1]} reproduced from the unfolded word; {len(ops(t))} operator nodes; construction {c}, restoration {r} (+{r-c})")
# Could any comparator layout loaded from these packets reproduce all three (construction, restoration) pairs?
hits = 0; tried = 0
for spare, mode, mult in itertools.product(('free', 'omit', 'pinned'), ('dispatch', 'inline'), (1, 2)):
    for form in ('raw', 'reduced'):
        tried += 1; ok = True
        for _, _, raw, c, r in S09:
            P, Q = raw if form == 'raw' else red(*raw)
            b, k, n = formula(P, Q, spare, mode)
            ok &= (mult * b + k, mult * n) == (c, r) or (mult * b, mult * n) == (c, r)
        hits += ok
print(f"  comparator layouts whose counts equal the three section 09 rows: {hits}/{tried}")
check(hits == 0)

# ---------------------------------------------------------------- 10. A.3
section("10. The capped encoding of section A.3")
good = []
for cap in range(0, 6):
    ok = all((min(cap, math.ceil(Fr(i, 8) / e)) <= 1) == (Fr(i, 8) <= e) for i in range(40) for e in (Fr(1, 4), Fr(1, 3), Fr(1)))
    if ok: good.append(cap)
print("  caps for which min(cap, ceil(w/eps)) <= 1 decides w <= eps:", good); check(good == [2, 3, 4, 5])
for cap in (2, 3):
    for k in range(6):
        X = Layout(min(cap, k), 1, **BASE); g, _ = X.run(X.menu()); check(X.opened(g)[0] == (k <= 1))

print(f"\nTOTAL CHECKS {TOTAL[0]}")
print(f"TOTAL MISMATCHES {TOTAL[1]}")
sys.exit(1 if TOTAL[1] else 0)
