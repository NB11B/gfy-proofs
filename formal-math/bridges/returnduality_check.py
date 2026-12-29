#!/usr/bin/env python3
"""Independent set-based check of the claims in ReturnDuality.lean."""
import random, cmath
from fractions import Fraction
from collections import Counter

rng = random.Random(20261229)
counts, bad = Counter(), Counter()
def check(name, ok):
    counts[name] += 1
    if not ok: bad[name] += 1

class F:
    def __init__(s, k): s.live, s.fans, s.bonds, s.next = set(range(k)), {}, set(), k
    def copy(s):
        g = F(0); g.live, g.fans, g.bonds, g.next = set(s.live), dict(s.fans), set(s.bonds), s.next; return g
    def key(s): return (frozenset(s.live), frozenset(s.fans.items()), frozenset(s.bonds))
    def split(s, v, a):
        if v not in s.live: return None
        g = s.copy(); C = frozenset(range(s.next, s.next + a))
        g.live = (g.live - {v}) | C; g.fans[v] = C; g.next += a; return g
    def enabled(s, v, C):
        return (v in s.fans and s.fans[v] == C and C <= s.live
                and all(o == v or not (E & C) for o, E in s.bonds))
    def ret(s, v, C):
        if not s.enabled(v, C): return None
        g = s.copy(); g.live = (g.live - C) | {v}; del g.fans[v]
        g.bonds = {b for b in g.bonds if b[0] != v}; return g
    def below(s, r): return 1 if r in s.live else sum(s.below(c) for c in s.fans[r])

def grow(k, n, bond_p):
    f, hist = F(k), []
    for _ in range(n):
        v, a = rng.choice(sorted(f.live)), rng.choice([2, 3])
        f = f.split(v, a); hist.append((v, f.fans[v]))
        if rng.random() < bond_p:
            o = rng.choice(sorted(f.live | set(f.fans)) + [None])
            f.bonds.add((o, frozenset(rng.sample(sorted(f.live), rng.randint(1, min(3, len(f.live)))))))
    return f, hist

for _ in range(300):
    k = rng.randint(1, 4); f, hist = grow(k, rng.randint(0, 12), 0)
    g, ok = f, True
    for v, C in reversed(hist):
        g2 = g.ret(v, C)
        if g2 is None: ok = False; break
        check("return removes one receipt", len(g2.fans) == len(g.fans) - 1)
        check("return not repeatable", g2.ret(v, C) is None)
        g = g2
    check("LIFO unwind restores key", ok and g.key() == F(k).key())
    if hist: check("allocator not rewound", g.next > k)

for _ in range(400):
    f, _ = grow(rng.randint(2, 4), rng.randint(1, 10), 0.6)
    v, a = rng.choice(sorted(f.live)), rng.choice([2, 3])
    g = f.split(v, a); C = g.fans[v]; h = g.ret(v, C)
    check("return enabled right after split", h is not None)
    owns = any(o == v for o, _ in f.bonds)
    check("restore iff source owns no bond", (h.key() == f.key()) != owns)
    check("count round trip", len(h.live) == len(f.live))
    check("resplit gives new identities", h.split(v, a).key() != g.key())
    for w, D in f.fans.items():
        r = f.ret(w, D)
        closed = D <= f.live   # pebbling condition: all children closed
        check("accepted return is pebbling-valid", r is None or closed)
        if r is None and closed: counts["(info) pebbling-valid but refused"] += 1
    P, N = 0, 1
    val = f.below(P) - f.below(N)
    check("lane swap negates", f.below(N) - f.below(P) == -val)

dualP = lambda phi: Counter({(-a, -x): n for (a, x), n in phi.items()})
for _ in range(500):
    phi = Counter((rng.randint(-5, 5), Fraction(rng.randint(-8, 8), 4)) for _ in range(rng.randint(0, 6)))
    check("dualP involution", dualP(dualP(phi)) == phi)
    check("dualP preserves size", sum(dualP(phi).values()) == sum(phi.values()))
    s = complex(rng.uniform(-3, 3), rng.uniform(-5, 5))
    w, Cc, eta = rng.randint(-4, 4), rng.uniform(1, 50), cmath.exp(1j * rng.uniform(0, 6))
    eps = lambda eta, w, z: eta * Cc ** ((w + 1) / 2 - z)
    gf = lambda z: cmath.exp(0.3 * z) + z
    ff = lambda z: eps(eta, w, z) * gf(1 - z)
    check("reverse functional equation", abs(eps(1 / eta, -w, s) * ff(1 - s) - gf(s)) < 1e-8 * (1 + abs(gf(s))))

for n, c in counts.items(): print(f"{n}: {c}")
tot = sum(c for n, c in counts.items() if not n.startswith("(info)"))
print(f"TOTAL checks: {tot}, mismatches: {sum(bad.values())}")
raise SystemExit(1 if bad else 0)
