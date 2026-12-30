#!/usr/bin/env python3
"""Independent checks for FrontierB (increment, finite determination, tiling)."""
import itertools, random
from collections import Counter
from fractions import Fraction as Fr
from math import comb

counts, bad = Counter(), Counter()
def check(name, ok):
    counts[name] += 1
    if not ok:
        bad[name] += 1
        if bad[name] < 4: print("MISMATCH", name)
rng = random.Random(20261229)

# ---------- 1. increment
def words(m):
    if m == 0: return [""]
    if m == 1: return ["D"]
    return ["D" + w for w in words(m - 1)] + ["T" + w for w in words(m - 2)]
def character(t, d, n):
    a, b = 1, t
    for _ in range(n): a, b = b, t * b - d * a
    return a
def satake(s, e, n):
    a, b = 2, s
    for _ in range(n): a, b = b, s * b - e * a
    return a
def total(a, b, m): return sum(a ** w.count("D") * b ** w.count("T") for w in words(m))
def gain(w): return w.count("D") + 2 * w.count("T")

brute = [[] for _ in range(13)]
for L in range(13):
    for t in itertools.product("DT", repeat=L):
        w = "".join(t)
        if gain(w) <= 12: brute[gain(w)].append(w)
for m in range(13):
    W = words(m)
    check("words exhaustive", sorted(W) == sorted(brute[m]))
    check("shortest = ceil(m/2)", min(map(len, W)) == (m + 1) // 2 and max(map(len, W)) == m)
    check("parity", all(w.count("D") % 2 == m % 2 for w in W))
    for _ in range(10):
        t, d = rng.randint(-6, 6), rng.randint(-6, 6)
        check("character = weighted words", character(t, d, m) == total(t, -d, m))
        check("character parity", character(-t, d, m) == (-1) ** m * character(t, d, m))
        if m >= 2: check("satakePow", satake(t, d, m) == total(t, -d, m + 0) - d * total(t, -d, m - 2))
        al, be = rng.randint(-5, 5), rng.randint(-5, 5)
        check("complete homogeneous", sum(al ** i * be ** (m - i) for i in range(m + 1)) == total(al + be, -al * be, m))

# ---------- 2. determination
def trees(m):
    if m == 1: return [("v", i) for i in range(3)]
    return [(op, a, b) for i in range(1, m) for a in trees(i) for b in trees(m - i) for op in "+*"]
def ev(e, p):
    if e[0] == "v": return p[e[1]]
    a, b = ev(e[1], p), ev(e[2], p)
    return a + b if e[0] == "+" else a * b
def poly(e):
    if e[0] == "v": return Counter({tuple(int(i == e[1]) for i in range(3)): 1})
    a, b = poly(e[1]), poly(e[2])
    if e[0] == "+": return a + b
    c = Counter()
    for u, i in a.items():
        for v, j in b.items(): c[tuple(x + y for x, y in zip(u, v))] += i * j
    return c
def key(c): return tuple(sorted(c.items()))
def leaves(e): return 1 if e[0] == "v" else leaves(e[1]) + leaves(e[2])
def probe(e, n): return ev(e, (2 ** n, 3 ** n, 5 ** n))
def code(u): return 2 ** u[0] * 3 ** u[1] * 5 ** u[2]

T = [e for m in range(1, 5) for e in trees(m)]
check("A.6 candidate count 3477", len(T) == 3477)
X, Y, Z = ("v", 0), ("v", 1), ("v", 2)
f0 = ("*", ("+", X, Y), Z)
fx = (Fr(1, 3), Fr(1, 2), Fr(2))
K = [key(poly(e)) for e in T]
k0 = key(poly(f0))
check("A.6 12 trees share the polynomial", K.count(k0) == 12)
check("A.6 110 share only the value", sum(1 for e, k in zip(T, K) if ev(e, fx) == ev(f0, fx) and k != k0) == 110)
reps = {}
for e, k in zip(T, K):
    reps.setdefault(k, e)
    c = poly(e)
    check("term bound", sum(c.values()) <= 2 ** (leaves(e) - 1))
    check("probe = power sum", all(probe(e, n) == sum(i * code(u) ** n for u, i in c.items()) for n in range(3)))
for n0 in (0, 1, 5):
    seen = {}
    for e, k in zip(T, K):
        sig = tuple(probe(e, n0 + i) for i in range(2 ** 4 + 1))
        check("window determines polynomial", seen.setdefault(sig, k) == k)

# random signed combinations: any window of length s+1
def rank(rows):
    A = [[Fr(x) for x in r] for r in rows]; r = 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            q = A[i][c] / A[r][c]
            A[i] = [x - q * y for x, y in zip(A[i], A[r])]
        r += 1
    return r
for _ in range(200):
    s = rng.randint(1, 6); xs = rng.sample([v for v in range(-9, 10) if v], s); n0 = rng.randint(0, 8)
    check("window Vandermonde full rank", rank([[x ** (n0 + n) for x in xs] for n in range(s + 1)]) == s)

# forests
def run(k, steps):
    live, fans, nxt = set(range(k)), {}, k
    for _ in range(steps):
        term = [v for v, D in fans.items() if all(c in live for c in D)]
        if term and rng.random() < 0.35:
            v = rng.choice(term); live -= set(fans.pop(v)); live.add(v)
        else:
            v = rng.choice(sorted(live)); a = rng.choice((2, 3))
            D = list(range(nxt, nxt + a)); nxt += a
            live.remove(v); live |= set(D); fans[v] = D
        kids = {c for D in fans.values() for c in D}
        check("receipts determine leaves", {c for c in set(range(k)) | kids if c not in fans} == live)
for _ in range(300): run(rng.randint(1, 4), 25)
for P in range(12):
    for Q in range(12):
        A, B = P <= Q, Q + 1 <= P
        check("either rail gives verdict", A == (not B))
for _ in range(300):
    a, b = rng.randint(1, 50), rng.randint(1, 50)
    s, d = a + b, a - b
    check("sum and difference give lanes", ((s + d) // 2, (s - d) // 2) == (a, b))

# ---------- 3. tiling
def tile(q, v): return tuple(c if u == v else c + 1 for u, c in enumerate(q))
for d in (1, 2, 3):
    for m in range(0, 4):
        nodes = list(itertools.product(range(m), repeat=d))
        taken = {(tile(q, v), v) for q in nodes for v in range(d)}
        free = [(t, v) for t in itertools.product(range(m + 1), repeat=d) for v in range(d) if (t, v) not in taken]
        check("free slots of array", len(taken) == d * m ** d and len(free) == d * ((m + 1) ** d - m ** d))
def has_cycle(d, m):
    par = {}
    def find(x):
        par.setdefault(x, x)
        while par[x] != x: x = par[x]
        return x
    for q in itertools.product(range(m), repeat=d):
        for v in range(d):
            a, b = find(("n", q)), find(("t", tile(q, v)))
            if a == b: return True
            par[a] = b
    return False
check("array cycle at d=3, m=2", has_cycle(3, 2))
check("no array cycle at d=2", not any(has_cycle(2, m) for m in range(6)))
for m in range(1, 9):
    for a in (2, 3):
        check("replication = Kronecker mass", sum(1 for _ in range(m) for _ in range(a)) == len(list(itertools.product(range(m), range(a)))))
        if m >= 3: check("replication < power", m * a < a ** m)
for nu in range(9):
    a, b = rng.randint(1, 9), rng.randint(1, 9)
    for k in range(nu + 1):
        s = 0
        for bits in itertools.product((0, 1), repeat=nu):
            if sum(bits) == k:
                p = 1
                for x in bits: p *= b if x else a
                s += p
                check("gln words index = gain - length", gain("".join("T" if x else "D" for x in bits)) == nu + k)
        check("gln words weight", s == comb(nu, k) * b ** k * a ** (nu - k))

for n, c in counts.items(): print(f"{n}: {c}")
print(f"TOTAL checks: {sum(counts.values())}, mismatches: {sum(bad.values())}")
raise SystemExit(1 if bad else 0)
