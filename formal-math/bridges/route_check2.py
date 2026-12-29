#!/usr/bin/env python3
"""Empirical check of the routers proved in ShortestRouteBlockers.lean.

Each router is compared with an independent Dijkstra or BFS for n up to 10000.
Costs are integers so comparisons are exact. Blockers, tolls and X are routing
extensions, not part of the paper.
"""
import heapq
import random
from collections import deque

N = 10000
INF = float("inf")
TOTAL = 0


def record(m):
    global TOTAL
    TOTAL += m
    return m


def half_ceil(m):
    return m // 2 + m % 2


def dijkstra(limit, edges):
    dist = {1: 0}
    pq = [(0, 1)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for v, c in edges(u):
            if v <= limit and d + c < dist.get(v, INF):
                dist[v] = d + c
                heapq.heappush(pq, (d + c, v))
    return dist


def bfs(limit, succ):
    dist = {1: 0}
    q = deque([1])
    while q:
        u = q.popleft()
        for v in succ(u):
            if v <= limit and v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def dt_succ(B):
    return lambda u: [v for v in (u + 1, u + 2) if v <= len(B) - 1 and not B[v]]


# ---------- routers, transcribed from the Lean definitions ----------

def route(B, n):
    """Adaptive router: T if k+2 <= n and open, else D if open, else None."""
    k, w = 1, []
    while k < n:
        if k + 2 <= n and not B[k + 2]:
            k += 2; w.append("T")
        elif not B[k + 1]:
            k += 1; w.append("D")
        else:
            return None
    return w


def route_lengths(B, n_max):
    """Length of route(B, n) for every n, sharing the common prefix.

    Before the last step the router's moves do not depend on n, so one walk
    gives the same lengths as calling route(B, n) separately. Checked below
    against the literal router.
    """
    out = [None] * (n_max + 1)
    k, l = 1, 0
    out[1] = 0
    while k < n_max:
        if not B[k + 1]:
            out[k + 1] = l + 1          # final D when n = k+1
        if k + 2 <= n_max and not B[k + 2]:
            k += 2
        elif not B[k + 1]:
            k += 1
        else:
            break
        l += 1
        out[k] = l
    return out


def criterion(B, n_max):
    """reachable_iff': n open and no k with 1 < k, k+1 < n, both blocked."""
    ok = [False] * (n_max + 1)
    wall = False
    for n in range(1, n_max + 1):
        if n >= 4 and B[n - 2] and B[n - 1]:
            wall = True
        ok[n] = (not B[n]) and not wall
    return ok


def formulas(B, n_max):
    """formula, extra_steps and the bound, for every n (valid where reachable)."""
    res = [None] * (n_max + 1)
    m = closed = odd = 0
    start = 1
    for n in range(1, n_max + 1):
        if n >= 3 and B[n - 1]:
            g = (n - 2) - start
            closed += half_ceil(g); odd += g % 2; m += 1
            start = n
        if not B[n]:
            g = n - start
            res[n] = (m + closed + half_ceil(g), (odd + g % 2) // 2, half_ceil(m))
    return res


def dp(eD, eT, n_max):
    best = [INF] * (n_max + 1)
    best[1] = 0
    if n_max >= 2:
        best[2] = eD(2)
    for k in range(3, n_max + 1):
        best[k] = min(best[k - 1] + eD(k), best[k - 2] + eT(k))
    return best


def gdp_pull(F, B, n_max):
    """Literal transcription of the Lean table: scan all predecessors."""
    t = [None] * (n_max + 1)
    t[1] = 0
    for v in range(2, n_max + 1):
        if B[v]:
            continue
        c = [t[u] + 1 for u in range(1, v) if t[u] is not None and any(f(u) == v for f in F)]
        t[v] = min(c) if c else None
    return t


def gdp(F, B, n_max):
    """Same recurrence best(v) = min(best(u)+1 over u<v with a move u->v),
    filled in increasing order of u."""
    t = [None] * (n_max + 1)
    t[1] = 0
    for u in range(1, n_max + 1):
        if t[u] is None:
            continue
        for f in F:
            v = f(u)
            assert v > u
            if v <= n_max and not B[v] and (t[v] is None or t[u] + 1 < t[v]):
                t[v] = t[u] + 1
    return t


def clog(r, x):
    l, p = 0, 1
    while p < x:
        p *= r; l += 1
    return l


# ---------- tests ----------

def isolated(rng, p, M=N):
    B = [False] * (M + 1)
    for k in range(2, M + 1):
        B[k] = (not B[k - 1]) and rng.random() < p
    return B


def uniform(rng, p, M=N):
    return [k >= 2 and rng.random() < p for k in range(M + 1)]


def check_blocks(B, M, literal):
    ref = bfs(M, dt_succ(B))
    lens, crit, form = route_lengths(B, M), criterion(B, M), formulas(B, M)
    s = dict(reach=0, unreach=0, open_unreach=0, crit=0, router=0, formula=0, bound=0, lit=0, maxextra=0)
    for n in range(1, M + 1):
        d = ref.get(n)
        s["crit"] += crit[n] != (d is not None)
        s["router"] += lens[n] != d
        if d is None:
            s["unreach"] += 1
            s["open_unreach"] += not B[n]
            continue
        s["reach"] += 1
        f, e, ub = form[n]
        extra = d - half_ceil(n - 1)
        s["formula"] += (f != d) or (e != extra)
        s["bound"] += not (0 <= extra <= ub)
        s["maxextra"] = max(s["maxextra"], extra)
    for n in literal:
        w = route(B, n)
        d = ref.get(n)
        if w is None or d is None:
            s["lit"] += (w is None) != (d is None)
            continue
        k, ok = 1, True
        for mv in w:
            k += 1 if mv == "D" else 2
            ok &= not B[k]
        s["lit"] += not (ok and k == n and len(w) == d)
    for key in ("crit", "router", "formula", "bound", "lit"):
        record(s[key])
    return s


def part1(rng):
    print(f"== 1. Blocked counts, n = 1..{N}, reference = BFS ==")
    print("Literal router run in full on every 50th target, all of 1..300, and 10000;")
    print("every other target uses the shared-prefix form of the same router.")
    lit = sorted(set(range(1, 301)) | set(range(50, N + 1, 50)))
    hdr = f"{'layout':>16} {'p':>6} {'reach':>6} {'unreach':>8} {'open-unr':>8} {'crit':>5} {'router':>6} {'literal':>7} {'formula':>7} {'bound':>5} {'max+':>5}"
    print("Mismatch columns: crit, router, literal, formula, bound. max+ = largest extra steps.")
    print(hdr)
    cases = [("isolated", p, isolated(rng, p)) for p in (0.01, 0.05, 0.1, 0.2, 0.4, 0.7, 1.0)]
    cases += [("unconstrained", p, uniform(rng, p)) for p in (0.005, 0.01, 0.02, 0.05, 0.1, 0.3)]
    for p in (0.05, 0.2, 0.4):
        B, w = isolated(rng, p), rng.randint(5000, 9000)
        B[w] = B[w + 1] = True
        cases.append(("one late wall", p, B))
    for name, p, B in cases:
        s = check_blocks(B, N, lit)
        print(f"{name:>16} {p:>6} {s['reach']:>6} {s['unreach']:>8} {s['open_unreach']:>8} {s['crit']:>5} "
              f"{s['router']:>6} {s['lit']:>7} {s['formula']:>7} {s['bound']:>5} {s['maxextra']:>5}")

    s = check_blocks(isolated(rng, 0.1), N, range(1, N + 1))
    print(f"Literal router on every target 1..{N} (isolated, p=0.1): mismatches {s['lit']}")

    print("\nReachability criterion on many independent unconstrained layouts (n = 1..200):")
    for p in (0.05, 0.1, 0.2, 0.3, 0.5):
        agg = dict.fromkeys(("reach", "unreach", "open_unreach", "crit", "router", "formula", "bound", "lit"), 0)
        for _ in range(200):
            s = check_blocks(uniform(rng, p, 200), 200, range(1, 201, 10))
            for k in agg:
                agg[k] += s[k]
        print(f"  p={p}: 200 layouts, reachable {agg['reach']}, unreachable {agg['unreach']} "
              f"({agg['open_unreach']} of them open), criterion mismatches {agg['crit']}, "
              f"other mismatches {agg['router'] + agg['formula'] + agg['bound'] + agg['lit']}")

    # exhaustive over all layouts of counts 2..12
    M, bad, unr = 12, 0, 0
    for mask in range(1 << (M - 1)):
        B = [False, False] + [bool(mask >> i & 1) for i in range(M - 1)]
        s = check_blocks(B, M, range(1, M + 1))
        bad += s["crit"] + s["router"] + s["formula"] + s["bound"] + s["lit"]
        unr += s["unreach"]
    print(f"Exhaustive: all {1 << (M - 1)} layouts on 2..{M}, {unr} unreachable targets, mismatches {bad}")

    B = [k == 3 for k in range(5)]
    print(f"Example: 3 blocked, n=4 -> {''.join(route(B, 4))}")
    record(route(B, 4) != ["D", "T"])


def part2(rng):
    print(f"\n== 2. Tolls and per-node costs, n = 1..{N}, reference = Dijkstra ==")
    for cD, cT, p in ((1, 1, 0.2), (1, 1, 1.0), (2, 3, 0.5), (1, 5, 0.5), (5, 1, 0.3), (3, 6, 1.0)):
        toll = [rng.randint(1, 9) if rng.random() < p else 0 for _ in range(N + 1)]
        ref = dijkstra(N, lambda u: [(v, c + toll[v]) for v, c in ((u + 1, cD), (u + 2, cT)) if v <= N])
        got = dp(lambda v: cD + toll[v], lambda v: cT + toll[v], N)
        bad = record(sum(got[n] != ref[n] for n in range(1, N + 1)))
        print(f"  tolls on {int(p * 100)}% of counts, cD={cD} cT={cT}: mismatches {bad}")
    eD = [rng.randint(1, 20) for _ in range(N + 1)]
    eT = [rng.randint(1, 40) for _ in range(N + 1)]
    ref = dijkstra(N, lambda u: [(v, c[v]) for v, c in ((u + 1, eD), (u + 2, eT)) if v <= N])
    got = dp(eD.__getitem__, eT.__getitem__, N)
    print(f"  independent random cost per edge: mismatches {record(sum(got[n] != ref[n] for n in range(1, N + 1)))}")
    bad = 0
    pairs = ((1, 1), (2, 1), (3, 5), (1, 2), (2, 5), (1, 3), (10, 21))
    for cD, cT in pairs:
        got = dp(lambda v: cD, lambda v: cT, N)
        bad += sum(got[n] != (n - 1) // 2 * min(cT, 2 * cD) + (n - 1) % 2 * cD for n in range(1, N + 1))
    print(f"  no tolls vs closed form, {len(pairs)} cost pairs: mismatches {record(bad)}")
    toll = lambda v: 2 if v == 3 else 0
    v = dp(lambda k: 1 + toll(k), lambda k: 1 + toll(k), 6)[6]
    print(f"  Example: toll 2 on 3, n=6 -> DP cost {v}")
    record(v != 3)


def part3(rng):
    print(f"\n== 3. General forward moves, n = 1..{N}, reference = BFS ==")
    print("  The DP uses the proved recurrence, filled forward; counts 1..10 are never blocked.")
    D, T, X = (lambda k: k + 1), (lambda k: k + 2), (lambda k: 2 * k)
    sets = {
        "D,T,X": [D, T, X],
        "D,X": [D, X],
        "T,X": [T, X],
        "D,X,3k": [D, X, lambda k: 3 * k],
        "X,+5,k+k%7+1": [X, lambda k: k + 5, lambda k: k + k % 7 + 1],
        "X,2k+1": [X, lambda k: 2 * k + 1],
    }
    for name, F in sets.items():
        for p in (0.0, 0.3):
            B = [b and k > 10 for k, b in enumerate(uniform(rng, p))]
            ref = bfs(N, lambda u: [f(u) for f in F if f(u) <= N and not B[f(u)]])
            got = gdp(F, B, N)
            bad = record(sum(got[n] != ref.get(n) for n in range(1, N + 1)))
            small = gdp_pull(F, B, 300)
            bad2 = record(sum(small[n] != got[n] for n in range(1, 301)))
            print(f"  {{{name}}} blocked {int(p * 100)}%: reachable {len(ref)}, mismatches {bad}, "
                  f"literal-pull mismatches (n<=300) {bad2}")
    B = [False] * (N + 1)
    got = gdp(sets["D,T,X"], B, N)
    viol = record(sum(not (clog(2, (n + 4) // 3) <= got[n] and n.bit_length() - 1 <= got[n]) for n in range(1, N + 1)))
    gap = max(got[n] - clog(2, (n + 4) // 3) for n in range(1, N + 1))
    print(f"  D,T,X log2 lower bounds: violations {viol}; largest gap to ceil(log2 ceil((n+2)/3)) = {gap}")
    F = sets["D,X,3k"]
    got3 = gdp(F, B, N)
    viol = record(sum(clog(3, n) > got3[n] for n in range(1, N + 1)))
    print(f"  D,X,3k bound ceil(log3 n): violations {viol}")
    print(f"  Order: DX -> {X(D(1))}, XD -> {D(X(1))}; distance to 10 with D,T,X = {got[10]}")
    record((X(D(1)), D(X(1)), got[10]) != (4, 3, 3))


if __name__ == "__main__":
    rng = random.Random(20261229)
    part1(rng); part2(rng); part3(rng)
    print(f"\nTOTAL MISMATCHES: {TOTAL}")
    raise SystemExit(1 if TOTAL else 0)
