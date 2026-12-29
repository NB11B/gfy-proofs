#!/usr/bin/env python3
"""Empirical check: is the shortest D/T word (Theorem 1) a cheapest route?

Graph: nodes are leaf counts, D: n -> n+1 (cost cD), T: n -> n+2 (cost cT).
Costs are integers so that comparisons are exact.
The obstacle and non-commuting variants are test extensions, not part of the paper.
"""
import heapq
import random

N = 10000


def dijkstra(start, limit, edges):
    """edges(u) yields (v, cost, label). Returns dist and predecessor maps."""
    dist, prev = {start: 0}, {}
    pq = [(0, start)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for v, c, lab in edges(u):
            if v > limit:
                continue
            nd = d + c
            if v not in dist or nd < dist[v]:
                dist[v] = nd
                prev[v] = (u, lab)
                heapq.heappush(pq, (nd, v))
    return dist, prev


def route(prev, v):
    out = []
    while v in prev:
        v, lab = prev[v]
        out.append(lab)
    return "".join(reversed(out))


def greedy(n):
    q, r = divmod(n - 1, 2)
    return "T" * q + "D" * r


def cost(w, cD, cT):
    return w.count("D") * cD + w.count("T") * cT


def closed_form(n, cD, cT):
    q, r = divmod(n - 1, 2)
    return q * min(cT, 2 * cD) + r * cD


def plain(cD, cT):
    return lambda u: ((u + 1, cD, "D"), (u + 2, cT, "T"))


def part1():
    print(f"== 1. Plain leaf-count graph, n = 1..{N} ==")
    print(f"{'cD':>4} {'cT':>4}  {'cT<=2cD':8} {'closed-form mismatches':>22} {'greedy suboptimal':>18} {'all-D suboptimal':>17}")
    pairs = [(1, 1), (2, 1), (3, 5), (2, 3), (1, 2), (5, 10), (2, 5), (1, 3), (3, 7), (10, 21)]
    for cD, cT in pairs:
        dist, _ = dijkstra(1, N, plain(cD, cT))
        mism = g_bad = d_bad = 0
        for n in range(1, N + 1):
            q, r = divmod(n - 1, 2)
            mism += dist[n] != closed_form(n, cD, cT)
            g_bad += q * cT + r * cD > dist[n]
            d_bad += (n - 1) * cD > dist[n]
        assert mism == 0
        assert g_bad == (0 if cT <= 2 * cD else N - 2)
        assert d_bad == (0 if cT >= 2 * cD else N - 2)
        print(f"{cD:>4} {cT:>4}  {str(cT <= 2 * cD):8} {mism:>22} {g_bad:>18} {d_bad:>17}")
    dist, _ = dijkstra(1, N, plain(1, 1))
    assert all(dist[n] == (n - 1) // 2 + (n - 1) % 2 == len(greedy(n)) for n in range(1, N + 1))
    print("Unit costs: Dijkstra length == ceil((n-1)/2) for every n.")
    print("Greedy is optimal exactly when cT <= 2cD; otherwise it fails for every n >= 3.")


def blocked_graph(blocked, cD=1, cT=1):
    return lambda u: [e for e in ((u + 1, cD, "D"), (u + 2, cT, "T")) if e[0] not in blocked]


def walk(w, blocked):
    u = 1
    for s in w:
        u += 1 if s == "D" else 2
        if u in blocked:
            return False
    return True


def online_greedy(n, blocked, cD=1, cT=1):
    """Take T whenever it fits and is open, else D. None if stuck."""
    u, w = 1, []
    while u < n:
        if u + 2 <= n and u + 2 not in blocked:
            u += 2; w.append("T")
        elif u + 1 not in blocked:
            u += 1; w.append("D")
        else:
            return None
    return "".join(w)


def show_blocked(n, blocked):
    dist, prev = dijkstra(1, n, blocked_graph(blocked))
    g = online_greedy(n, blocked)
    fixed = greedy(n)
    print(f"  n={n}, blocked={sorted(blocked)}: fixed {fixed} "
          f"{'ok' if walk(fixed, blocked) else 'hits an obstacle'}; adaptive greedy {g} (cost {len(g)}); "
          f"Dijkstra {route(prev, n)} (cost {dist[n]})")


def random_obstacles(rng, M, p):
    # never block two consecutive counts, so every open count stays reachable
    blocked = set()
    for k in range(2, M + 1):
        if k - 1 not in blocked and rng.random() < p:
            blocked.add(k)
    return blocked


def part2():
    print("\n== 2. Blocked counts (random obstacles), unit costs ==")
    rng = random.Random(20261229)
    M = 2000
    for p in (0.05, 0.1, 0.2):
        blocked = random_obstacles(rng, M, p)
        dist, _ = dijkstra(1, M, blocked_graph(blocked))
        targets = [n for n in range(2, M + 1) if n in dist]
        fixed_bad = sum(not walk(greedy(n), blocked) for n in targets)
        stuck = longer = 0
        for n in targets:
            g = online_greedy(n, blocked)
            if g is None:
                stuck += 1
            elif len(g) > dist[n]:
                longer += 1
            assert dist[n] >= len(greedy(n))  # Theorem 1 remains a lower bound
        print(f"  p={p}: {len(targets)} reachable targets; fixed T^q D^r blocked {fixed_bad}; "
              f"adaptive greedy stuck {stuck}, longer {longer}")
    print("  (Adaptive greedy = take T if it fits and is open, else D. With only +1/+2 moves at")
    print("   unit cost it stayed optimal here; ceil((n-1)/2) stayed a valid lower bound.)")
    print("  Counterexamples for the fixed word T^q D^r:")
    show_blocked(4, {3})
    show_blocked(6, {5})
    show_blocked(5, {3})

    print("\n== 2b. Tolls: entering some counts costs extra (D and T only, base cost 1 each) ==")
    print("  Greedy rule: the cheaper-per-leaf rule from section 1, ignoring tolls (take T if it fits).")

    def toll_graph(toll):
        return lambda u: [(u + 1, 1 + toll.get(u + 1, 0), "D"), (u + 2, 1 + toll.get(u + 2, 0), "T")]

    def tcost(w, toll):
        u, c = 1, 0
        for s in w:
            u += 1 if s == "D" else 2
            c += 1 + toll.get(u, 0)
        return c

    toll = {k: rng.randint(1, 3) for k in range(2, M + 1) if rng.random() < 0.2}
    dist, _ = dijkstra(1, M, toll_graph(toll))
    bad = sum(tcost(greedy(n), toll) > dist[n] for n in range(2, M + 1))
    print(f"  20% of counts tolled: greedy T^q D^r costlier than Dijkstra on {bad} of {M - 1} targets")
    for n, t in ((6, {3: 2}), (7, {3: 2, 5: 2})):
        dist, prev = dijkstra(1, n, toll_graph(t))
        print(f"    n={n}, tolls={t}: greedy {greedy(n)} (cost {tcost(greedy(n), t)}); "
              f"Dijkstra {route(prev, n)} (cost {dist[n]})")


def part3():
    print("\n== 3. Added non-commuting move X: n -> 2n (cost cX) ==")
    print("  Greedy rule: take X if 2u <= n and u >= 3 (X gains more than T), else T if it fits, else D.")
    G = {"D": lambda u: u + 1, "T": lambda u: u + 2, "X": lambda u: 2 * u}

    def ev(w):
        u = 1
        for s in w:
            u = G[s](u)
        return u

    assert ev("DX") != ev("XD")
    print(f"  Order matters: DX -> {ev('DX')}, XD -> {ev('XD')}.")

    def g(n):
        u, w = 1, []
        while u < n:
            s = "X" if u >= 3 and 2 * u <= n else ("T" if u + 2 <= n else "D")
            u = G[s](u); w.append(s)
        return "".join(w)

    for cD, cT, cX in ((1, 1, 1), (1, 1, 3)):
        C = {"D": cD, "T": cT, "X": cX}
        dist, prev = dijkstra(1, N, lambda u: [(f(u), C[s], s) for s, f in G.items()])
        bad = []
        for n in range(1, N + 1):
            w = g(n)
            c = sum(C[s] for s in w)
            if c > dist[n]:
                bad.append((n, w, c))
        print(f"  costs D={cD} T={cT} X={cX}: greedy suboptimal on {len(bad)} of {N} targets")
        for n, w, c in bad[:3]:
            print(f"    n={n}: greedy {w} (cost {c}); Dijkstra {route(prev, n)} (cost {dist[n]})")


if __name__ == "__main__":
    part1(); part2(); part3()
