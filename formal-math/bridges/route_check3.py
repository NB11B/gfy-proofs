#!/usr/bin/env python3
"""Cross-check a Python transcription of the combined dynamic program against Dijkstra.
The Lean file separately proves the dynamic program correct."""
import heapq
import random

APPS = {
    "D": lambda k: k + 1,
    "T": lambda k: k + 2,
    "X": lambda k: 2 * k,
}

def evaluate(a, word, blocked, cost):
    total = 0
    for m in word:
        b = APPS[m](a)
        if b in blocked:
            return None
        total += cost(m, a)
        a = b
    return a, total

def solve(n, moves, blocked, cost):
    best = {1: (0, "")}
    for v in range(2, n + 1):
        best[v] = None
        if v in blocked:
            continue
        for u in range(v - 1, 0, -1):
            if best[u] is None:
                continue
            for m in moves:
                if APPS[m](u) == v:
                    c = best[u][0] + cost(m, u)
                    if best[v] is None or c < best[v][0]:
                        best[v] = (c, best[u][1] + m)
    return best[n]

def dijkstra(n, moves, blocked, cost):
    dist = {1: 0}
    q = [(0, 1)]
    while q:
        c, u = heapq.heappop(q)
        if c != dist[u]:
            continue
        for m in moves:
            v = APPS[m](u)
            if v <= n and v not in blocked:
                nc = c + cost(m, u)
                if v not in dist or nc < dist[v]:
                    dist[v] = nc
                    heapq.heappush(q, (nc, v))
    return dist

def bellman_ford(n, moves, blocked, cost):
    # Independent relaxation; valid for negative costs because the graph is forward-only.
    dist = {1: 0}
    for _ in range(n):
        changed = False
        for u in range(1, n + 1):
            if u not in dist:
                continue
            for m in moves:
                v = APPS[m](u)
                if v <= n and v not in blocked:
                    nc = dist[u] + cost(m, u)
                    if v not in dist or nc < dist[v]:
                        dist[v] = nc
                        changed = True
        if not changed:
            break
    return dist

def main():
    rng = random.Random(20261229)
    total = reachable = mismatches = 0

    def check(n, moves, blocked, cost, ref):
        nonlocal total, reachable, mismatches
        r = solve(n, moves, blocked, cost)
        total += 1
        ok = (None if r is None else r[0]) == ref.get(n)
        if r is not None:
            reachable += 1
            ok = ok and evaluate(1, r[1], blocked, cost) == (n, r[0])
            ok = ok and all(m in moves for m in r[1])
        if not ok:
            mismatches += 1
            print("MISMATCH", n, moves, sorted(blocked), r, ref.get(n))

    # Every blocker layout on counts 2 through 10, with D/T/X and tolls.
    for mask in range(1 << 9):
        blocked = {k for k in range(2, 11) if mask & (1 << (k - 2))}
        base = {"D": 2, "T": 3, "X": 1}
        cost = lambda m, a: base[m] + ((APPS[m](a) * 3) % 4)
        ref = dijkstra(10, "DTX", blocked, cost)
        for n in range(1, 11):
            check(n, "DTX", blocked, cost, ref)
    print(f"Exhaustive blocker layouts: {total} targets, {mismatches} mismatches")

    start = total
    negative = 0
    for _ in range(160):
        moves = rng.choice(["DT", "DTX", "DX", "TX", "X", "D", ""])
        p = rng.choice([0, 0.1, 0.2, 0.35, 0.6])
        blocked = {k for k in range(2, 31) if rng.random() < p}
        signed = rng.random() < 0.25
        lo = -4 if signed else 0
        weights = {(m, k): rng.randint(lo, 8) for m in "DTX" for k in range(1, 31)}
        cost = lambda m, a, weights=weights: weights[m, a]
        ref = (bellman_ford if signed else dijkstra)(30, moves, blocked, cost)
        for n in range(1, 31):
            check(n, moves, blocked, cost, ref)
            negative += int(signed)
    print(f"Random weighted layouts: {total - start} targets "
          f"({negative} allowing negative costs), cumulative mismatches {mismatches}")

    weights = {"D": 2, "T": 3, "X": 1}
    tolls = {4: 2}
    cost = lambda m, a: weights[m] + tolls.get(APPS[m](a), 0)
    print("Example: target 6, D=2, T=3, X=1, toll 2 at 4:")
    print("  without blockers:", solve(6, "DTX", set(), cost))
    print("  with 3 blocked:", solve(6, "DTX", {3}, cost))

    print(f"Total targets: {total}; reachable: {reachable}; unreachable: {total-reachable}")
    print(f"TOTAL MISMATCHES {mismatches}")
    return 1 if mismatches else 0

if __name__ == "__main__":
    raise SystemExit(main())
