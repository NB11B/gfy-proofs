#!/usr/bin/env python3
"""Exact finite-state Koopman spectrum & duality computations (Adler 2027 connection)."""

from fractions import Fraction
from math import gcd

def loop_structure(states, step_fn):
    """Given finite list of states and deterministic map step_fn: state -> state,
    return (transient_count, sorted_loop_lengths, max_transient_depth)."""
    state_set = set(states)
    visited = {}  # state -> 0 (in progress), 1 (done)
    on_loop = set()
    loop_lengths = []
    for s in states:
        if s in visited:
            continue
        path = []
        idx = {}
        cur = s
        while cur not in visited:
            if cur in idx:
                L = len(path) - idx[cur]
                loop_lengths.append(L)
                for node in path[idx[cur]:]:
                    on_loop.add(node)
                break
            idx[cur] = len(path)
            path.append(cur)
            cur = step_fn(cur)
            assert cur in state_set, f"Map left state space: {cur}"
        for node in path:
            visited[node] = 1
    transients = len(states) - len(on_loop)
    # compute max transient depth
    max_depth = 0
    for s in states:
        if s in on_loop:
            continue
        d = 0
        cur = s
        while cur not in on_loop:
            cur = step_fn(cur)
            d += 1
        if d > max_depth:
            max_depth = d
    loop_lengths.sort()
    return transients, loop_lengths, max_depth

# 1. Gauss map G(p/q) = (q mod p)/p on Q_H = {p/q in [0,1] : 1 <= q <= H}
print("=== 1. GAUSS MAP ON RATIONALS Q_H (bounded height H) ===")
for H in [5, 10, 15, 20]:
    QH = sorted(set(Fraction(p, q) for q in range(1, H + 1) for p in range(0, q + 1)))
    def gauss_step(x):
        if x == 0:
            return Fraction(0)
        return Fraction(x.denominator % x.numerator, x.numerator)
    t, loops, md = loop_structure(QH, gauss_step)
    print(f"H={H:2d}: |Q_H|={len(QH):3d}, transient={t:3d}, loops={loops}, max_depth={md}  => chi(z) = z^{t}(z-1)")

# 2. Farey map F(x) = x/(1-x) on [0,1/2], (1-x)/x on (1/2,1] on Stern-Brocot S_d
print("\n=== 2. FAREY MAP ON STERN-BROCOT LEVELS S_d ===")
def build_sb(depth):
    nodes = [Fraction(0, 1), Fraction(1, 1)]
    for _ in range(depth):
        nxt = [nodes[0]]
        for i in range(len(nodes) - 1):
            pL, qL = nodes[i].numerator, nodes[i].denominator
            pR, qR = nodes[i + 1].numerator, nodes[i + 1].denominator
            nxt.append(Fraction(pL + pR, qL + qR))
            nxt.append(nodes[i + 1])
        nodes = nxt
    return nodes

def farey_step(x):
    if x <= Fraction(1, 2):
        return x / (1 - x)
    return (1 - x) / x

for d in [2, 3, 4, 5, 6]:
    Sd = build_sb(d)
    t, loops, md = loop_structure(Sd, farey_step)
    print(f"d={d}: |S_d|={len(Sd):3d}, transient={t:3d}, loops={loops}, max_depth={md}  => chi(z) = z^{t}(z-1)")

# 3. Mod-p shadow of PGL_2(Z) generators A(z)=z+1, B(z)=1/z on P^1(F_p) (Adler Lemma 12(i))
print("\n=== 3. PGL_2(Z) GENERATORS A(z)=z+1, B(z)=1/z ON P^1(F_p) (Adler Lemma 12(i)) ===")
for p in [5, 7, 11, 13, 17, 19, 23]:
    P1 = list(range(p)) + ["inf"]
    def A(z):
        return "inf" if z == "inf" else (z + 1) % p
    def B(z):
        if z == "inf": return 0
        if z == 0: return "inf"
        return pow(z, p - 2, p)
    def AB(z): return A(B(z))
    def BA(z): return B(A(z))
    t_ab, loops_ab, _ = loop_structure(P1, AB)
    t_ba, loops_ba, _ = loop_structure(P1, BA)
    same_map = all(AB(z) == BA(z) for z in P1)
    assert t_ab == t_ba == 0 and loops_ab == loops_ba
    print(f"p={p:2d}: |P^1|={p+1:2d}, AB==BA? {same_map}, loops(AB)=loops(BA)={loops_ab}")

# 4. Tent map T(x) = min(2x, 2-2x) on {k/m : 0 <= k <= m} for odd m (conjugate to Farey periodic orbits!)
print("\n=== 4. TENT MAP ON ODD-DENOMINATOR RATIONALS {k/m} (conjugate to Farey loops) ===")
for m in [3, 5, 7, 9, 11, 15]:
    Xm = [Fraction(k, m) for k in range(m + 1)]
    def tent_step(x):
        return 2 * x if x <= Fraction(1, 2) else 2 - 2 * x
    t, loops, md = loop_structure(Xm, tent_step)
    print(f"m={m:2d}: |X_m|={len(Xm):2d}, transient={t:2d}, loops={loops}, max_depth={md}")
