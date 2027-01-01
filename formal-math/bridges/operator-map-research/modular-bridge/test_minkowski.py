#!/usr/bin/env python3
"""Part 3: Exact Stern-Brocot verification of Minkowski's ?(x) conjugacy at depth 9 (513 points).
Zero decimals; exact Fraction arithmetic throughout."""
import json
import time
from fractions import Fraction
from math import factorial

def build_stern_brocot(depth):
    """Return sorted list of (x, y) = (p/q, ?(p/q)) for all 2^depth + 1 Stern-Brocot nodes up to depth."""
    # Start with (0/1, 0) and (1/1, 1)
    pts = [(Fraction(0, 1), Fraction(0, 1)), (Fraction(1, 1), Fraction(1, 1))]
    for d in range(1, depth + 1):
        nxt = [pts[0]]
        for i in range(len(pts) - 1):
            xL, yL = pts[i]
            xR, yR = pts[i + 1]
            xm = Fraction(xL.numerator + xR.numerator, xL.denominator + xR.denominator)
            ym = (yL + yR) / 2
            nxt.append((xm, ym))
            nxt.append((xR, yR))
        pts = nxt
    return pts

t0 = time.time()
DEPTH = 9
pts = build_stern_brocot(DEPTH)
qmap = {x: y for x, y in pts}
print(f"Built Stern-Brocot depth {DEPTH}: {len(pts)} exact rational points in {time.time()-t0:.3f}s")

# Verify ?(1-x) == 1 - ?(x) on all 513 points
for x, y in pts:
    assert qmap[1 - x] == 1 - y, f"Symmetry failed at {x}"
print(f"[VERIFIED depth={DEPTH}, {len(pts)} pts] ?(1 - x) == 1 - ?(x)")

# Verify Möbius conjugacies on depth DEPTH-1 points (257 points, whose images lie in depth DEPTH):
# M0(x) = x / (1 + x) -> ?(M0(x)) = ?(x) / 2
# M1(x) = 1 / (2 - x) -> ?(M1(x)) = (?(x) + 1) / 2
# N1(x) = 1 / (1 + x) -> ?(N1(x)) = 1 - ?(x) / 2  (tent map branch)
pts_prev = build_stern_brocot(DEPTH - 1)
for x, y in pts_prev:
    m0 = x / (1 + x)
    m1 = Fraction(1) / (2 - x)
    n1 = Fraction(1) / (1 + x)
    assert qmap[m0] == y / 2, f"M0 conjugacy failed at {x}"
    assert qmap[m1] == (y + 1) / 2, f"M1 conjugacy failed at {x}"
    assert qmap[n1] == 1 - y / 2, f"N1 (tent) conjugacy failed at {x}"
print(f"[VERIFIED depth={DEPTH-1}->{DEPTH}, {len(pts_prev)} pts] ?(x/(1+x)) = ?(x)/2, ?(1/(2-x)) = (?(x)+1)/2, ?(1/(1+x)) = 1 - ?(x)/2")

# Verify Farey-to-tent conjugacy on all 513 points (mapping depth 9 -> depth 8):
# F_tent(x) = x/(1-x) if x <= 1/2 else (1-x)/x
# T(y) = 2y if y <= 1/2 else 2(1-y)
qmap_prev = {x: y for x, y in pts_prev}
for x, y in pts:
    fx = x / (1 - x) if x <= Fraction(1, 2) else (1 - x) / x
    ty = 2 * y if y <= Fraction(1, 2) else 2 * (1 - y)
    assert qmap_prev[fx] == ty, f"Farey-tent conjugacy failed at {x}"
print(f"[VERIFIED depth={DEPTH}, {len(pts)} pts] ?(F_tent(x)) == T(?(x)) (exact Farey-to-tent conjugacy)")

# Verify non-commutativity of M0 and M1: M0(M1(1/2)) vs M1(M0(1/2))
x_test = Fraction(1, 2)
m0m1 = (Fraction(1) / (2 - x_test)) / (1 + Fraction(1) / (2 - x_test))
m1m0 = Fraction(1) / (2 - x_test / (1 + x_test))
assert m0m1 != m1m0
print(f"[PROVED] Non-commutativity: M0(M1(1/2)) = {m0m1} != {m1m0} = M1(M0(1/2))")

# Verify pushforward measure ?_*(d?) on all 2^DEPTH dyadic intervals has exact mass 1/2^DEPTH (= Lebesgue)
masses = [pts[i + 1][1] - pts[i][1] for i in range(len(pts) - 1)]
assert all(m == Fraction(1, 2 ** DEPTH) for m in masses)
print(f"[VERIFIED depth={DEPTH}, {len(masses)} intervals] Pushforward ?_*(d?) assigns exact mass 1/{2**DEPTH} to every dyadic interval (= Lebesgue measure dy)")

# Verify Lebesgue moment EGF g(t) = (e^t - 1)/t satisfies (1 - ((1 + e^(t/2))/2) S_{1/2}) g(t) = 0 on N=220 terms
N = 220
g = [Fraction(1, factorial(n + 1)) for n in range(N)]
# Compute ((1 + e^(t/2))/2) * g(t/2)
g_half = [g[n] * Fraction(1, 2 ** n) for n in range(N)]
exp_half = [Fraction(1, factorial(n) * (2 ** n)) for n in range(N)]
half_1_plus_exp = [((Fraction(1) if n == 0 else Fraction(0)) + exp_half[n]) * Fraction(1, 2) for n in range(N)]
rhs = [Fraction(0)] * N
for i in range(N):
    for j in range(N - i):
        rhs[i + j] += half_1_plus_exp[i] * g_half[j]
assert rhs == g, "Lebesgue dilation equation failed!"
print(f"[VERIFIED N={N}] Pushforward moment EGF g(t) = (e^t - 1)/t satisfies (1 - (1+e^(t/2))/2 * S_{{1/2}}) g(t) = 0")

# Check difference of x-widths of depth-9 Stern-Brocot intervals (illustrating extreme singularity of ?):
x_widths = [pts[i + 1][0] - pts[i][0] for i in range(len(pts) - 1)]
min_w = min(x_widths)
max_w = max(x_widths)
print(f"Depth-{DEPTH} x-interval widths carrying equal d?-mass 1/{2**DEPTH}: min = {min_w}, max = {max_w}, ratio max/min = {max_w / min_w}")
