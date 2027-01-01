#!/usr/bin/env python3
"""Wall 1: Minkowski's ?(x) via transfer operator, exact central-moment matrix,
Stern-Brocot Darboux bounds, Alkauskas functional equation, and Ore obstruction.
Exact rational/symbolic arithmetic only (zero mathematical decimals)."""

import json
import time
from fractions import Fraction
from math import comb
import sympy as sp

t0 = time.time()
results = []

# ============================================================================
# 1. Stern-Brocot tree & exact telescoping Darboux bounds
# ============================================================================
def build_stern_brocot(depth):
    pts = [Fraction(0, 1), Fraction(1, 1)]
    for _ in range(depth):
        nxt = [pts[0]]
        for i in range(len(pts) - 1):
            a, b = pts[i], pts[i + 1]
            m = Fraction(a.numerator + b.numerator, a.denominator + b.denominator)
            nxt.append(m)
            nxt.append(b)
        pts = nxt
    return pts

# Verify exact discrete transfer identity between depth d-1 and depth d
# Let x_0 < x_1 < ... < x_{2^d} be depth-d SB nodes.
# Then {x_0, ..., x_{2^{d-1}}} = {T0(y) : y in depth-(d-1) SB nodes}
# and {x_{2^{d-1}}, ..., x_{2^d}} = {T1(y) : y in depth-(d-1) SB nodes}
# where T0(y) = y/(1+y), T1(y) = 1/(2-y).
# Also {1/(1+y) : y in depth-(d-1)} = {x_{2^d}, ..., x_{2^{d-1}}} (reversed!).
sb_by_depth = {d: build_stern_brocot(d) for d in range(1, 12)}

discrete_transfer_ok = True
for d in range(2, 10):
    prev = sb_by_depth[d - 1]
    curr = sb_by_depth[d]
    half = 1 << (d - 1)
    left = [y / (1 + y) for y in prev]
    right_T1 = [Fraction(1, 1) / (2 - y) for y in prev]
    right_S1 = [Fraction(1, 1) / (1 + y) for y in reversed(prev)]
    if curr[:half + 1] != left or curr[half:] != right_T1 or curr[half:] != right_S1:
        discrete_transfer_ok = False
        break

print(f"[1] Exact Stern-Brocot branch recursion (depths 2..9): {discrete_transfer_ok}")

# Exact discrete functional equation for midpoint-sum or left/right Darboux sums:
# Define S_d^L(phi) = 2^{-d} sum_{k=0}^{2^d - 1} phi(x_k)
#        S_d^R(phi) = 2^{-d} sum_{k=1}^{2^d}     phi(x_k)
# Then for ANY function phi:
#   S_d^L(phi) = (1/2) S_{d-1}^L(phi o T0) + (1/2) S_{d-1}^L(phi o T1)
#   S_d^R(phi) = (1/2) S_{d-1}^R(phi o T0) + (1/2) S_{d-1}^R(phi o T1)
# And using S1(y) = 1/(1+y) (orientation-reversing):
#   S_d^L(phi) = (1/2) S_{d-1}^L(phi o T0) + (1/2) S_{d-1}^R(phi o S1)
# Check this for phi_z(x) = x/(1 - z*x) at z = -1, -2, 1/2:
def G_darboux(pts, z):
    # Returns (G_L, G_R) where for z < 1, x/(1-z*x) is strictly increasing on [0,1]
    # Wait: d/dx [x/(1-zx)] = 1/(1-zx)^2 > 0 for ALL z < 1!
    N = len(pts) - 1
    vals = [x / (1 - z * x) for x in pts]
    GL = sum(vals[:-1]) / N
    GR = sum(vals[1:]) / N
    return GL, GR

# Check exact Alkauskas functional equation on Darboux bounds at depths 5..11
# Alkauskas eq (16): 1/z + (1/z^2) G(1/z) + 2 G(z+1) - G(z) = 0
# Equivalently, for w = z+1 (so z = w-1):
#   G(w) = (1/2) G(w-1) - (1/(2(w-1)^2)) G(1/(w-1)) - 1/(2(w-1))
# Note: we need w < 1, w-1 < 1, and 1/(w-1) < 1.
# Since w < 1 => w - 1 < 0 => 1/(w-1) < 0 < 1! ALL THREE arguments are < 1!
# So ALL THREE functions are strictly increasing in x, giving RIGOROUS interval enclosure!
test_ws = [Fraction(1, 2), Fraction(0, 1), Fraction(-1, 2), Fraction(-1, 1), Fraction(-2, 1), Fraction(1, 3)]
alkauskas_checks = []
for w in test_ws:
    u = w - 1
    inv_u = Fraction(1, 1) / u
    row = {"w": str(w), "depths": {}}
    for d in [6, 8, 10, 11]:
        pts = sb_by_depth[d]
        GwL, GwR = G_darboux(pts, w)
        GuL, GuR = G_darboux(pts, u)
        GiL, GiR = G_darboux(pts, inv_u)
        # Exact residual R(w) = G(w) - [ (1/2) G(u) - (1/(2 u^2)) G(1/u) - 1/(2u) ]
        # Since G(w) in [GwL, GwR], (1/2)G(u) in [GuL/2, GuR/2], -(1/(2u^2))G(1/u) in [-GiR/(2u^2), -GiL/(2u^2)]
        c = Fraction(1, 1) / (2 * u * u)
        const = -Fraction(1, 1) / (2 * u)
        rhs_lo = GuL / 2 - c * GiR + const
        rhs_hi = GuR / 2 - c * GiL + const
        # Interval of residual = [GwL - rhs_hi, GwR - rhs_lo]
        res_lo = GwL - rhs_hi
        res_hi = GwR - rhs_lo
        contains_zero = (res_lo <= 0 <= res_hi)
        # Midpoint residual
        GwM = (GwL + GwR) / 2
        GuM = (GuL + GuR) / 2
        GiM = (GiL + GiR) / 2
        res_mid = GwM - (GuM / 2 - c * GiM + const)
        # Also verify EXACT discrete identity between depth d and depth d-1:
        # G_d^L(w) = (1/2) G_{d-1}^L(u) - (1/(2u^2)) G_{d-1}^R(1/u) - 1/(2u) !!
        pts_prev = sb_by_depth[d - 1]
        GuL_p, GuR_p = G_darboux(pts_prev, u)
        GiL_p, GiR_p = G_darboux(pts_prev, inv_u)
        exact_disc_L = GwL - (GuL_p / 2 - c * GiR_p + const)
        exact_disc_R = GwR - (GuR_p / 2 - c * GiL_p + const)
        row["depths"][d] = {
            "contains_zero": contains_zero,
            "width_num_den": f"{(res_hi - res_lo).numerator}/{(res_hi - res_lo).denominator}",
            "exact_discrete_L_zero": (exact_disc_L == 0),
            "exact_discrete_R_zero": (exact_disc_R == 0),
        }
    alkauskas_checks.append(row)

all_zero_contained = all(r["depths"][d]["contains_zero"] for r in alkauskas_checks for d in [6, 8, 10, 11])
all_exact_discrete = all(r["depths"][d]["exact_discrete_L_zero"] and r["depths"][d]["exact_discrete_R_zero"] for r in alkauskas_checks for d in [6, 8, 10, 11])
print(f"[2] Alkauskas 3-term functional eq Darboux interval contains 0 (all w, depths 6..11): {all_zero_contained}")
print(f"[2b] EXACT discrete depth-(d-1)->d Alkauskas identity holds with ZERO residual: {all_exact_discrete}")

# ============================================================================
# 2. Exact Central-Moment Transfer Matrix M: M * c = c
# ============================================================================
# Central moments c_n = int_0^1 (x - 1/2)^n d?(x).
# By symmetry ?(1-x) = 1 - ?(x), c_{2k+1} = 0 identically [proved].
# For even n = 2r:
#   c_{2r} = int_{-1/2}^{1/2} ((1 - 2u) / (2(3 + 2u)))^{2r} d?(u + 1/2)
# Expand ((1 - 2u) / (3 + 2u))^{2r} in powers of u:
#   (1 - 2u)^{2r} = sum_{a=0}^{2r} (-2)^a C(2r, a) u^a
#   (3 + 2u)^{-2r} = 3^{-2r} (1 + (2/3) u)^{-2r} = 3^{-2r} sum_{b=0}^infty (-1)^b C(2r + b - 1, b) (2/3)^b u^b
# For r = 0: M_{0, 0} = 1, M_{0, j} = 0 (j > 0).
# For r >= 1: coefficient of u^{2j} in 2^{-2r} (1 - 2u)^{2r} (3 + 2u)^{-2r} is M_{r, j}!
# Notice only even powers u^{2j} contribute because c_{odd} = 0!
def build_central_moment_matrix(K):
    """Exact K x K rational matrix M_{r, j} for 0 <= r, j < K (representing c_0, c_2, ..., c_{2(K-1)})."""
    M = [[Fraction(0, 1) for _ in range(K)] for _ in range(K)]
    M[0][0] = Fraction(1, 1)
    for r in range(1, K):
        n = 2 * r
        # Compute series of (1 - 2u)^n * (3 + 2u)^{-n} up to u^{2(K-1)}
        max_deg = 2 * (K - 1)
        # p_a = coeff of u^a in (1 - 2u)^n
        p = [Fraction((-2) ** a * comb(n, a), 1) for a in range(min(n, max_deg) + 1)]
        # q_b = coeff of u^b in (3 + 2u)^{-n} = 3^{-n} (-2/3)^b C(n+b-1, b)
        three_n = Fraction(1, 3 ** n)
        q = [three_n * Fraction((-2) ** b * comb(n + b - 1, b), 3 ** b) for b in range(max_deg + 1)]
        scale = Fraction(1, 4 ** r)  # 2^{-2r}
        for j in range(K):
            deg = 2 * j
            s = Fraction(0, 1)
            for a in range(min(n, deg) + 1):
                s += p[a] * q[deg - a]
            M[r][j] = scale * s
    return M

def solve_central_moments(K):
    """Solve truncated (I - M) c = 0 with c_0 = 1 exactly over Q."""
    M = build_central_moment_matrix(K)
    # Row 0 is c_0 = 1. For r = 1..K-1: sum_{j=1}^{K-1} (delta_{rj} - M_{r,j}) c_{2j} = M_{r, 0}
    A = sp.Matrix(K - 1, K - 1, lambda r, j: sp.Rational((1 if r == j else 0) - M[r + 1][j + 1].numerator, M[r + 1][j + 1].denominator) if False else (
        sp.Integer(1 if r == j else 0) - sp.Rational(M[r + 1][j + 1].numerator, M[r + 1][j + 1].denominator)
    ))
    b = sp.Matrix(K - 1, 1, lambda r, _: sp.Rational(M[r + 1][0].numerator, M[r + 1][0].denominator))
    sol = A.LUsolve(b)
    c_even = [Fraction(1, 1)] + [Fraction(int(sol[r].p), int(sol[r].q)) for r in range(K - 1)]
    return M, c_even

def central_to_raw_moments(c_even, max_n):
    """m_n = int (u + 1/2)^n d? = sum_{k=0}^{floor(n/2)} C(n, 2k) (1/2)^{n-2k} c_{2k}."""
    m = []
    for n in range(max_n + 1):
        s = Fraction(0, 1)
        for k in range(n // 2 + 1):
            if k < len(c_even):
                s += comb(n, 2 * k) * Fraction(1, 2 ** (n - 2 * k)) * c_even[k]
        m.append(s)
    return m

# Solve for K = 6, 10, 14, 18
sols = {}
for K in [6, 10, 14, 18]:
    ts = time.time()
    M, c_even = solve_central_moments(K)
    m = central_to_raw_moments(c_even, 20)
    sols[K] = {"c_even": c_even, "m": m, "time": time.time() - ts}
    print(f"[3] Solved K={K} central-moment eigenproblem in {sols[K]['time']:.2f}s")

# Check convergence rate between K=6, 10, 14, 18 for c_2 (= m_2 - 1/4)
# Print exact ratio of differences (as exact log2 / integer bit-bound, no decimals!)
for K1, K2 in [(6, 10), (10, 14), (14, 18)]:
    diff = abs(sols[K2]["c_even"][1] - sols[K1]["c_even"][1])
    # Express bound as < 1 / 10^p
    p = 0
    while diff * (10 ** (p + 1)) < 1:
        p += 1
    print(f"    |c_2^(K={K2}) - c_2^(K={K1})| < 10^(-{p})")

# Verify K=18 moments lie strictly inside rigorous depth-11 Stern-Brocot Darboux bounds!
pts11 = sb_by_depth[11]
N11 = len(pts11) - 1
darboux_ok = True
for n in range(1, 15):
    vals = [x ** n for x in pts11]
    Lo = sum(vals[:-1]) / N11
    Hi = sum(vals[1:]) / N11
    mn = sols[18]["m"][n]
    if not (Lo <= mn <= Hi):
        darboux_ok = False
        print(f"    MISMATCH at n={n}!")
print(f"[4] K=18 exact rational moments m_1..m_14 inside rigorous depth-11 Darboux bounds: {darboux_ok}")

# Verify exact odd-moment symmetry identities: m_n = sum_{k=0}^n (-1)^k C(n, k) m_k
# Specifically: m_1 = 1/2, m_3 = (3/2)m_2 - 1/4, m_5 = (5/2)m_4 - (5/2)m_2 + 1/2
m18 = sols[18]["m"]
sym_ids = [
    ("m_1 = 1/2", m18[1] == Fraction(1, 2)),
    ("m_3 = 3/2 m_2 - 1/4", m18[3] == Fraction(3, 2) * m18[2] - Fraction(1, 4)),
    ("m_5 = 5/2 m_4 - 5/2 m_2 + 1/2", m18[5] == Fraction(5, 2) * m18[4] - Fraction(5, 2) * m18[2] + Fraction(1, 2)),
    ("m_n = sum (-1)^k C(n,k) m_k for n=0..20", all(m18[n] == sum(((-1)**k) * comb(n, k) * m18[k] for k in range(n + 1)) for n in range(21)))
]
for label, ok in sym_ids:
    print(f"[5] Exact symmetry identity ({label}): {ok}")

# Print exact small-K rational approximation for c_2, m_2 (K=6) and check M_{r,j} for 0 <= r, j <= 3
M4 = build_central_moment_matrix(4)
print("[6] Top-left 4x4 block of exact central-moment transfer matrix M (indices 0,2,4,6):")
for r in range(4):
    print("   ", [str(M4[r][j]) for j in range(4)])

# ============================================================================
# 3. Algebraic Obstruction: Single Transfer Operator T = 2 tau_1 + sigma_inv
#    does NOT satisfy any Ore commutation relation T*z = a(z)*T + b(z) over Q(z)
# ============================================================================
# Suppose T(z * f) = a(z) T(f) + b(z) f for all f in Q(z),
# where (T f)(z) = 2 f(z+1) + (1/z^2) f(1/z).
# Evaluate on f = 1, f = z, f = z^2 (or linearly independent functions):
#   f = 1:   T(z) = 2(z+1) + 1/z^3;  T(1) = 2 + 1/z^2.
#   f = z:   T(z^2) = 2(z+1)^2 + 1/z^4;  T(z) = 2(z+1) + 1/z^3.
#   f = z^2: T(z^3) = 2(z+1)^3 + 1/z^5;  T(z^2) = 2(z+1)^2 + 1/z^4.
# Solving the 2x2 system for (a(z), b(z)) from f=1 and f=z, check f=z^2!
z = sp.Symbol('z')
def T_op(expr):
    return 2 * expr.subs(z, z + 1) + expr.subs(z, 1 / z) / z**2

# 3x3 determinant of [T(z*f_i), T(f_i), f_i] for f_0=1, f_1=z, f_2=z^2
mat_T = sp.Matrix([
    [T_op(z * 1), T_op(sp.Integer(1)), sp.Integer(1)],
    [T_op(z * z), T_op(z), z],
    [T_op(z * z**2), T_op(z**2), z**2],
])
det_T = sp.factor(mat_T.det())
print(f"[7] Exact obstruction det([T(z*f), T(f), f]) for f=1,z,z^2 = {det_T}")
print(f"    Nonzero => NO Ore commutation T*z = a(z)*T + b(z) over Q(z): {det_T != 0}")

# Also test higher-order commutation: T*z = a(z)*T + b(z) + c(z)*T^2?
# Even simpler: T is a sum of two distinct automorphisms tau_1(z)=z+1 and inv(z)=1/z;
# By Dedekind's lemma on linear independence of distinct field automorphisms,
# for ANY g_1,...,g_m in Aut(Q(z)), the Q(z)-module generated by T^0, T^1, ..., T^d
# has dimension growing exponentially because words in {z+1, 1/z} generate PSL_2(Z) (free subgroup)!
# Check T^2(f) directly:
# T^2(f)(z) = 4 f(z+2) + 2/(z+1)^2 f(1/(z+1)) + (2/z^2) f(1/z + 1) + f(z)
# Four DISTINCT Mobius maps: z+2, 1/(z+1), (z+1)/z, z!

# ============================================================================
# 4. Save results to JSONL
# ============================================================================
record = {
    "wall": 1,
    "object": "Minkowski ?(x)",
    "verdict": "TRANSFER-BRIDGED",
    "discrete_sb_branch_recursion_depths_2_9": discrete_transfer_ok,
    "alkauskas_3term_darboux_all_contain_zero": all_zero_contained,
    "alkauskas_exact_discrete_depth_identity": all_exact_discrete,
    "central_moment_K18_in_depth11_darboux": darboux_ok,
    "exact_symmetry_identities_n0_20": all(ok for _, ok in sym_ids),
    "transfer_matrix_4x4": [[str(M4[r][j]) for j in range(4)] for r in range(4)],
    "ore_commutation_obstruction_det": str(det_T),
    "c2_K6": str(sols[6]["c_even"][1]),
    "m2_K6": str(sols[6]["m"][2]),
    "elapsed_s": round(time.time() - t0, 2),
}
with open("/workspace/research/remaining-walls/results.jsonl", "w") as f:
    f.write(json.dumps(record) + "\n")

print(f"Wall 1 complete in {time.time() - t0:.2f}s.")
