#!/usr/bin/env python3
"""Exact rational analysis for M10 (Transfer-Operator Layer).
All arithmetic uses Python fractions.Fraction — zero floats/decimals."""

from fractions import Fraction
from math import comb
import json

# ---------------------------------------------------------------------------
# Helper: exact rational linear algebra (Gaussian elimination & nullspace)
# ---------------------------------------------------------------------------
def rref_nullspace(matrix):
    """Return basis of right nullspace of m x n matrix of Fractions."""
    if not matrix:
        return []
    m = len(matrix)
    n = len(matrix[0])
    A = [row[:] for row in matrix]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -A[row_idx][fc]
        basis.append(vec)
    return basis

def solve_linear(A, b):
    """Solve n x n exact rational system A x = b."""
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1, 1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for row in range(n):
            if row != col and M[row][col] != 0:
                f = M[row][col]
                M[row] = [M[row][j] - f * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]

def search_precurrence(seq, max_order=4, max_deg=4):
    """Search for sum_{j=0}^r P_j(n) seq[n+j] = 0 with deg P_j <= d.
    Returns (order, deg, basis_len, sample_coeffs) or None."""
    N = len(seq)
    for r in range(1, max_order + 1):
        for d in range(0, max_deg + 1):
            num_cols = (r + 1) * (d + 1)
            num_rows = N - r
            if num_rows < num_cols + 4:
                continue
            mat = []
            for n in range(num_rows):
                row = []
                for j in range(r + 1):
                    val = seq[n + j]
                    npow = Fraction(1)
                    for k in range(d + 1):
                        row.append(npow * val)
                        npow *= n
                mat.append(row)
            ns = rref_nullspace(mat)
            if ns:
                return (r, d, len(ns), [str(x) for x in ns[0]])
    return None

# ---------------------------------------------------------------------------
# 1. Baseline Affine Reduction: Cantor measure
# ---------------------------------------------------------------------------
def cantor_moments(N):
    # (2*3^n - 1) m_n = sum_{k=0}^{n-1} C(n,k) 2^{n-k} m_k ? Wait:
    # m_n = (1/(2*3^n)) m_n + (1/(2*3^n)) sum_{k=0}^n C(n,k) 2^{n-k} m_k
    # => (2*3^n - 2) m_n = sum_{k=0}^{n-1} C(n,k) 2^{n-k} m_k
    m = [Fraction(1)]
    for n in range(1, N + 1):
        rhs = sum(Fraction(comb(n, k) * (2 ** (n - k))) * m[k] for k in range(n))
        m.append(rhs / Fraction(2 * (3 ** n) - 2))
    return m

cantor_m = cantor_moments(28)
cantor_prec = search_precurrence(cantor_m, max_order=3, max_deg=3)
print("=== CANTOR ===")
print("m_0..m_6:", [str(x) for x in cantor_m[:7]])
print("P-rec search (r<=3, d<=3):", cantor_prec)

# ---------------------------------------------------------------------------
# 2a. Minkowski ?(x) inverse Q(y) = ?^{-1}(y) (Conway box)
# ---------------------------------------------------------------------------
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

sb7 = build_sb(7)
sb8 = build_sb(8)
# Q(k / 2^d) = sb_d[k]
q_branch0_ok = all(sb8[k] == sb7[k] / (1 + sb7[k]) for k in range(len(sb7)))
q_branch1_ok = all(sb8[len(sb7) - 1 + k] == Fraction(1) / (2 - sb7[k]) for k in range(len(sb7)))
q_sym_ok = all(sb8[k] + sb8[len(sb8) - 1 - k] == 1 for k in range(len(sb8)))
# R(y) = 1/Q(y) on (0, 1/2]: R(y/2) = 1 + R(y)
r_branch0_ok = all(Fraction(1) / sb8[k] == 1 + Fraction(1) / sb7[k] for k in range(1, len(sb7)))
print("\n=== CONWAY BOX Q(y) = ?^{-1}(y) ===")
print("Q(y/2) = Q(y)/(1+Q(y)) on depth 7->8 (129 pts):", q_branch0_ok)
print("Q((1+y)/2) = 1/(2-Q(y)) on depth 7->8 (129 pts):", q_branch1_ok)
print("Q(y) + Q(1-y) = 1 on depth 8 (257 pts):", q_sym_ok)
print("R(y/2) = 1 + R(y) for R=1/Q on (0,1/2] (128 pts):", r_branch0_ok)

# ---------------------------------------------------------------------------
# 2b. Salem / Riesz-Nagy singular function L_a(x)
# ---------------------------------------------------------------------------
def salem_moments(a, N):
    # (2^n - 1) m_n = (1-a) sum_{k=0}^{n-1} C(n,k) m_k
    m = [Fraction(1)]
    for n in range(1, N + 1):
        rhs = (1 - a) * sum(Fraction(comb(n, k)) * m[k] for k in range(n))
        m.append(rhs / Fraction(2 ** n - 1))
    return m

salem_13 = salem_moments(Fraction(1, 3), 34)
salem_12 = salem_moments(Fraction(1, 2), 34)
salem_13_prec = search_precurrence(salem_13, max_order=4, max_deg=4)
salem_12_prec = search_precurrence(salem_12, max_order=4, max_deg=4)

# Verify EGF equation E_a(t) = (a + (1-a) e^{t/2}) E_a(t/2) on 35 terms
# coeff of t^n / n! on RHS is a * m_n / 2^n + (1-a) * sum_{k=0}^n C(n,k) m_k / 2^n
egf_salem_ok = True
a13 = Fraction(1, 3)
for n in range(len(salem_13)):
    rhs = (a13 * salem_13[n] + (1 - a13) * sum(Fraction(comb(n, k)) * salem_13[k] for k in range(n + 1))) / Fraction(2 ** n)
    if rhs != salem_13[n]:
        egf_salem_ok = False
        break

print("\n=== SALEM / RIESZ-NAGY L_a(x) ===")
print("a=1/3 m_0..m_6:", [str(x) for x in salem_13[:7]])
print("EGF E_a(t) = (a + (1-a)e^{t/2}) E_a(t/2) verified (35 terms):", egf_salem_ok)
print("a=1/3 P-rec search (r<=4, d<=4):", salem_13_prec)
print("a=1/2 (Lebesgue control) P-rec search:", salem_12_prec)

# ---------------------------------------------------------------------------
# 2c. a-weighted Minkowski / Stern-Brocot measure mu_{?,a}
# ---------------------------------------------------------------------------
def sb_weighted_darboux_H(nodes, a, w):
    """Left and right Darboux sums for H_a(w) = int_0^1 d?_a(x) / (1 - w x).
    At depth d, interval k has weight w_k determined by binary bits of k:
    0 -> factor a, 1 -> factor (1-a)."""
    n_int = len(nodes) - 1
    depth = n_int.bit_length() - 1
    sL = Fraction(0)
    sR = Fraction(0)
    for k in range(n_int):
        # binary digits of k of length depth
        wt = Fraction(1)
        for bit in range(depth):
            if (k >> bit) & 1:
                wt *= (1 - a)
            else:
                wt *= a
        sL += wt / (1 - w * nodes[k])
        sR += wt / (1 - w * nodes[k + 1])
    return sL, sR

# Check exact depth 6 -> 7 discrete a-weighted Alkauskas identity:
# H_{7,a}^L(w) = a/(1-w) - (a w)/(1-w) H_{6,a}^L(w-1) + (1-a) + ((1-a) w)/(2-w) H_{6,a}^L(1/(2-w))
# Wait: g_0(x) = x/(1+x) is INCREASING on [0,1]; g_1(x) = 1/(2-x) is INCREASING on [0,1]!
# So L maps to L and R maps to R! Let's verify!
sb6 = build_sb(6)
a_test = Fraction(1, 3)
w_tests = [Fraction(-1), Fraction(-1, 2), Fraction(1, 2), Fraction(-2), Fraction(1, 3)]
alk_a_ok = True
for w in w_tests:
    L7, R7 = sb_weighted_darboux_H(sb7, a_test, w)
    L6_1, R6_1 = sb_weighted_darboux_H(sb6, a_test, w - 1)
    L6_2, R6_2 = sb_weighted_darboux_H(sb6, a_test, Fraction(1) / (2 - w))
    rhs_L = a_test / (1 - w) - (a_test * w / (1 - w)) * L6_1 + (1 - a_test) + ((1 - a_test) * w / (2 - w)) * L6_2
    rhs_R = a_test / (1 - w) - (a_test * w / (1 - w)) * R6_1 + (1 - a_test) + ((1 - a_test) * w / (2 - w)) * R6_2
    if L7 != rhs_L or R7 != rhs_R:
        alk_a_ok = False
        print("MISMATCH at w =", w, L7 - rhs_L, R7 - rhs_R)

# Exact rational bounds for moments m_1, m_2, m_3 of mu_{?, 1/3} at depth 7
m_bounds_a13 = []
for p in range(1, 5):
    sL = Fraction(0)
    sR = Fraction(0)
    n_int = len(sb7) - 1
    depth = 7
    for k in range(n_int):
        wt = Fraction(1)
        for bit in range(depth):
            wt *= (1 - a_test) if ((k >> bit) & 1) else a_test
        sL += wt * (sb7[k] ** p)
        sR += wt * (sb7[k + 1] ** p)
    m_bounds_a13.append((p, sL, sR))

print("\n=== a-WEIGHTED MINKOWSKI mu_{?,a} (a=1/3) ===")
print("Discrete depth 6->7 exact functional eq on 5 w-values:", alk_a_ok)
for p, lo, hi in m_bounds_a13:
    print(f"m_{p}(1/3) in [{lo}, {hi}] (width = {hi - lo})")

# Also derive exact infinite matrix M_a for moments around x=1/2 (or x=0) via g_0(x)=x/(1+x), g_1(x)=1/(2-x):
# Notice g_0(x) = sum_{k>=1} (-1)^{k-1} x^k? Even better, around u = x - 1/2 in [-1/2, 1/2]:
# g_0(1/2 + u) - 1/2 = (1/2 + u)/(3/2 + u) - 1/2 = (u - 1/2)/(3 + 2u) = (-1/6 + u/3) / (1 + 2u/3)
# g_1(1/2 + u) - 1/2 = 1/(3/2 - u) - 1/2 = (1/2 + u)/(3 - 2u) = (1/6 + u/3) / (1 - 2u/3)
# Notice |2u/3| <= 1/3 < 1 on ALL of [-1/2, 1/2]! So BOTH power series converge geometrically at rate (1/3)^k!
# Therefore c_n(a) = int (x-1/2)^n d?_a(x) satisfies an EXACT infinite rational eigenproblem M_a c = c!
def build_Ma_row(a, n, K):
    """Exact coefficients of u^k (0<=k<=K) in a*(g_0(1/2+u)-1/2)^n + (1-a)*(g_1(1/2+u)-1/2)^n."""
    # g_0(1/2+u) - 1/2 = (-1/6)(1 - 2u) / (1 + 2u/3)
    # g_1(1/2+u) - 1/2 = (1/6)(1 + 2u) / (1 - 2u/3)
    # Compute power series of f0(u) = (-1/6)(1-2u)/(1+2u/3) and f1(u) = (1/6)(1+2u)/(1-2u/3) up to u^K
    def poly_mul(p, q, deg):
        res = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if p[i] == 0: continue
            for j in range(deg + 1 - i):
                res[i + j] += p[i] * q[j]
        return res
    def poly_pow(p, e, deg):
        res = [Fraction(0)] * (deg + 1)
        res[0] = Fraction(1)
        base = p[:]
        while e > 0:
            if e & 1:
                res = poly_mul(res, base, deg)
            base = poly_mul(base, base, deg)
            e >>= 1
        return res
    # 1/(1 + 2u/3) = sum (-2/3)^k u^k
    inv0 = [Fraction(-2, 3) ** k for k in range(K + 1)]
    f0 = [Fraction(0)] * (K + 1)
    for k in range(K + 1):
        f0[k] = Fraction(-1, 6) * inv0[k] + (Fraction(1, 3) * inv0[k - 1] if k >= 1 else Fraction(0))
    # f1(u) = -f0(-u)
    f1 = [(-f0[k] if k % 2 == 0 else f0[k]) for k in range(K + 1)]
    p0 = poly_pow(f0, n, K)
    p1 = poly_pow(f1, n, K)
    return [a * p0[k] + (1 - a) * p1[k] for k in range(K + 1)]

print("M_{1/3} top-left 4x4 rows:")
for n in range(4):
    print(f"  row {n}:", [str(x) for x in build_Ma_row(a_test, n, 3)])

# ---------------------------------------------------------------------------
# 2d. Gauss measure f_G(x) = 1/((1+x) ln 2) and GKW operator
# ---------------------------------------------------------------------------
# Moments I_n = int_0^1 x^n/(1+x) dx = r_n + s_n * ln(2)
# I_0 = (0, 1); I_n = 1/n - I_{n-1}
I_sym = [(Fraction(0), Fraction(1))]
for n in range(1, 41):
    r_prev, s_prev = I_sym[-1]
    I_sym.append((Fraction(1, n) - r_prev, -s_prev))

gauss_prec_ok = True
for n in range(2, 41):
    r_res = n * I_sym[n][0] + I_sym[n - 1][0] - (n - 1) * I_sym[n - 2][0]
    s_res = n * I_sym[n][1] + I_sym[n - 1][1] - (n - 1) * I_sym[n - 2][1]
    if r_res != 0 or s_res != 0:
        gauss_prec_ok = False
        break

print("\n=== GAUSS MEASURE ===")
print("I_0..I_5 (r + s*ln2):", [(str(r), str(s)) for r, s in I_sym[:6]])
print("Exact 2nd-order P-rec n*I_n + I_{n-1} - (n-1)*I_{n-2} = 0 (n=2..40):", gauss_prec_ok)

# ---------------------------------------------------------------------------
# 2e. de Rham curve R_w(t) = (x_w(t), y_w(t))
# F0(x,y) = (w*x, w*x + (1-2w)*y)
# F1(x,y) = (w + (1-2w)*x + w*y, (1-w) + w*y)
# Joint moments M_{i,j} = int_0^1 x(t)^i y(t)^j dt
# M_{i,j} = (1/2) int [ (w x)^i (w x + (1-2w) y)^j + (w + (1-2w) x + w y)^i ((1-w) + w y)^j ] dt
# For fixed total degree n = i + j, terms of degree n stay on LHS, lower degrees go to RHS!
# ---------------------------------------------------------------------------
def derham_moments(w, max_deg):
    M = {(0, 0): Fraction(1)}
    for n in range(1, max_deg + 1):
        # unknowns: (i, n-i) for i = 0..n
        A = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
        b = [Fraction(0)] * (n + 1)
        for i in range(n + 1):
            j = n - i
            A[i][i] += Fraction(1)
            # Term 0: (1/2) * (w x)^i * (w x + (1-2w) y)^j  (pure degree n!)
            for k in range(j + 1):
                c = Fraction(1, 2) * (w ** i) * Fraction(comb(j, k)) * (w ** k) * ((1 - 2 * w) ** (j - k))
                # x^{i+k} y^{j-k} -> index i+k
                A[i][i + k] -= c
            # Term 1: (1/2) * (w + (1-2w) x + w y)^i * ((1-w) + w y)^j
            # Expand first factor: sum_{a+b+c=i} (i!/(a!b!c!)) w^a (1-2w)^b w^c x^b y^c
            # Expand second factor: sum_{d=0}^j C(j,d) (1-w)^{j-d} w^d y^d
            for p in range(i + 1):
                for q in range(i + 1 - p):
                    r = i - p - q # power of constant w
                    # multinomial coeff i!/(p! q! r!) = C(i, p) * C(i-p, q)
                    c1 = Fraction(comb(i, p) * comb(i - p, q)) * (w ** (r + q)) * ((1 - 2 * w) ** p)
                    for d in range(j + 1):
                        c2 = Fraction(comb(j, d)) * ((1 - w) ** (j - d)) * (w ** d)
                        coeff = Fraction(1, 2) * c1 * c2
                        px = p
                        py = q + d
                        if px + py == n:
                            A[i][px] -= coeff
                        else:
                            b[i] += coeff * M[(px, py)]
        sol = solve_linear(A, b)
        for i in range(n + 1):
            M[(i, n - i)] = sol[i]
    return M

M_14 = derham_moments(Fraction(1, 4), 20)
# Verify Chaikin parabola x(t) = t^2, y(t) = 2t - t^2:
# int_0^1 t^{2i} (2t - t^2)^j dt = sum_{k=0}^j C(j,k) 2^{j-k} (-1)^k / (2i + j + k + 1)
chaikin_ok = True
for n in range(21):
    for i in range(n + 1):
        j = n - i
        exact = sum(Fraction(comb(j, k) * (2 ** (j - k)) * ((-1) ** k), 2 * i + j + k + 1) for k in range(j + 1))
        if M_14[(i, j)] != exact:
            chaikin_ok = False
            break

M_13 = derham_moments(Fraction(1, 3), 24)
dr13_x = [M_13[(n, 0)] for n in range(25)]
dr14_x = [M_14[(n, 0)] for n in range(21)]
dr13_prec = search_precurrence(dr13_x, max_order=3, max_deg=3)
dr14_prec = search_precurrence(dr14_x, max_order=3, max_deg=3)

print("\n=== de RHAM CURVE R_w(t) ===")
print("w=1/4 Chaikin parabola exact match on all M_{i,j} (i+j<=20, 231 moments):", chaikin_ok)
print("w=1/4 marginal x moments P-rec:", dr14_prec)
print("w=1/3 marginal x moments m_0..m_6:", [str(x) for x in dr13_x[:7]])
print("w=1/3 marginal x P-rec search (r<=3, d<=3):", dr13_prec)

# Save summary JSONL
records = [
    {"family": "cantor", "verdict": "BOTH", "m_0_to_6": [str(x) for x in cantor_m[:7]], "prec_r3_d3": cantor_prec},
    {"family": "conway_box_Q", "verdict": "NEITHER", "branch0_ok": q_branch0_ok, "branch1_ok": q_branch1_ok, "sym_ok": q_sym_ok, "R_branch0_ok": r_branch0_ok},
    {"family": "salem_a13", "verdict": "BOTH", "m_0_to_6": [str(x) for x in salem_13[:7]], "egf_ok_35": egf_salem_ok, "prec_r4_d4": salem_13_prec},
    {"family": "minkowski_a13", "verdict": "M10-ONLY", "alk_discrete_ok": alk_a_ok, "m_bounds_d7": [(p, str(lo), str(hi)) for p, lo, hi in m_bounds_a13]},
    {"family": "gauss_measure", "verdict": "BOTH", "I_0_to_5": [(str(r), str(s)) for r, s in I_sym[:6]], "prec_n40_ok": gauss_prec_ok},
    {"family": "derham_w14", "verdict": "BOTH", "chaikin_231_ok": chaikin_ok, "prec": dr14_prec},
    {"family": "derham_w13", "verdict": "M10-ONLY (2D measure) / BOTH (1D t-dilation on [0,1/2])", "m_0_to_6": [str(x) for x in dr13_x[:7]], "prec_r3_d3": dr13_prec},
]
with open("/workspace/research/transfer-layer/results.jsonl", "w") as f:
    for rec in records:
        f.write(json.dumps(rec) + "\n")
print("\nSaved /workspace/research/transfer-layer/results.jsonl")
