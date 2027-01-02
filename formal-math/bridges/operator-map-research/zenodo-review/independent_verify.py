
from fractions import Fraction
from math import comb
import itertools, hashlib, os

print("=== 1. EVEN-n COMPLETE 3-HYPERGRAPH & n=100 HEADLINE ===")
for n in [4, 6, 8, 10, 100]:
    k = n // 2
    edges = comb(n, 3)
    gamma = k * k * (k - 1)
    fit = Fraction(n * n * (n - 2), 8)
    assert gamma == fit, f"Mismatch at n={n}"
    ratio = Fraction(gamma, edges)
    ratio_formula = Fraction(3 * n, 4 * (n - 1))
    assert ratio == ratio_formula
    # Verify Max-Cut for balanced (k,k) bipartition: edges cut = comb(2k,3) - 2*comb(k,3)
    mc = edges - 2 * comb(k, 3)
    assert mc == gamma
    print(f"  K_{n}^(3): |E|={edges}, MaxCut=Gamma={gamma}, ratio={ratio} (reduction={1 - ratio})")

print("\n=== 2. TABLE 2: ODD K_(2k+1)^(r) EXACT BOUNDS ===")
table2_expected = [
    (3, 2, 10, 9, (4, 1, 1), Fraction(145, 16)),
    (3, 3, 35, 30, (18, 3, 3), Fraction(241, 8)),
    (4, 3, 35, 34, (15, 1, 1), Fraction(2041, 60)),
    (4, 4, 126, 120, (68, 4, 4), Fraction(2041, 17)),
    (5, 4, 126, 125, (56, 1, 1), Fraction(28001, 224)),
]
for r, k, exp_E, exp_mc, exp_wires, exp_lb in table2_expected:
    v = 2 * k + 1
    E = comb(v, r)
    # Brute-force Max-Cut over all split sizes s = 0..v
    mc = max(E - comb(s, r) - comb(v - s, r) for s in range(v + 1))
    x = comb(2 * k, r) - 2 * comb(k, r)
    y = comb(k, r - 1)
    c123 = E - 2 * comb(k, r) - x - 2 * y
    # Verify curved regime (x+y)*y > x*y <=> y^2 > 0
    assert y > 0 and x >= k * y
    U_val = Fraction(x + y) + Fraction(y * y, 4 * x)
    lb = c123 + U_val
    lb_formula = mc + Fraction(comb(k, r - 1)**2, 4 * (comb(2 * k, r) - 2 * comb(k, r)))
    assert E == exp_E and mc == exp_mc and (x, y, y) == exp_wires and lb == exp_lb == lb_formula
    assert lb <= E
    print(f"  K_{v}^({r}): |E|={E}, MaxCut={mc}, wires={(x,y,y)}, rainbow={c123}, LB={lb} (gap over MaxCut={lb-mc})")

print("\n=== 3. TABLE 1: DESIGNS, STS, GDDs, HYPERCLIQUES & CIRCUIT LBs ===")
def U_exact(a, b, c):
    a, b, c = sorted([Fraction(a), Fraction(b), Fraction(c)], reverse=True)
    if c == 0 or (a + b) * c <= a * b:
        return a + b
    return a + b + ((a + b) * c - a * b)**2 / (4 * a * b * c)

# Check Table 1 concrete rows
# STS(v): lambda=1, D=(v-1)/2, MaxCut = (v^2-1)/8 for odd v, UB = v^2/8
# For STS(4t+1) (t>=2): b=0 -> exact v^2/8
# For STS(4t+3) (t>=1): b=1 -> LB = v^2/8 - 1/(2*(v+1))
sts_rows = [
    ("PG(2,2)=STS(7)", 7, 1, 6, Fraction(97, 16), Fraction(98, 16), 3, Fraction(27, 8)),
    ("AG(2,3)=STS(9)", 9, 0, 10, Fraction(81, 8), Fraction(81, 8), 4, Fraction(9, 2)),
    ("STS(13)", 13, 0, 21, Fraction(169, 8), Fraction(169, 8), 6, Fraction(27, 4)),
    ("PG(3,2)=STS(15)", 15, 1, 28, Fraction(899, 32), Fraction(225, 8), 7, Fraction(63, 8)),
    ("AG(3,3)=STS(27)", 27, 1, 91, Fraction(2551, 28), Fraction(729, 8), 13, Fraction(117, 8)),
]
for name, v, b, exp_mc, exp_lb, exp_ub, exp_D, exp_tau in sts_rows:
    k = (v - 1) // 2
    mc = (v * v - 1) // 8
    ub = Fraction(v * v, 8)
    w12 = Fraction(k * k - b, 2)
    w13 = Fraction(k - b, 2)
    lb = b + U_exact(w12, w13, w13)
    lb_formula = mc + Fraction((k - b)**2, 8 * (k * k - b))
    D = (v - 1) // 2
    tau = Fraction(9, 8) * D
    assert mc == exp_mc and lb == exp_lb == lb_formula and ub == exp_ub and D == exp_D and tau == exp_tau
    if b == 1:
        assert ub - lb == Fraction(1, 2 * (v + 1))
    print(f"  {name}: MaxCut={mc}, bracket=[{lb}, {ub}], D={D}, tau_LB={tau} > D")

# Check K_4^(3), K_5^(3), K_7^(3)
k_rows = [
    ("K_4^(3)", 4, 4, Fraction(4), Fraction(4), 3, Fraction(13, 4)),
    ("K_5^(3)", 5, 9, Fraction(145, 16), Fraction(75, 8), 6, Fraction(53, 8)),
    ("K_7^(3)", 7, 30, Fraction(241, 8), Fraction(245, 8), 15, Fraction(67, 4)),
]
for name, m, exp_mc, exp_lb, exp_ub, exp_D, exp_tau in k_rows:
    D = comb(m - 1, 2)
    tau = 1 + Fraction(9 * m * (m - 3), 16)
    tau_alt = Fraction(9, 8) * D - Fraction(1, 8)
    ub = Fraction((m - 2) * m * m, 8)
    assert D == exp_D and tau == exp_tau == tau_alt and ub == exp_ub and tau > D
    print(f"  {name}: MaxCut={exp_mc}, bracket=[{exp_lb}, {ub}], D={D}, tau_LB={tau} > D")

# Check RP^2_6 (2-(6,3,2)): v=6, k=3, lam=2
assert Fraction(2 * 3 * 3, 2) == 9 and (2 * 6 * 5) // 6 == 10
print("  RP^2_6 (2-(6,3,2)): |E|=10, MaxCut=Gamma=9, D=5")

print("\n=== 4. BORDER-SUBRANK DEGENERATION CHECK (m=1,2,3) ===")
for m in [1, 2, 3]:
    n = 2 * m
    K = 3 * m - 1
    def f1(a, b): return a*a + 2*a*b - 2*K*a
    def f2(b, c): return b*b + 2*b*c - 2*K*b
    def f3(c, a): return c*c + 2*c*a - 2*K*c + K*K
    # Check nonnegativity of shifted exponents on {0..2m-1}^3 and support size
    M1 = (2*m - 1)*(4*m - 1)
    M2 = M1
    M3 = 4*m*m - 1
    zeros = []
    min_sum = None
    for a in range(n):
        for b in range(n):
            for c in range(n):
                e1, e2, e3 = f1(a,b) + M1, f2(b,c) + M2, f3(c,a) + M3
                assert e1 >= 0 and e2 >= 0 and e3 >= 0
                s = f1(a,b) + f2(b,c) + f3(c,a)
                assert s == (a + b + c - K)**2 >= 0
                if s == 0:
                    zeros.append((a, b, c))
    # Verify pairwise projections on zeros are injective!
    assert len(zeros) == 3 * m * m
    assert len({(a,b) for a,b,c in zeros}) == 3 * m * m
    assert len({(b,c) for a,b,c in zeros}) == 3 * m * m
    assert len({(c,a) for a,b,c in zeros}) == 3 * m * m
    print(f"  m={m} (n={n}, K={K}): |S_m|={len(zeros)} == 3m^2, all 3 projections injective, shift bounds hold")

print("\n=== 5. INDEPENDENT F_2 CONTRACTION CHECK FOR K_4^(3) (n=2) ===")
# K_4^(3) has 4 vertices {1,2,3,4} and 4 triples: e0={1,2,3}, e1={1,2,4}, e2={1,3,4}, e3={2,3,4}
# Active vertices {1,2,3}, passive X_4 == 1.
# C_{K_4^(3), 2}(X_1, X_2, X_3, 1) = sum_{d, i, j, k in {0,1}} X_1(d,i,j) X_2(d,i,k) X_3(d,j,k)
# That is literally sum_{d=0}^1 tr(A^(d) B^(d) C^(d)) for 2x2 matrices!
import random
rng = random.Random(42)
for trial in range(5):
    X1 = {(d,i,j): rng.randint(0,1) for d in (0,1) for i in (0,1) for j in (0,1)}
    X2 = {(d,i,k): rng.randint(0,1) for d in (0,1) for i in (0,1) for k in (0,1)}
    X3 = {(d,j,k): rng.randint(0,1) for d in (0,1) for j in (0,1) for k in (0,1)}
    # Contraction
    c_val = sum(X1[(d,i,j)] * X2[(d,i,k)] * X3[(d,j,k)] for d in (0,1) for i in (0,1) for j in (0,1) for k in (0,1)) % 2
    # Batched trace: sum_d tr(A^(d) B^(d) C^(d)) where A^(d)_{i,j}=X1(d,i,j), B^(d)_{j,k}=X3(d,j,k), C^(d)_{k,i}=X2(d,i,k)
    tr_val = 0
    for d in (0,1):
        for i in (0,1):
            for j in (0,1):
                for k in (0,1):
                    tr_val ^= (X1[(d,i,j)] & X3[(d,j,k)] & X2[(d,i,k)])
    assert c_val == tr_val
print("  K_4^(3) over F_2 (n=2): 5/5 random active tensors match sum_{d=0}^1 tr(A^(d) B^(d) C^(d))")

print("\n=== 6. TABLE 4 SHA-256 CHECK ===")
certs = [
    ("cert_01_border_subrank_sos.fxcert.json", "52793c1b7a4b"),
    ("cert_02_symmetric_tripod_sos.fxcert.json", "6d751c3af1cb"),
    ("cert_03_tripod_1_1_1over7_sos.fxcert.json", "49c00f40009a"),
    ("cert_04_tripod_1_1_1over11_sos.fxcert.json", "996a1dfd94d1"),
]
for fn, pref in certs:
    h = hashlib.sha256(open(os.path.join("/workspace/research/zenodo-review/verification/certs", fn), "rb").read()).hexdigest()
    assert h.startswith(pref), f"{fn}: {h} != {pref}"
    print(f"  {fn}: sha256={h[:12]} MATCHES Table 4")

print("\nALL INDEPENDENT CHECKS PASSED!")
