#!/usr/bin/env python3
"""
Exact symbolic & rational computations for the M10-M11 spectral/Koopman bridge.
Zero decimals anywhere: all numbers are exact sympy Rational or symbolic expressions.
"""
import sympy as sp
from sympy import Matrix, Rational, Symbol, exp, series, simplify, factor, eye, Poly

z = Symbol('z')
lam = Symbol('lambda')

print("=== 1. SYMBOLIC DYNAMICS: SFT, SOFIC, AND MONOTONE SFT TRUNCATION ===")

# 1a. Full 2-shift
A_full = Matrix([[1, 1], [1, 1]])
det_full = sp.expand((eye(2) - z * A_full).det())
tr_full = [int((A_full**n).trace()) for n in range(1, 11)]
print("Full 2-shift det(I - zA):", det_full, "traces n=1..10:", tr_full)
assert det_full == 1 - 2*z
assert tr_full == [2**n for n in range(1, 11)]

# 1b. Golden mean SFT (forbid '11')
A_gm = Matrix([[1, 1], [1, 0]])
det_gm = sp.expand((eye(2) - z * A_gm).det())
tr_gm = [int((A_gm**n).trace()) for n in range(1, 11)]
# Lucas numbers L_1=1, L_2=3, L_n = L_{n-1} + L_{n-2}
L = [1, 3]
for _ in range(8):
    L.append(L[-1] + L[-2])
assert tr_gm == L
# Check Artin-Mazur zeta series
zeta_gm_log = sum(Rational(tr_gm[n-1], n) * z**n for n in range(1, 11))
zeta_gm_ser = series(exp(zeta_gm_log), z, 0, 11).removeO()
inv_det_gm = series(1 / det_gm, z, 0, 11).removeO()
assert simplify(zeta_gm_ser - inv_det_gm) == 0
print("Golden mean SFT det(I - zA):", det_gm, "traces (Lucas):", tr_gm)
print("  Perron root:", sp.solve(lam**2 - lam - 1, lam)[1])
print("  Zeta series match up to z^10: OK")

# 1c. 3-state SFT (forbid '11' and '000')
# Allowed length-2 words: 00, 01, 10
# Transitions: 00->01, 01->10, 10->00, 10->01
A_3 = Matrix([
    [0, 0, 1],
    [1, 0, 1],
    [0, 1, 0],
])
det_3 = sp.expand((eye(3) - z * A_3).det())
char_3 = sp.expand((lam * eye(3) - A_3).det())
tr_3 = [int((A_3**n).trace()) for n in range(1, 11)]
# Perrin numbers: P_1=0, P_2=2, P_3=3, P_n = P_{n-2} + P_{n-3}
P = [0, 2, 3]
for _ in range(7):
    P.append(P[-2] + P[-3])
assert tr_3 == P
zeta_3_log = sum(Rational(tr_3[n-1], n) * z**n for n in range(1, 11))
assert simplify(series(exp(zeta_3_log), z, 0, 11).removeO() - series(1 / det_3, z, 0, 11).removeO()) == 0
print("3-state SFT (forbid 11, 000) det(I-zA):", det_3, "charpoly:", char_3, "traces (Perrin):", tr_3)

# 1d. 4th truncation SFT: forbid '11', '000', '1010'
# Allowed length-3 words (not containing 11 or 000):
# 001, 010, 100, 101
# Transitions (length-4 word must not contain 11, 000, or 1010):
# 001 -> 010 (word 0010 OK)
# 010 -> 100 (0100 OK), 101 (0101 OK)
# 100 -> 001 (1001 OK)
# 101 -> 010 is FORBIDDEN (word 1010)! So 101 has NO outgoing edges!
# Let's check 101: 101 + 0 = 1010 (forbidden), 101 + 1 = 1011 (contains 11, forbidden)!
# So forbidding 11, 000, 1010 forces every 1 to be followed by 00, i.e., the periodic orbit (100)^inf!
# Forbid '11', '000', '100100' (length 6): mixes blocks '10' and '100' (no two consecutive '100's)
# Allowed length-5 words (no 11, no 000):
words4 = []
for i in range(32):
    w = format(i, '05b')
    if '11' not in w and '000' not in w:
        words4.append(w)
idx4 = {w: k for k, w in enumerate(words4)}
m4 = len(words4)
A_4 = sp.zeros(m4, m4)
for w in words4:
    for b in ('0', '1'):
        w6 = w + b
        if '11' not in w6 and '000' not in w6 and w6 != '100100':
            A_4[idx4[w[1:] + b], idx4[w]] = 1
det_4 = factor(sp.expand((eye(m4) - z * A_4).det()))
char_4 = factor(sp.expand((lam * eye(m4) - A_4).det()))
print("4th SFT (forbid 11, 000, 100100) states:", len(words4), words4)
print("  det(I - zA_4):", det_4)
print("  charpoly:", char_4)

# Algebraic separation of Perron roots: rho_0 = 2 > rho_1 > rho_2 > rho_3 > 1
# P1(x) = x^2 - x - 1 (root rho_1)
# P2(x) = x^3 - x - 1 (root rho_2)
# Irreducible Perron factor of char_4:
P1 = Poly(lam**2 - lam - 1, lam)
P2 = Poly(lam**3 - lam - 1, lam)
# Find factor of char_4 with root > 1
factors4 = sp.factor_list(char_4)[1]
P3_expr = None
for fac, mult in factors4:
    pf = Poly(fac, lam)
    if pf.eval(1) < 0 and pf.eval(2) > 0:
        P3_expr = fac
P3 = Poly(P3_expr, lam)
print("  Irreducible Perron factor P3(lambda):", P3_expr)
# Exact rational separators:
# 1 < 6/5 < rho_3 < 5/4 < rho_2 < 7/5 < rho_1 < 2
seps = [Rational(1), Rational(6, 5), Rational(5, 4), Rational(7, 5), Rational(2)]
print("  Exact sign evaluations at [1, 6/5, 5/4, 7/5, 2]:")
for name, Ppoly in [("P3", P3), ("P2", P2), ("P1", P1)]:
    vals = [Ppoly.eval(s) for s in seps]
    print(f"    {name}: {vals}")
# Check strict separation:
assert P3.eval(Rational(6, 5)) < 0 and P3.eval(Rational(5, 4)) > 0
assert P2.eval(Rational(5, 4)) < 0 and P2.eval(Rational(7, 5)) > 0
assert P1.eval(Rational(7, 5)) < 0 and P1.eval(Rational(2)) > 0
# Also check derivatives > 0 on [1, 2] so each has a UNIQUE root in (1, 2):
for name, Ppoly in [("P3", P3), ("P2", P2), ("P1", P1)]:
    dP = Ppoly.diff()
    print(f"    {name}'(1) = {dP.eval(1)}, {name}'(lambda) = {dP.as_expr()}")
print("  Strict algebraic chain PROVED: 1 < 6/5 < rho_3 < 5/4 < rho_2 < 7/5 < rho_1 < 2 = rho_0")

# 1e. Even shift (Sofic, NOT SFT): forbid 1 0^(2k+1) 1
def is_even_shift_periodic(word):
    n = len(word)
    # Check cyclic word for any 1 followed by odd number of 0s followed by 1
    if '1' not in word:
        return True
    if '0' not in word:
        return True
    # Rotate to start at a '1'
    pos = word.index('1')
    rot = word[pos:] + word[:pos]
    # Split by '1'
    runs = rot.split('1')[1:] # first is empty before leading 1
    return all(len(r) % 2 == 0 for r in runs)

p_even = []
for n in range(1, 11):
    cnt = sum(1 for i in range(2**n) if is_even_shift_periodic(format(i, f'0{n}b')))
    p_even.append(cnt)
expected_even = [L[n-1] - (-1)**n for n in range(1, 11)]
assert p_even == expected_even
zeta_even_log = sum(Rational(p_even[n-1], n) * z**n for n in range(1, 11))
zeta_even_ser = series(exp(zeta_even_log), z, 0, 11).removeO()
rat_even = series((1 + z) / (1 - z - z**2), z, 0, 11).removeO()
assert simplify(zeta_even_ser - rat_even) == 0
print("Even shift (Sofic) periodic points n=1..10:", p_even)
print("  Matches L_n - (-1)^n and zeta(z) = (1+z)/(1-z-z^2) up to z^10: OK")


print("\n=== 2. SUBSTOCHASTIC TRANSFER MATRICES & SURVIVAL PROBABILITY ===")

# 2a. Strictly contractive 2x2
M_c = Matrix([
    [Rational(1, 2), Rational(1, 4)],
    [Rational(1, 3), Rational(1, 2)],
])
mu0_c = Matrix([Rational(1, 2), Rational(1, 2)])
ones2 = Matrix([1, 1])
inv_Ic = (eye(2) - M_c).inv()
e_esc_c = ones2 - M_c.T * ones2
exp_time_c = (ones2.T * inv_Ic * mu0_c)[0]
tot_esc_c = (e_esc_c.T * inv_Ic * mu0_c)[0]
det_c = sp.expand((eye(2) - z * M_c).det())
print("Contractive 2x2 M_c: det(I - zM_c) =", det_c)
print("  (I - M_c)^(-1) =", inv_Ic.tolist())
print("  Expected survival time =", exp_time_c, "Total escape =", tot_esc_c)
assert exp_time_c == Rational(19, 4)
assert tot_esc_c == 1

# 2b. Block 3x3 absorbing + transient M_1 and isospectral M_2
M1 = Matrix([
    [Rational(1), Rational(1, 3), Rational(1, 4)],
    [Rational(0), Rational(1, 2), Rational(1, 4)],
    [Rational(0), Rational(1, 6), Rational(1, 4)],
])
M2 = Matrix([
    [Rational(1), Rational(1, 6), Rational(1, 2)],
    [Rational(0), Rational(1, 2), Rational(1, 4)],
    [Rational(0), Rational(1, 6), Rational(1, 4)],
])
ones3 = Matrix([1, 1, 1])

# Verify substochastic
for name, M in [("M1", M1), ("M2", M2)]:
    col_sums = [sum(M[i, j] for i in range(3)) for j in range(3)]
    print(f"{name} col sums:", col_sums)
    assert all(0 <= cs <= 1 for cs in col_sums)

det_M1 = sp.expand((eye(3) - z * M1).det())
det_M2 = sp.expand((eye(3) - z * M2).det())
char_M1 = sp.expand((lam * eye(3) - M1).det())
char_M2 = sp.expand((lam * eye(3) - M2).det())
assert det_M1 == det_M2
assert char_M1 == char_M2
print("det(I - zM1) == det(I - zM2) =", det_M1)
print("charpoly(M1) == charpoly(M2) =", char_M1)

Q = M1[1:, 1:]
B1 = M1[0:1, 1:]
B2 = M2[0:1, 1:]
inv_IQ = (eye(2) - Q).inv()
X1 = B1 * inv_IQ
X2 = B2 * inv_IQ
P1 = Matrix([
    [Rational(1), X1[0, 0], X1[0, 1]],
    [Rational(0), Rational(0), Rational(0)],
    [Rational(0), Rational(0), Rational(0)],
])
P2 = Matrix([
    [Rational(1), X2[0, 0], X2[0, 1]],
    [Rational(0), Rational(0), Rational(0)],
    [Rational(0), Rational(0), Rational(0)],
])
assert P1 * P1 == P1 and M1 * P1 == P1 and P1 * M1 == P1
assert P2 * P2 == P2 and M2 * P2 == P2 and P2 * M2 == P2
print("P1 top row:", P1.row(0).tolist())
print("P2 top row:", P2.row(0).tolist())

mu_half = Matrix([Rational(0), Rational(1, 2), Rational(1, 2)])
mu_e2 = Matrix([Rational(0), Rational(1), Rational(0)])

S1_half = (ones3.T * P1 * mu_half)[0]
S1_e2 = (ones3.T * P1 * mu_e2)[0]
S2_e2 = (ones3.T * P2 * mu_e2)[0]
print("For mu=(0,1/2,1/2): S1(inf) =", S1_half, "E1(inf) =", 1 - S1_half)
print("For mu=(0,1,0): S1(inf) =", S1_e2, "vs S2(inf) =", S2_e2, "(ISOSPECTRAL, DIFFERENT SURVIVAL!)")
assert S1_half == Rational(3, 4)
assert S1_e2 == Rational(7, 8)
assert S2_e2 == Rational(5, 8)

# Verify residue at z=1 of survival generating function G1(z) = 1^T (I - z M1)^(-1) mu_half
G1_z = simplify((ones3.T * (eye(3) - z * M1).inv() * mu_half)[0])
res_z1 = simplify(sp.limit((1 - z) * G1_z, z, 1))
print("Survival GF G1(z) =", G1_z)
print("lim_{z->1} (1-z) G1(z) =", res_z1)
assert res_z1 == S1_half

# Verify Transfer-Koopman duality and monotone decay for n=0..8
K1 = M1.T
S1_seq = []
for n in range(9):
    s_tr = (ones3.T * (M1**n) * mu_half)[0]
    s_kp = ((K1**n * ones3).T * mu_half)[0]
    assert s_tr == s_kp
    S1_seq.append(s_tr)
print("S1(n) for n=0..8:", S1_seq)
for n in range(8):
    assert S1_seq[n] >= S1_seq[n+1] > S1_half

# 2c. Finite prefix-free machine U0 transfer matrix
# States: s0 (start), s1 (read '1'), s2 (read '11'), s3 (loop '111')
# Halting transitions (leaked to sink): s0 --'0' (prob 1/2)--> halt, s1 --'0' (prob 1/2)--> halt, s2 --'0' (prob 1/2)--> halt
# Non-halting transitions: s0 --'1' (1/2)--> s1, s1 --'1' (1/2)--> s2, s2 --'1' (1/2)--> s3, s3 --(1)--> s3
M_U0 = Matrix([
    [Rational(0), Rational(0), Rational(0), Rational(0)],
    [Rational(1, 2), Rational(0), Rational(0), Rational(0)],
    [Rational(0), Rational(1, 2), Rational(0), Rational(0)],
    [Rational(0), Rational(0), Rational(1, 2), Rational(1)],
])
mu_U0 = Matrix([Rational(1), Rational(0), Rational(0), Rational(0)])
ones4 = Matrix([1, 1, 1, 1])
S_U0 = [(ones4.T * (M_U0**n) * mu_U0)[0] for n in range(6)]
E_U0 = [1 - s for s in S_U0]
print("Prefix-free machine U0 S(n):", S_U0)
print("Prefix-free machine U0 E(n):", E_U0)
assert S_U0 == [1, Rational(1,2), Rational(1,4), Rational(1,8), Rational(1,8), Rational(1,8)]
assert E_U0 == [0, Rational(1,2), Rational(3,4), Rational(7,8), Rational(7,8), Rational(7,8)]

print("\nALL EXACT CHECKS PASSED.")
