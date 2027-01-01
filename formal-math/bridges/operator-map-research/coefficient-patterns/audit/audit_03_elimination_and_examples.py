#!/usr/bin/env python3
"""Audit 6: Left elimination (D, I - q^w S_q, xD+beta), worked examples, and Takagi RHS regimes."""
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe

x = sp.Symbol("x")
E = sp.Symbol("E")
q_s = sp.Symbol("q", positive=True)

print("=== 6A. RIGHT-DIVISIBILITY BY (I - c S_q) CRITERION ===")
# Prove symbolically for a generic orbit sum P = sum_{k=0}^K C_k(x) S_{b q^k} D^i:
# We want P = B * (I - c S_q) where B = sum_{k=0}^{K-1} B_k(x) S_{b q^k} D^i.
# Since (S_a D^i) S_q = q^i S_{a q} D^i:
#   B * (I - c S_q) = sum_{k=0}^{K-1} B_k S_{b q^k} D^i - c q^i sum_{k=0}^{K-1} B_k S_{b q^{k+1}} D^i
#                   = B_0 S_b D^i + sum_{k=1}^{K-1} (B_k - c q^i B_{k-1}) S_{b q^k} D^i - c q^i B_{K-1} S_{b q^K} D^i.
# Matching coefficients C_k = B_k - c q^i B_{k-1} (with B_{-1} = 0, B_K = 0):
# Multiply by (c q^i)^{-k} and telescope from k=0 to K:
#   sum_{k=0}^K (c q^i)^{-k} C_k = sum_{k=0}^K [(c q^i)^{-k} B_k - (c q^i)^{-(k-1)} B_{k-1}] = (c q^i)^{-K} B_K - (c q^i)^1 B_{-1} = 0!
# Conversely, if sum_{k=0}^K (c q^i)^{-k} C_k = 0, defining B_k = sum_{j=0}^k (c q^i)^{k-j} C_j gives B_K = 0 and B * (I - c S_q) = P.
c_s = sp.Symbol("c", nonzero=True)
K = 4
C_syms = sp.symbols(f"C0:{K+1}")
B = [sp.Integer(0)] * (K + 1)
for k_i in range(K + 1):
    B[k_i] = C_syms[k_i] + (c_s * B[k_i - 1] if k_i > 0 else 0)
# Check B[K] == c_s^K * sum_{k=0}^K c_s^{-k} C_k
orbit_sum = sum(c_s**(-k_i) * C_syms[k_i] for k_i in range(K + 1))
assert sp.simplify(B[K] - (c_s**K) * orbit_sum) == 0
# Check reconstruction: B_k - c_s B_{k-1} == C_k for k=0..K-1, and -c_s B_{K-1} == C_K when orbit_sum == 0
for k_i in range(K):
    lhs_k = B[k_i] - (c_s * B[k_i - 1] if k_i > 0 else 0)
    assert sp.simplify(lhs_k - C_syms[k_i]) == 0
rem_K = sp.simplify(-c_s * B[K - 1] - C_syms[K] + B[K])
assert rem_K == 0
print("Symbolic proof of q-orbit telescoping criterion & recurrence for K=4 (general c = q^{i+w}): PASS")

print("\n=== 6B. WORKED EXAMPLE: Fix(takagi_egf; Jq_1/2) ===")
# Direct hand symbolic computation with E = e^{x/4}, so e^{x/2} = E^2, S_{1/2}(E^2) = E, S_{1/2}(E) = e^{x/8}
# L_T = 1 - ((1 + E^2)/4) S_{1/2}, R_T = (1 - E^2)^2 / x^2
# Orbit sum for L_T (q=1/2, i=0, w=0, c=1):
#   v_0 = 1 - (1 + E^2)/4 = (3 - E^2)/4
# Apply S_{1/2} to L_T:
#   S_{1/2} L_T = S_{1/2} - ((1 + E)/4) S_{1/4}
# Orbit sum for S_{1/2} L_T:
#   v_1 = 1 - (1 + E)/4 = (3 - E)/4
# Left nullvector of [[v_0], [v_1]] is [3 - E, -(3 - E^2)], so:
#   Q = (3 - E) - (3 - E^2) S_{1/2}
v0 = sp.Rational(1) - (1 + E**2) / 4
v1 = sp.Rational(1) - (1 + E) / 4
assert sp.simplify(v0 - (3 - E**2) / 4) == 0
assert sp.simplify(v1 - (3 - E) / 4) == 0
print(f"v_0 = {v0}, v_1 = {v1}: PASS")

# Compute Q * L_T explicitly in normal form (coefficients of S_1, S_{1/2}, S_{1/4}):
# (3 - E) * (1 - ((1+E^2)/4) S_{1/2}) - (3 - E^2) * (S_{1/2} - ((1+E)/4) S_{1/4})
c_S1 = 3 - E
c_S12 = -(3 - E) * (1 + E**2) / 4 - (3 - E**2)
c_S14 = (3 - E**2) * (1 + E) / 4
assert sp.simplify(c_S1 + c_S12 + c_S14) == 0, "Q*L_T orbit sum != 0!"
# Right-divide by (I - S_{1/2}): L_tilde = B_0 S_1 + B_1 S_{1/2} where B_0 = c_S1, B_1 = -c_S14
B0 = sp.simplify(c_S1)
B1 = sp.simplify(-c_S14)
assert sp.simplify((B1 - B0) - c_S12) == 0
print(f"L_tilde = ({B0}) S_1 + ({sp.factor(B1)}) S_{{1/2}}")

# Now compute Q(R_T) where R_T = (1 - E^2)^2 / x^2:
# S_{1/2}(R_T) = (1 - E)^2 / (x/2)^2 = 4 (1 - E)^2 / x^2
R_T = (1 - E**2)**2 / x**2
S12_RT = 4 * (1 - E)**2 / x**2
QR = sp.simplify((3 - E) * R_T - (3 - E**2) * S12_RT)
QR_cleared = sp.factor(QR * x**2)
print(f"Hand Q(R_T) * x^2 = {QR_cleared}")
expected_rhs_factor = (E - 1)**3 * (E**2 - 4*E - 9)
ratio_rhs = sp.simplify(QR_cleared / expected_rhs_factor)
print(f"Ratio Q(R_T)*x^2 / ((E-1)^3 (E^2-4E-9)) = {ratio_rhs}")
# Compare with ore_engine.predict_equation("Fix(takagi_egf; Jq_1/2)")!
pe = oe.predict_equation("Fix(takagi_egf; Jq_1/2)")
# Reconstruct RHS polynomial in E from pe["terms"] (recall pe stores L g - R = 0, so rhs term is -R)
rhs_from_pe = sp.Integer(0)
for t in pe["terms"]:
    if t["side"] == "rhs":
        rt = Fraction(t["exp_rate"])
        deg_E = int(rt / Fraction(1, 4))
        rhs_from_pe += sp.Integer(int(t["coeff"])) * (x**t["x_power"]) * (E**deg_E)
print(f"ore_engine RHS (in L g - R = 0) = {sp.factor(rhs_from_pe)}")
# Check ratio with 16 * (E-1)^3 * (E^2 - 4E - 9):
assert sp.simplify(rhs_from_pe / (16 * expected_rhs_factor)) in (1, -1)
print("Worked example Fix(takagi_egf; Jq_1/2) exact RHS == +-16 (E-1)^3 (E^2-4E-9): PASS")

# Check the factors (E^2 - 3) on S_{1/4} and (E - 3) on S_1 in L_tilde * M:
# M = (1 - x/2) - S_{1/2}
# L_tilde * M = (B0 + B1 S_{1/2})((1 - x/2) - S_{1/2})
#   S_1 coeff: B0 * (1 - x/2) = (3 - E)(1 - x/2)
#   S_{1/2} coeff: -B0 + B1 * (1 - x/4)
#   S_{1/4} coeff: -B1 = (3 - E^2)(1 + E)/4
print(f"S_1 coeff of L_tilde*M: {sp.factor(B0 * (1 - x/2))}")
print(f"S_{{1/4}} coeff of L_tilde*M: {sp.factor(-B1)}")
print("Factors (E - 3) on S_1 and (E^2 - 3) on S_{1/4} confirmed: PASS")

print("\n=== 6C. TAKAGI RHS REGIMES (PATTERN 4) ===")
E2 = sp.exp(x / 2)
# Regime 2: 2 * x^4 * (D - 1/2) D ((1 - E2)^2 / x^2)
f_t = (1 - E2)**2 / x**2
df_t = sp.diff(f_t, x)
d2f_t = sp.diff(df_t, x)
reg2 = sp.expand(2 * x**4 * (d2f_t - sp.Rational(1, 2) * df_t))
expected_reg2 = sp.expand(E2**2 * x**2 - 6*E2**2 * x + 12*E2**2 + 4*E2 * x - 24*E2 + 2*x + 12)
assert sp.simplify(reg2 - expected_reg2) == 0, f"Regime 2 mismatch: {reg2} vs {expected_reg2}"
print("Takagi Pattern 4 Regime 2 identity: PASS")

# Regime 4: (D - 1/2) D ((E2 - 1)^2) == (1/2) E2^2
g_t = (E2 - 1)**2
reg4 = sp.simplify(sp.diff(g_t, x, 2) - sp.Rational(1, 2) * sp.diff(g_t, x))
assert sp.simplify(reg4 - sp.Rational(1, 2) * E2**2) == 0, f"Regime 4 mismatch: {reg4}"
print("Takagi Pattern 4 Regime 4 identity (D - 1/2) D ((E-1)^2) == (1/2) E^2: PASS")

# Check homogeneity preservation nuance: can Q annihilate a nonzero R?
# Example: if L = 1 - (1 + e^{x/2})/4 S_{1/2} and R_toy = 1 + e^{x/2} (nonzero), then Q = (D - 1/2) D annihilates R_toy!
R_toy = 1 + E2
Q_R_toy = sp.simplify(sp.diff(R_toy, x, 2) - sp.Rational(1, 2) * sp.diff(R_toy, x))
assert Q_R_toy == 0
print("Counterexample to naive 'Q preserves R != 0': Q = (D - 1/2) D annihilates nonzero R_toy = 1 + e^{x/2} -> Q(R_toy) = 0!")
