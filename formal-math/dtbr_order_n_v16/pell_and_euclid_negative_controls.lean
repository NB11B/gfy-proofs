/-!
# SHADOWS-SPACE-001 (WP 6.43) — Negative Controls for Pell `d = 4` & Euclid `b = 0` (`dtbr_order_n_v16`)

Explicit Lean 4.37.1 boundary refutations (`timeout=None`, zero Mathlib, zero `sorry`):
  1. `pell_d4_has_rational_root`: At `d = 4`, `(p, q) = (2, 1)` satisfies `p^2 = 4 * q^2`.
  2. `pell_d4_non_rational_claim_false`: `¬ (∀ p q : Nat, q > 0 → p * p ≠ 4 * (q * q))`.
  3. `euclid_mod_lt_fails_at_b0`: Dropping `0 < b` breaks `a % b < b` at `(0, 0)`.
  4. `euclid_bad_sum_eq_gcd_false`: `¬ (∀ a b : Nat, a + b = Nat.gcd a b)` (`(1, 1)` gives `2 ≠ 1`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV16

/-- 1. Concrete rational root at `d = 4`: `2^2 = 4 * 1^2`. -/
theorem pell_d4_has_rational_root : 2 * 2 = 4 * (1 * 1) := rfl

/-- 2. Replacing `2` with the square `4` refutes the irrationality claim. -/
theorem pell_d4_non_rational_claim_false :
    ¬ (∀ p q : Nat, q > 0 → p * p ≠ 4 * (q * q)) := by
  intro h
  exact h 2 1 (by decide) pell_d4_has_rational_root

/-- 3. Dropping `0 < b` breaks strict Euclidean descent `a % b < b` at `(0, 0)`. -/
theorem euclid_mod_lt_fails_at_b0 : ¬ (∀ a b : Nat, a % b < b) := by
  intro h
  have h0 := h 0 0
  simp at h0

/-- 4. Bogus conservation claim `a + b = gcd(a, b)` fails at `(1, 1)`. -/
theorem euclid_bad_sum_eq_gcd_false : ¬ (∀ a b : Nat, a + b = Nat.gcd a b) := by
  intro h
  have h11 := h 1 1
  simp at h11

end DTBROrderNV16
