/-!
# SHADOWS-SPACE-001 (WP 6.65) — Finite Fields `𝔽_p`: Fermat's Little Theorem & Composite Refutation (`dtbr_order_n_v36`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `fermat_f3`: `∀ a : Nat, a ^ 3 % 3 = a % 3`
  2. `fermat_f5`: `∀ a : Nat, a ^ 5 % 5 = a % 5`
  3. `fermat_f7`: `∀ a : Nat, a ^ 7 % 7 = a % 7`
  4. `fermat_composite_4_fails`: `2 ^ 4 % 4 ≠ 2 % 4` (composite negative control!)
  5. `z6_has_zero_divisor_no_inv`: `2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0` (inverses fail in `ℤ/6ℤ`!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV36Fermat

private theorem pow_mod_eq (a k m : Nat) : (a ^ k) % m = ((a % m) ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (a ^ k) a m, Nat.mul_mod ((a % m) ^ k) (a % m) m, ih, Nat.mod_mod]

theorem fermat_f3 (a : Nat) : a ^ 3 % 3 = a % 3 := by
  rw [pow_mod_eq a 3 3]
  have h : ∀ r : Nat, r < 3 → r ^ 3 % 3 = r := by decide
  exact h (a % 3) (Nat.mod_lt a (by decide))

theorem fermat_f5 (a : Nat) : a ^ 5 % 5 = a % 5 := by
  rw [pow_mod_eq a 5 5]
  have h : ∀ r : Nat, r < 5 → r ^ 5 % 5 = r := by decide
  exact h (a % 5) (Nat.mod_lt a (by decide))

theorem fermat_f7 (a : Nat) : a ^ 7 % 7 = a % 7 := by
  rw [pow_mod_eq a 7 7]
  have h : ∀ r : Nat, r < 7 → r ^ 7 % 7 = r := by decide
  exact h (a % 7) (Nat.mod_lt a (by decide))

theorem fermat_composite_4_fails : 2 ^ 4 % 4 ≠ 2 % 4 := by decide

theorem z6_has_zero_divisor_no_inv :
    2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0 := by decide

end DTBROrderNV36Fermat
