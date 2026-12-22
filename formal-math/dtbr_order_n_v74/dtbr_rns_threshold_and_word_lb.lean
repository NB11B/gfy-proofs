/-!
# SHADOWS-SPACE-001 (WP 6.152) — All Three Vertical Frontiers Capstone (15th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `rns_prime_count_prevents_aliasing`: `W < P_mod → a ≤ W → b ≤ W → a % P_mod = b % P_mod → a = b`
  2. `rns_insufficient_moduli_aliases`: explicit refutation when `P_mod ≤ W`
  3. `semigroup_word_len_lower_bound`: `3 ^ k < d → ∀ j, j ≤ k → 3 ^ j < d`
  4. `grid_10x10_8prime_rns_fits`: `210 ^ 25 < 2 ^ 200 ∧ 2 ^ 200 < 2 ^ 240`
  5. `vertical_frontiers_master`: single-audit `Prop` capstone bundling all three frontiers!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV74VerticalFrontiers

theorem rns_prime_count_prevents_aliasing (W P_mod a b : Nat)
    (hcov : W < P_mod) (ha : a ≤ W) (hb : b ≤ W)
    (hmod : a % P_mod = b % P_mod) : a = b := by
  have hlt_a : a < P_mod := Nat.lt_of_le_of_lt ha hcov
  have hlt_b : b < P_mod := Nat.lt_of_le_of_lt hb hcov
  rwa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hmod

theorem rns_insufficient_moduli_aliases :
    ∃ W P_mod a b : Nat, P_mod ≤ W ∧ a ≤ W ∧ b ≤ W ∧ a ≠ b ∧ a % P_mod = b % P_mod := by
  exact ⟨7, 7, 0, 7, by decide, by decide, by decide, by decide, by decide⟩

theorem semigroup_word_len_lower_bound (k d : Nat) (h : 3 ^ k < d) :
    ∀ j : Nat, j ≤ k → 3 ^ j < d := by
  intro j hj
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) hj) h

theorem grid_10x10_8prime_rns_fits :
    210 ^ 25 < 2 ^ 200 ∧ 2 ^ 200 < 2 ^ 240 := by
  have h210 : 210 < 2 ^ 8 := by decide
  have hpow : 210 ^ 25 < (2 ^ 8) ^ 25 :=
    Nat.pow_lt_pow_left h210 (by decide : 25 ≠ 0)
  have hmul : (2 ^ 8) ^ 25 = 2 ^ 200 := by
    rw [← Nat.pow_mul]
  rw [hmul] at hpow
  exact ⟨hpow, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 200 < 240)⟩

theorem vertical_frontiers_master :
    (∀ W P_mod a b : Nat, W < P_mod → a ≤ W → b ≤ W → a % P_mod = b % P_mod → a = b) ∧
    (∃ W P_mod a b : Nat, P_mod ≤ W ∧ a ≤ W ∧ b ≤ W ∧ a ≠ b ∧ a % P_mod = b % P_mod) ∧
    (∀ k d : Nat, 3 ^ k < d → ∀ j : Nat, j ≤ k → 3 ^ j < d) ∧
    (210 ^ 25 < 2 ^ 200 ∧ 2 ^ 200 < 2 ^ 240) := by
  exact ⟨
    rns_prime_count_prevents_aliasing,
    rns_insufficient_moduli_aliases,
    semigroup_word_len_lower_bound,
    grid_10x10_8prime_rns_fits
  ⟩

end DTBROrderNV74VerticalFrontiers
