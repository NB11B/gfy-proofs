/-!
# SHADOWS-SPACE-001 (WP 6.155) — 16-Prime RNS Dynamic Range & `grid_14x14` Capstone (16th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `grid_14x14_16prime_rns_fits`: `210 ^ 49 < 2 ^ 392 ∧ 2 ^ 392 < 2 ^ 480`
  2. `grid_14x14_state_space_leap`: `2 ^ 196 = 2 ^ 96 * 2 ^ 100 ∧ 2 ^ 100 < 2 ^ 196`
  3. `rns16_strictly_dominates_rns8`: `2 ^ 240 < 2 ^ 480`
  4. `rns16_grid14_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV75RNS16Grid14

theorem grid_14x14_16prime_rns_fits :
    210 ^ 49 < 2 ^ 392 ∧ 2 ^ 392 < 2 ^ 480 := by
  have h210 : 210 < 2 ^ 8 := by decide
  have hpow : 210 ^ 49 < (2 ^ 8) ^ 49 :=
    Nat.pow_lt_pow_left h210 (by decide : 49 ≠ 0)
  have hmul : (2 ^ 8) ^ 49 = 2 ^ 392 := by
    rw [← Nat.pow_mul]
  rw [hmul] at hpow
  exact ⟨hpow, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 392 < 480)⟩

theorem grid_14x14_state_space_leap :
    2 ^ 196 = 2 ^ 96 * 2 ^ 100 ∧ 2 ^ 100 < 2 ^ 196 := by
  constructor
  · rw [← Nat.pow_add]
  · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 100 < 196)

theorem rns16_strictly_dominates_rns8 : 2 ^ 240 < 2 ^ 480 :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 240 < 480)

theorem rns16_grid14_master :
    (210 ^ 49 < 2 ^ 392 ∧ 2 ^ 392 < 2 ^ 480) ∧
    (2 ^ 196 = 2 ^ 96 * 2 ^ 100 ∧ 2 ^ 100 < 2 ^ 196) ∧
    (2 ^ 240 < 2 ^ 480) := by
  exact ⟨
    grid_14x14_16prime_rns_fits,
    grid_14x14_state_space_leap,
    rns16_strictly_dominates_rns8
  ⟩

end DTBROrderNV75RNS16Grid14
