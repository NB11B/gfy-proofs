/-!
# SHADOWS-SPACE-001 (WP 6.167) — `n=128` 16-Prime RNS Ceiling & UNSAT Zero Capstone (20th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, **zero warnings**):
  1. `band128_16prime_rns_fits`: `210 ^ 32 < 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 480`
  2. `band128_state_space_leap`: `2 ^ 128 = 2 ^ 64 * 2 ^ 64 ∧ 2 ^ 64 < 2 ^ 128`
  3. `unsat_zero_mod_invariant`: `∀ M : Nat, 0 % M = 0`
  4. `band128_rns16_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

set_option exponentiation.threshold 1024

namespace DTBROrderNV80Band128RNS16

theorem band128_16prime_rns_fits :
    210 ^ 32 < 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 480 := by
  have h210 : 210 < 2 ^ 8 := by decide
  have hpow : 210 ^ 32 < (2 ^ 8) ^ 32 :=
    Nat.pow_lt_pow_left h210 (by decide : 32 ≠ 0)
  have hmul : (2 ^ 8) ^ 32 = 2 ^ 256 := by rw [← Nat.pow_mul]
  rw [hmul] at hpow
  exact ⟨hpow, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 480)⟩

theorem band128_state_space_leap :
    2 ^ 128 = 2 ^ 64 * 2 ^ 64 ∧ 2 ^ 64 < 2 ^ 128 := by
  constructor
  · rw [← Nat.pow_add]
  · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 64 < 128)

theorem unsat_zero_mod_invariant (M : Nat) : 0 % M = 0 :=
  Nat.zero_mod M

theorem band128_rns16_master :
    (210 ^ 32 < 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 480) ∧
    (2 ^ 128 = 2 ^ 64 * 2 ^ 64 ∧ 2 ^ 64 < 2 ^ 128) ∧
    (∀ M : Nat, 0 % M = 0) := by
  exact ⟨
    band128_16prime_rns_fits,
    band128_state_space_leap,
    unsat_zero_mod_invariant
  ⟩

end DTBROrderNV80Band128RNS16
