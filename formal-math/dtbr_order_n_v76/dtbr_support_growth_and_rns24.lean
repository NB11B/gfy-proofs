/-!
# SHADOWS-SPACE-001 (WP 6.158) — Support-Growth Invariant & 24-Prime `grid_16x16` Capstone (17th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, **zero warnings**):
  1. `m01_preserves_lane2_zero`: applying `m01` keeps lane 2 strictly zero for all `a, b, p`
  2. `m01_iter_preserves_lane2_zero`: ANY finite chain of `m01` operators preserves `c = 0`!
  3. `lane2_active_not_m01_only`: `(4, 3, 2)` (lane 2 active) is unreachable by `m01` alone
  4. `grid_16x16_24prime_rns_fits`: `210 ^ 64 < 2 ^ 512 ∧ 2 ^ 512 < 2 ^ 720`
  5. `support_growth_rns24_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

set_option exponentiation.threshold 1024

namespace DTBROrderNV76SupportGrowthRNS24

structure S3 where
  a : Nat
  b : Nat
  c : Nat

def m01 (p : Nat) (s : S3) : S3 :=
  { a := (p - 1) * s.a + s.b, b := s.a + (p - 1) * s.b, c := p * s.c }

theorem m01_preserves_lane2_zero (p : Nat) (s : S3) (hc : s.c = 0) :
    (m01 p s).c = 0 := by
  simp [m01, hc]

theorem m01_iter_preserves_lane2_zero (ps : List Nat) (s : S3) (hc : s.c = 0) :
    (ps.foldl (fun acc p => m01 p acc) s).c = 0 := by
  induction ps generalizing s with
  | nil => exact hc
  | cons p rest ih =>
    simp only [List.foldl_cons]
    exact ih (m01 p s) (m01_preserves_lane2_zero p s hc)

theorem lane2_active_not_m01_only (ps : List Nat) :
    (ps.foldl (fun acc p => m01 p acc) ⟨1, 0, 0⟩).c ≠ 2 := by
  rw [m01_iter_preserves_lane2_zero ps ⟨1, 0, 0⟩ rfl]
  decide

theorem grid_16x16_24prime_rns_fits :
    210 ^ 64 < 2 ^ 512 ∧ 2 ^ 512 < 2 ^ 720 := by
  have h210 : 210 < 2 ^ 8 := by decide
  have hpow : 210 ^ 64 < (2 ^ 8) ^ 64 :=
    Nat.pow_lt_pow_left h210 (by decide : 64 ≠ 0)
  have hmul : (2 ^ 8) ^ 64 = 2 ^ 512 := by
    rw [← Nat.pow_mul]
  rw [hmul] at hpow
  exact ⟨hpow, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 512 < 720)⟩

theorem support_growth_rns24_master :
    (∀ p : Nat, ∀ s : S3, s.c = 0 → (m01 p s).c = 0) ∧
    (∀ ps : List Nat, (ps.foldl (fun acc p => m01 p acc) ⟨1, 0, 0⟩).c ≠ 2) ∧
    (210 ^ 64 < 2 ^ 512 ∧ 2 ^ 512 < 2 ^ 720) := by
  exact ⟨
    m01_preserves_lane2_zero,
    lane2_active_not_m01_only,
    grid_16x16_24prime_rns_fits
  ⟩

end DTBROrderNV76SupportGrowthRNS24
