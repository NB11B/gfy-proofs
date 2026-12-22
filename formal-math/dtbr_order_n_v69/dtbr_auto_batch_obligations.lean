/-!
# SHADOWS-SPACE-001 (WP 6.141) — Auto-Generated 4-Lane Batch Proof Obligations

Auto-emitted by `dtbr_4lane_batch_synth_wp6141.py` after Python counterexample filtering.
Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV69AutoBatch

theorem d1_linear_width_counterexample_n1_w3 : 1 * 2 ^ 3 > 1 * (3 + 1) := by decide

theorem d4_five_not_dvd_2a_3b (a b : Nat) : ¬ (5 ∣ 2 ^ a * 3 ^ b) := by
  intro h
  have h5 : (2 ^ a * 3 ^ b) % 5 ≠ 0 := by
    induction a with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul]
      induction b with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod]
        omega
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_mod]
      omega
  omega

theorem b5_lcm_2_3_6_eq_6 : Nat.lcm 2 (Nat.lcm 3 6) = 6 := by decide

theorem b6_lcm_2_4_8_eq_8 : Nat.lcm 2 (Nat.lcm 4 8) = 8 := by decide

theorem c6_word_len_den_bound_mono (k1 k2 : Nat) (h : k1 ≤ k2) : 3 ^ k1 ≤ 3 ^ k2 :=
  Nat.pow_le_pow_right (by decide : 0 < 3) h

theorem auto_batch_master :
    (1 * 2 ^ 3 > 1 * (3 + 1)) ∧
    (∀ a b : Nat, ¬ (5 ∣ 2 ^ a * 3 ^ b)) ∧
    (Nat.lcm 2 (Nat.lcm 3 6) = 6) ∧
    (Nat.lcm 2 (Nat.lcm 4 8) = 8) ∧
    (∀ k1 k2 : Nat, k1 ≤ k2 → 3 ^ k1 ≤ 3 ^ k2) := by
  exact ⟨
    d1_linear_width_counterexample_n1_w3,
    d4_five_not_dvd_2a_3b,
    b5_lcm_2_3_6_eq_6,
    b6_lcm_2_4_8_eq_8,
    c6_word_len_den_bound_mono
  ⟩

end DTBROrderNV69AutoBatch
