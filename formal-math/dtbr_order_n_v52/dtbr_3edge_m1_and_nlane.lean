/-!
# SHADOWS-SPACE-001 (WP 6.105) — Complete 3-Edge `m = 1` Uniqueness Across ALL `p, q, r ≥ 2` (`dtbr_order_n_v52`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves the **universal 3-edge `m = 1` uniqueness theorem** (no upper bound!):
  `∀ p q r : Int, 2 ≤ p → 2 ≤ q → 2 ≤ r →`
  `  (c1_4 p q r = p * q * r ↔ (p = 2 ∧ q = 2 ∧ r = 6) ∨ (p = 3 ∧ q = 2 ∧ r = 3) ∨ (p = 6 ∧ q = 2 ∧ r = 2))`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV52M1Unique

def c1_4 (p q r : Int) : Int :=
  3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r

theorem m1_iff_zero (p q r : Int) :
    c1_4 p q r = p * q * r ↔ 2 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r = 0 := by
  unfold c1_4
  simp only [Int.mul_assoc]
  omega

theorem q2_hyperbola (p r : Int) :
    (2 * p - 3) * (2 * r - 3) - 9 = 2 * (2 * p * 2 * r - 2 * p * 2 - 2 * p * r - 2 * 2 * r + p + r) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  rw [show p * (2 * r) = 2 * (p * r) by rw [← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc]]
  omega

theorem q2_case (p r : Int) (hp : 2 ≤ p) (hr : 2 ≤ r)
    (hz : 2 * p * 2 * r - 2 * p * 2 - 2 * p * r - 2 * 2 * r + p + r = 0) :
    (p = 2 ∧ r = 6) ∨ (p = 3 ∧ r = 3) ∨ (p = 6 ∧ r = 2) := by
  have hhyp := q2_hyperbola p r
  rw [hz] at hhyp
  have hprod : (2 * p - 3) * (2 * r - 3) = 9 := by omega
  have hhi : 2 * p - 3 ≤ 9 := by
    by_cases hgt : 10 ≤ 2 * p - 3
    · have := Int.mul_le_mul hgt (show 1 ≤ 2 * r - 3 by omega) (by omega) (by omega)
      omega
    · omega
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

theorem p2_q_ge3_hyperbola (q r : Int) :
    (2 * q - 3) * (2 * r - 4) - 8 =
      2 * (2 * 2 * q * r - 2 * 2 * q - 2 * 2 * r - 2 * q * r + 2 + r) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  rw [show q * (2 * r) = 2 * (q * r) by rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]]
  omega

theorem p2_q_ge3_impossible (q r : Int) (hq : 3 ≤ q) (hr : 2 ≤ r)
    (hz : 2 * 2 * q * r - 2 * 2 * q - 2 * 2 * r - 2 * q * r + 2 + r = 0) : False := by
  have hhyp := p2_q_ge3_hyperbola q r
  rw [hz] at hhyp
  have hprod : (2 * q - 3) * (2 * r - 4) = 8 := by omega
  have hq_hi : 2 * q - 3 ≤ 8 := by
    have hr_pos : 1 ≤ 2 * r - 4 := by
      by_cases h0 : 2 * r - 4 = 0
      · rw [h0, Int.mul_zero] at hprod; omega
      · omega
    by_cases hgt : 9 ≤ 2 * q - 3
    · have := Int.mul_le_mul hgt hr_pos (by omega) (by omega)
      omega
    · omega
  have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq_cases with rfl | rfl | rfl <;> omega

theorem ge3_all_pos (p q r : Int) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) :
    0 < 2 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r := by
  have h1 : 3 * (p * q) ≤ p * q * r := by
    calc 3 * (p * q) = (p * q) * 3 := Int.mul_comm 3 (p * q)
      _ ≤ (p * q) * r := Int.mul_le_mul_of_nonneg_left hr (Int.mul_nonneg (by omega) (by omega))
  have h2 : 3 * (p * r) ≤ p * q * r := by
    calc 3 * (p * r) = (p * r) * 3 := Int.mul_comm 3 (p * r)
      _ ≤ (p * r) * q := Int.mul_le_mul_of_nonneg_left hq (Int.mul_nonneg (by omega) (by omega))
      _ = p * q * r := by simp only [Int.mul_assoc]; rw [Int.mul_comm r q]
  have h3 : 3 * (q * r) ≤ p * q * r := by
    calc 3 * (q * r) ≤ p * (q * r) := Int.mul_le_mul_of_nonneg_right hp (Int.mul_nonneg (by omega) (by omega))
      _ = p * q * r := (Int.mul_assoc p q r).symm
  have hle : p * q + p * r + q * r ≤ p * q * r := by omega
  simp only [Int.mul_assoc] at hle ⊢
  omega

theorem m1_3edge_unique_iff (p q r : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    c1_4 p q r = p * q * r ↔
      (p = 2 ∧ q = 2 ∧ r = 6) ∨ (p = 3 ∧ q = 2 ∧ r = 3) ∨ (p = 6 ∧ q = 2 ∧ r = 2) := by
  constructor
  · intro h
    have hz := (m1_iff_zero p q r).mp h
    by_cases hq2 : q = 2
    · subst hq2
      rcases q2_case p r hp hr hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · have hq3 : 3 ≤ q := by omega
      by_cases hp2 : p = 2
      · subst hp2; exact False.elim (p2_q_ge3_impossible q r hq3 hr hz)
      · by_cases hr2 : r = 2
        · subst hr2
          have hzr : 2 * 2 * q * p - 2 * 2 * q - 2 * 2 * p - 2 * q * p + 2 + p = 0 := by
            have hsym : 2 * p * q * 2 - 2 * p * q - 2 * p * 2 - 2 * q * 2 + p + 2 =
                        2 * 2 * q * p - 2 * 2 * q - 2 * 2 * p - 2 * q * p + 2 + p := by
              simp only [Int.mul_assoc]
              rw [show p * (q * 2) = 2 * (q * p) by
                rw [Int.mul_comm q 2, ← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc, Int.mul_comm p q]]
              rw [show p * q = q * p from Int.mul_comm p q]
              rw [show p * 2 = 2 * p from Int.mul_comm p 2]
              rw [show q * 2 = 2 * q from Int.mul_comm q 2]
              omega
            omega
          exact False.elim (p2_q_ge3_impossible q p hq3 hp hzr)
        · have hpos := ge3_all_pos p q r (by omega) hq3 (by omega)
          omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end DTBROrderNV52M1Unique
