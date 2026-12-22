/-!
# SHADOWS-SPACE-001 (WP 6.100) — Global Uniqueness of `(3, 5)` / `(5, 3)` & 4-Lane `M_{p,q,r}` Trace Law (`dtbr_order_n_v49`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `unique_le_35`: if `2 ≤ p ≤ q`, `p ∣ (2 * q - 1)`, and `q ∣ (2 * p - 1)`, then `p = 3 ∧ q = 5`.
  2. `unique_35_or_53_all_pq`: for ALL `p, q : Nat` with `2 ≤ p, 2 ≤ q`,
     `p ∣ (2 * q - 1) → q ∣ (2 * p - 1) → (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)`!
     (Complete global uniqueness theorem — no upper bound on `p, q`!)
  3. `charpoly4_trace_exact`: exact cleared-denominator trace identity for 4-lane
     `M_{p,q,r} = m23_r ∘ m12_q ∘ m01_p`: `trNum4 p q r = p * q * r + c1_4 p q r` for ALL `p, q, r : Int`.
  4. `c1_4_outer_symm`: `c1_4 p q r = c1_4 r q p` (outer-edge symmetry).
  5. `c1_4_middle_not_symm`: `c1_4 3 2 3 ≠ c1_4 2 3 3` (middle bridge edge breaks full S_3 symmetry).
  6. `three_edge_full_cancel_witnesses`: verifies exact full cancellation `pqr ∣ c1_4 p q r` on
     `(2, 2, 6)` (`24`), `(3, 2, 3)` (`18`), and `(3, 8, 15)` (`720 = 2 * 360`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV49Unique4Lane

theorem unique_le_35 (p q : Nat) (hp : 2 ≤ p) (hpq : p ≤ q)
    (h1 : p ∣ (2 * q - 1)) (h2 : q ∣ (2 * p - 1)) :
    p = 3 ∧ q = 5 := by
  obtain ⟨m, hm⟩ := h2
  -- 1 <= 2*p - 1 < 2*q forces m = 1
  have hm1 : m = 1 := by
    match m with
    | 0 => simp at hm; omega
    | 1 => rfl
    | m' + 2 =>
      have hge : 2 * q ≤ q * (m' + 2) := by
        calc 2 * q = q * 2 := by omega
          _ ≤ q * (m' + 2) := Nat.mul_le_mul_left q (by omega)
      omega
  subst hm1
  have hq_eq : q = 2 * p - 1 := by omega
  rw [hq_eq] at h1
  have heq : 2 * (2 * p - 1) - 1 = 4 * p - 3 := by omega
  rw [heq] at h1
  have hdvd4p : p ∣ 4 * p := ⟨4, by omega⟩
  have hsub : p ∣ 4 * p - (4 * p - 3) := Nat.dvd_sub hdvd4p h1
  have h3 : p ∣ 3 := by
    rwa [show 4 * p - (4 * p - 3) = 3 by omega] at hsub
  have hple3 : p ≤ 3 := Nat.le_of_dvd (by decide) h3
  have hp_cases : p = 2 ∨ p = 3 := by omega
  rcases hp_cases with rfl | rfl
  · exfalso; revert h3; decide
  · exact ⟨rfl, by omega⟩

theorem unique_35_or_53_all_pq (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h1 : p ∣ (2 * q - 1)) (h2 : q ∣ (2 * p - 1)) :
    (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  by_cases hpq : p ≤ q
  · exact Or.inl (unique_le_35 p q hp hpq h1 h2)
  · have ⟨hq3, hp5⟩ := unique_le_35 q p hq (by omega) h2 h1
    exact Or.inr ⟨hp5, hq3⟩

-- 4-lane alternating chain M_{p,q,r} = m23_r ∘ m12_q ∘ m01_p
def c1_4 (p q r : Int) : Int :=
  3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r

def trNum4 (p q r : Int) : Int :=
  (p - 1) * q * r + (p - 1) * (q - 1) * r + p * (q - 1) * (r - 1) + p * q * (r - 1)

theorem charpoly4_trace_exact (p q r : Int) :
    trNum4 p q r = p * q * r + c1_4 p q r := by
  unfold trNum4 c1_4
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

theorem c1_4_outer_symm (p q r : Int) : c1_4 p q r = c1_4 r q p := by
  unfold c1_4
  have hpq : p * q = q * p := Int.mul_comm p q
  have hpr : p * r = r * p := Int.mul_comm p r
  have hqr : q * r = r * q := Int.mul_comm q r
  simp only [Int.mul_assoc]
  have h1 : p * (q * r) = r * (q * p) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [h1, hpq, hpr, hqr]
  omega

theorem c1_4_middle_not_symm :
    c1_4 3 2 3 = 18 ∧ c1_4 2 3 3 = 17 ∧ c1_4 3 2 3 ≠ c1_4 2 3 3 := by
  decide

theorem three_edge_full_cancel_witnesses :
    (c1_4 2 2 6 = 24 ∧ (2 * 2 * 6 : Int) ∣ c1_4 2 2 6) ∧
    (c1_4 3 2 3 = 18 ∧ (3 * 2 * 3 : Int) ∣ c1_4 3 2 3) ∧
    (c1_4 3 8 15 = 720 ∧ (3 * 8 * 15 : Int) ∣ c1_4 3 8 15) := by
  refine ⟨⟨by decide, ⟨1, by decide⟩⟩, ⟨by decide, ⟨1, by decide⟩⟩, ⟨by decide, ⟨2, by decide⟩⟩⟩

end DTBROrderNV49Unique4Lane
