import DTBRCore
namespace RR_LA_QuadFormInequalities

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hm := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

theorem am_gm_2_int (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have he : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  omega

theorem lagrange_identity_2d (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) =
    (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
  grind

theorem sum_sq_nonneg_list (xs : List Int) :
    0 ≤ xs.foldl (fun acc x => acc + x * x) 0 := by
  have hgen : ∀ init : Int, 0 ≤ init → 0 ≤ xs.foldl (fun acc x => acc + x * x) init := by
    induction xs with
    | nil => intro init hi; exact hi
    | cons x rest ih =>
      intro init hi
      simp only [List.foldl_cons]
      have hx : 0 ≤ x * x := sq_nonneg x
      exact ih (init + x * x) (by omega)
  exact hgen 0 (by decide)

theorem diag_dom_2x2_psd (a b c x y : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b * b ≤ a * c) :
    0 ≤ a * x * x + 2 * b * x * y + c * y * y := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      have hsq : b * b ≤ 0 := by simpa using hb
      have hnn : 0 ≤ b * b := sq_nonneg b
      have hzero : b * b = 0 := by omega
      exact (Int.mul_eq_zero.mp hzero).elim id id
    subst hb0
    have hy : 0 ≤ y * y := sq_nonneg y
    have hcy : 0 ≤ c * (y * y) := Int.mul_nonneg hc hy
    have he : 0 * x * x + 2 * 0 * x * y + c * y * y = c * (y * y) := by grind
    omega
  · have hap : 0 < a := by omega
    have hmul : 0 ≤ a * (a * x * x + 2 * b * x * y + c * y * y) := by
      have he : a * (a * x * x + 2 * b * x * y + c * y * y) =
          (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by grind
      have h1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := sq_nonneg _
      have h2 : 0 ≤ (a * c - b * b) * (y * y) :=
        Int.mul_nonneg (by omega) (sq_nonneg y)
      omega
    by_cases hneg : a * x * x + 2 * b * x * y + c * y * y < 0
    · have : a * (a * x * x + 2 * b * x * y + c * y * y) < 0 :=
        Int.mul_neg_of_pos_of_neg hap hneg
      omega
    · omega

end RR_LA_QuadFormInequalities
