import DTBRCore
namespace RR_An_PrimalDualGapNonneg

def gapSum : List (Int × Int × Nat) → Int
  | [] => 0
  | (uv, c, p) :: rest => (c - uv) * (p : Int) + gapSum rest

theorem gapSum_nonneg (plan : List (Int × Int × Nat))
    (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1) :
    0 ≤ gapSum plan := by
  induction plan with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have hd : uv ≤ c := hfeas (uv, c, p) (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, e'.1 ≤ e'.2.1 := fun e' he' => hfeas e' (List.mem_cons_of_mem _ he')
    have hm : 0 ≤ (c - uv) * (p : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg p)
    have hih := ih hr
    simp only [gapSum]; omega

theorem gapSum_append (a b : List (Int × Int × Nat)) :
    gapSum (a ++ b) = gapSum a + gapSum b := by
  induction a with
  | nil => simp [gapSum]
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    simp only [List.cons_append, gapSum, ih]; omega

theorem gapSum_zero_of_tight (plan : List (Int × Int × Nat))
    (htight : ∀ e ∈ plan, e.1 = e.2.1) :
    gapSum plan = 0 := by
  induction plan with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have ht : uv = c := htight (uv, c, p) (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, e'.1 = e'.2.1 := fun e' he' => htight e' (List.mem_cons_of_mem _ he')
    simp only [gapSum, ht, ih hr]; omega

end RR_An_PrimalDualGapNonneg
