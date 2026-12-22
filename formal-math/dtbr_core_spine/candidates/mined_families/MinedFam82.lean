import DTBRCore
namespace MinedFam82
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

def lapP3 (x0 x1 x2 : Int) : Int := (x0 - x1) * (x0 - x1) + (x1 - x2) * (x1 - x2)
def lapC4 (x0 x1 x2 x3 : Int) : Int :=
  (x0 - x1) * (x0 - x1) + (x1 - x2) * (x1 - x2) +
  (x2 - x3) * (x2 - x3) + (x3 - x0) * (x3 - x0)
def lapK4 (x0 x1 x2 x3 : Int) : Int :=
  lapC4 x0 x1 x2 x3 + (x0 - x2) * (x0 - x2) + (x1 - x3) * (x1 - x3)

theorem lapP3_psd (x0 x1 x2 : Int) : 0 ≤ lapP3 x0 x1 x2 :=
  Int.add_nonneg (sq_nn _) (sq_nn _)

theorem lapC4_psd (x0 x1 x2 x3 : Int) : 0 ≤ lapC4 x0 x1 x2 x3 :=
  Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (sq_nn _) (sq_nn _)) (sq_nn _)) (sq_nn _)

theorem lapK4_psd (x0 x1 x2 x3 : Int) : 0 ≤ lapK4 x0 x1 x2 x3 :=
  Int.add_nonneg (Int.add_nonneg (lapC4_psd _ _ _ _) (sq_nn _)) (sq_nn _)

theorem lapP3_const_zero (c : Int) : lapP3 c c c = 0 := by unfold lapP3; grind
theorem lapC4_const_zero (c : Int) : lapC4 c c c c = 0 := by unfold lapC4; grind
theorem lapK4_const_zero (c : Int) : lapK4 c c c c = 0 := by unfold lapK4 lapC4; grind
theorem lapP3_shift_inv (s x0 x1 x2 : Int) : lapP3 (x0 + s) (x1 + s) (x2 + s) = lapP3 x0 x1 x2 := by
  unfold lapP3; grind
theorem lapC4_shift_inv (s x0 x1 x2 x3 : Int) :
    lapC4 (x0 + s) (x1 + s) (x2 + s) (x3 + s) = lapC4 x0 x1 x2 x3 := by
  unfold lapC4; grind
theorem lapK4_ge_lapC4 (x0 x1 x2 x3 : Int) : lapC4 x0 x1 x2 x3 ≤ lapK4 x0 x1 x2 x3 := by
  unfold lapK4
  have h1 := sq_nn (x0 - x2)
  have h2 := sq_nn (x1 - x3)
  omega

def laplacianStratum : VerifiedStratum where
  name := "GraphLaplacianPSD"
  α := Int
  op := fun x => x + 1
  inv := fun x => 0 ≤ lapP3 x 0 (-x) ∧ 0 ≤ x
  preserves := fun x hx => ⟨lapP3_psd (x + 1) 0 (-(x + 1)), by omega⟩
  negWitness := -1
  negBreaks := by decide

end MinedFam82
