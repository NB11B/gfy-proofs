import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam77
open DTBRCore MinedFam7LinearAlgebra

def cfMat (a : Int) : M2 := ⟨a, 1, 1, 0⟩
def cfProd : List Int → M2
  | [] => ⟨1, 0, 0, 1⟩
  | a :: rest => mul2 (cfMat a) (cfProd rest)

theorem cfMat_det (a : Int) : det2 (cfMat a) = -1 := by
  unfold det2 cfMat; grind

theorem cfProd_det (as : List Int) : det2 (cfProd as) = (-1 : Int) ^ as.length := by
  induction as with
  | nil => decide
  | cons a rest ih =>
    change det2 (mul2 (cfMat a) (cfProd rest)) = (-1 : Int) ^ (rest.length + 1)
    have hdm : det2 (mul2 (cfMat a) (cfProd rest)) = det2 (cfMat a) * det2 (cfProd rest) := by
      unfold det2 mul2; grind
    rw [hdm, cfMat_det, ih, Int.pow_succ]; grind

theorem cfProd_nil : cfProd [] = ⟨1, 0, 0, 1⟩ := rfl
theorem cfProd_single (a : Int) : cfProd [a] = ⟨a, 1, 1, 0⟩ := by
  simp [cfProd, cfMat, mul2]

theorem cfProd_append (xs ys : List Int) : cfProd (xs ++ ys) = mul2 (cfProd xs) (cfProd ys) := by
  induction xs with
  | nil =>
    change cfProd ys = mul2 ⟨1, 0, 0, 1⟩ (cfProd ys)
    cases cfProd ys; unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  | cons a rest ih =>
    change mul2 (cfMat a) (cfProd (rest ++ ys)) = mul2 (mul2 (cfMat a) (cfProd rest)) (cfProd ys)
    rw [ih]
    cases cfMat a; cases cfProd rest; cases cfProd ys
    unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem cfProd_sqrt2_3 : det2 (cfProd [1, 2, 2]) = -1 := by decide
theorem cfProd_sqrt2_4 : det2 (cfProd [1, 2, 2, 2]) = 1 := by decide
theorem cfProd_phi_5 : det2 (cfProd [1, 1, 1, 1, 1]) = -1 := by decide
theorem cfProd_phi_6 : det2 (cfProd [1, 1, 1, 1, 1, 1]) = 1 := by decide

def cfStratum : VerifiedStratum where
  name := "CFConvergentUnimodular"
  α := M2
  op := fun m => mul2 (cfMat 2) m
  inv := fun m => det2 m = 1 ∨ det2 m = -1
  preserves := fun m hm => by
    have hdm : det2 (mul2 (cfMat 2) m) = (-1) * det2 m := by unfold det2 mul2 cfMat; grind
    rw [hdm]
    cases hm with
    | inl h => right; rw [h]; decide
    | inr h => left; rw [h]; decide
  negWitness := ⟨3, 0, 0, 1⟩
  negBreaks := by decide

end MinedFam77
