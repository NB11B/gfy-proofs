import DTBRCore
namespace MinedFam95
open DTBRCore

def pick2A (i b : Nat) : Int := 2 * (i : Int) + (b : Int) - 2

theorem pick_rect (w h : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    pick2A ((w - 1) * (h - 1)) (2 * w + 2 * h) = 2 * (w : Int) * (h : Int) := by
  unfold pick2A; grind

theorem pick_unit_sq : pick2A 0 4 = 2 := by decide
theorem pick_2x3_rect : pick2A 2 10 = 12 := by decide
theorem pick_3x4_rect : pick2A 6 14 = 24 := by decide
theorem pick_5x5_sq : pick2A 16 20 = 50 := by decide
theorem pick_right_tri_1_1 : pick2A 0 3 = 1 := by decide
theorem pick_right_tri_2_2 : pick2A 0 6 = 4 := by decide
theorem pick_right_tri_3_3 : pick2A 1 9 = 9 := by decide
theorem pick_drop_minus1_fails : (2 * 0 + 4 : Int) ≠ 2 := by decide

def pickStratum : VerifiedStratum where
  name := "PickRectPositiveArea"
  α := Nat
  op := fun w => w + 1
  inv := fun w => 0 < pick2A ((w - 1) * 1) (2 * w + 4) ∧ 1 ≤ w
  preserves := fun w hw => by
    refine ⟨?_, by omega⟩
    unfold pick2A; grind
  negWitness := 0
  negBreaks := by decide

end MinedFam95
