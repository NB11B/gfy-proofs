import DTBRCore
namespace MinedFam117
open DTBRCore

def karaMul (B a1 a0 b1 b0 : Int) : Int :=
  let z0 := a0 * b0
  let z2 := a1 * b1
  let z1 := (a1 + a0) * (b1 + b0) - z2 - z0
  z2 * B * B + z1 * B + z0

def schoolMul (B a1 a0 b1 b0 : Int) : Int :=
  (a1 * B + a0) * (b1 * B + b0)

theorem kara_eq_school (B a1 a0 b1 b0 : Int) :
    karaMul B a1 a0 b1 b0 = schoolMul B a1 a0 b1 b0 := by
  unfold karaMul schoolMul; grind

theorem kara_base10_12_34 : karaMul 10 1 2 3 4 = 408 := by decide
theorem kara_base10_56_78 : karaMul 10 5 6 7 8 = 4368 := by decide
theorem kara_base2_3_5 : karaMul 2 1 1 2 1 = 15 := by decide
theorem kara_comm (B a1 a0 b1 b0 : Int) :
    karaMul B a1 a0 b1 b0 = karaMul B b1 b0 a1 a0 := by
  unfold karaMul; grind
theorem kara_zero_left (B b1 b0 : Int) : karaMul B 0 0 b1 b0 = 0 := by
  unfold karaMul; grind
theorem kara_zero_right (B a1 a0 : Int) : karaMul B a1 a0 0 0 = 0 := by
  unfold karaMul; grind
theorem kara_three_vs_four : (3 : Nat) < 4 := by decide
theorem kara_flip_cross_fails :
    (let z0 := (2 : Int) * 4; let z2 := 1 * 3; let z1 := (1 + 2) * (3 + 4) + z2 + z0; z2 * 100 + z1 * 10 + z0) ≠
    schoolMul 10 1 2 3 4 := by decide

def karaStratum : VerifiedStratum where
  name := "KaratsubaEqSchool"
  α := Int
  op := fun B => B + 1
  inv := fun B => karaMul B 1 2 3 4 = schoolMul B 1 2 3 4 ∧ 0 < B
  preserves := fun _ hB => ⟨kara_eq_school _ 1 2 3 4, by omega⟩
  negWitness := 0
  negBreaks := by decide

end MinedFam117
