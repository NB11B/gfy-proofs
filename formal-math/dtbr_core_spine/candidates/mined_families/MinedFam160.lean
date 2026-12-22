import DTBRCore
namespace MinedFam160
open DTBRCore
def tAdd (a b : Int) : Int := max a b
def tMul (a b : Int) : Int := a + b
def tMat2Mul (a b c d e f g h : Int) : Int × Int × Int × Int :=
  (tAdd (tMul a e) (tMul b g), tAdd (tMul a f) (tMul b h),
   tAdd (tMul c e) (tMul d g), tAdd (tMul c f) (tMul d h))
theorem t1_add_comm (a b : Int) : tAdd a b = tAdd b a := by unfold tAdd; omega
theorem t2_add_assoc (a b c : Int) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by unfold tAdd; omega
theorem t3_add_idem (a : Int) : tAdd a a = a := by unfold tAdd; omega
theorem t4_mul_comm (a b : Int) : tMul a b = tMul b a := by unfold tMul; omega
theorem t5_mul_assoc (a b c : Int) : tMul (tMul a b) c = tMul a (tMul b c) := by unfold tMul; omega
theorem t6_mul_id (a : Int) : tMul a 0 = a := by unfold tMul; omega
theorem t7_distrib_left (a b c : Int) : tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c) := by unfold tMul tAdd; omega
theorem t8_distrib_right (a b c : Int) : tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) := by unfold tMul tAdd; omega
theorem t9_cycle_witness : tAdd (tMul 10 1) (tMul 1 10) = 11 := by decide
def sStratum : VerifiedStratum where
  name := "MinedFam160_TropicalPos"
  α := Int
  op := fun x => tAdd x 10
  inv := fun x => 0 ≤ x
  preserves := fun _ hx => by unfold tAdd; omega
  negWitness := -10
  negBreaks := by decide
end MinedFam160
