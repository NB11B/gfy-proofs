import DTBRCore
namespace MinedFam111
open DTBRCore

def evalQ (a b c x : Int) : Int := a * x * x + b * x + c
def evalL (a b x : Int) : Int := a * x + b

theorem rem_linear (a b r x : Int) : evalL a b x = a * (x - r) + evalL a b r := by
  unfold evalL; grind
theorem rem_quad (a b c r x : Int) :
    evalQ a b c x = (a * x + (a * r + b)) * (x - r) + evalQ a b c r := by
  unfold evalQ; grind
theorem rem_quad_factor_root (a b c r : Int) (h : evalQ a b c r = 0) (x : Int) :
    evalQ a b c x = (a * x + (a * r + b)) * (x - r) := by
  rw [rem_quad a b c r x, h]; omega
theorem rem_quad_witness_1 : evalQ 1 (-5) 6 2 = 0 := by decide
theorem rem_quad_witness_2 : evalQ 1 (-5) 6 3 = 0 := by decide
theorem rem_quad_witness_3 : evalQ 1 (-5) 6 1 = 2 := by decide
theorem rem_cubic_diff (x r : Int) : x * x * x - r * r * r = (x - r) * (x * x + x * r + r * r) := by grind
theorem rem_sq_diff (x r : Int) : x * x - r * r = (x - r) * (x + r) := by grind
theorem rem_nonmonic_int_fails : ¬ (∃ q : Int, 2 * q = 3) := by
  intro ⟨q, hq⟩; omega

def polyRemStratum : VerifiedStratum where
  name := "PolyMonicFactor"
  α := Int
  op := fun x => x + 0
  inv := fun x => evalQ 1 (-5) 6 x = 0
  preserves := fun x hx => by
    have : x + 0 = x := by omega
    rw [this]; exact hx
  negWitness := 1
  negBreaks := by decide

end MinedFam111
