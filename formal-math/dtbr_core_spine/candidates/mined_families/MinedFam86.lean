import DTBRCore
namespace MinedFam86
open DTBRCore

theorem vieta2_root1 (r1 r2 : Int) : (r1 - r1) * (r1 - r2) = 0 := by grind
theorem vieta2_root2 (r1 r2 : Int) : (r2 - r1) * (r2 - r2) = 0 := by grind
theorem vieta2_expand (r1 r2 x : Int) :
    (x - r1) * (x - r2) = x * x - (r1 + r2) * x + r1 * r2 := by grind
theorem vieta2_disc (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) - 4 * (r1 * r2) = (r1 - r2) * (r1 - r2) := by grind
theorem vieta3_expand (r1 r2 r3 x : Int) :
    (x - r1) * (x - r2) * (x - r3) =
    x * x * x - (r1 + r2 + r3) * x * x + (r1 * r2 + r2 * r3 + r3 * r1) * x - r1 * r2 * r3 := by grind
theorem vieta3_sum_roots (r1 r2 r3 : Int) :
    let e1 := r1 + r2 + r3
    let e2 := r1 * r2 + r2 * r3 + r3 * r1
    e1 * e1 - 2 * e2 = r1 * r1 + r2 * r2 + r3 * r3 := by grind
theorem vieta2_sq_sum (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) - 2 * r1 * r2 = r1 * r1 + r2 * r2 := by grind
theorem vieta2_cube_sum (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) * (r1 + r2) - 3 * r1 * r2 * (r1 + r2) = r1 * r1 * r1 + r2 * r2 * r2 := by grind
theorem vieta2_nonroot_witness : ((0 : Int) - 2) * (0 - 3) ≠ 0 := by decide

def vietaStratum : VerifiedStratum where
  name := "VietaFactorRoot"
  α := Int
  op := fun x => x + 0
  inv := fun x => (x - 2) * (x - 3) = 0
  preserves := fun x hx => by
    have : x + 0 = x := by omega
    rw [this]; exact hx
  negWitness := 4
  negBreaks := by decide

end MinedFam86
