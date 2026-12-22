import DTBRCore
namespace MinedFam113
open DTBRCore

-- Monic quadratic resultant: Res((x-r1)(x-r2), (x-s1)(x-s2)) = prod (r_i - s_j)
def res2Roots (r1 r2 s1 s2 : Int) : Int :=
  (r1 - s1) * (r1 - s2) * (r2 - s1) * (r2 - s2)

theorem res2_zero_if_r1_eq_s1 (r1 r2 s2 : Int) : res2Roots r1 r2 r1 s2 = 0 := by
  unfold res2Roots; grind
theorem res2_zero_if_r1_eq_s2 (r1 r2 s1 : Int) : res2Roots r1 r2 s1 r1 = 0 := by
  unfold res2Roots; grind
theorem res2_zero_if_r2_eq_s1 (r1 r2 s2 : Int) : res2Roots r1 r2 r2 s2 = 0 := by
  unfold res2Roots; grind
theorem res2_zero_if_r2_eq_s2 (r1 r2 s1 : Int) : res2Roots r1 r2 s1 r2 = 0 := by
  unfold res2Roots; grind
theorem res2_symm (r1 r2 s1 s2 : Int) : res2Roots r1 r2 s1 s2 = res2Roots s1 s2 r1 r2 := by
  unfold res2Roots; grind
theorem res2_swap_r (r1 r2 s1 s2 : Int) : res2Roots r1 r2 s1 s2 = res2Roots r2 r1 s1 s2 := by
  unfold res2Roots; grind
theorem res2_disjoint_nonzero : res2Roots 0 1 2 3 ≠ 0 := by decide
theorem res2_shared_witness : res2Roots 1 2 2 5 = 0 := by decide
theorem res2_linear_sylvester (a b c d : Int) :
    a * d - b * c = 0 → ∀ x : Int, a * (b * x) = b * (a * x) := by
  intro _ x; grind

def resultantStratum : VerifiedStratum where
  name := "ResultantZeroShared"
  α := Int
  op := id
  inv := fun x => res2Roots 1 x 2 5 = 0
  preserves := fun _ hx => hx
  negWitness := 3
  negBreaks := by decide

end MinedFam113
