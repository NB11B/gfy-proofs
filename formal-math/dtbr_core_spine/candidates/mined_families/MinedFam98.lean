import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam98
open DTBRCore MinedFam7LinearAlgebra

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

theorem hadamard_2x2 (a b c d : Int) :
    (a*d - b*c) * (a*d - b*c) ≤ (a*a + c*c) * (b*b + d*d) := by
  have h := sq_nn (a*b + c*d)
  have heq : (a*a + c*c) * (b*b + d*d) - (a*d - b*c) * (a*d - b*c) = (a*b + c*d)*(a*b + c*d) := by grind
  omega

theorem hadamard_2x2_tight_orth :
    (1*1 - (-1)*1) * (1*1 - (-1)*1) = (1*1 + 1*1) * ((-1)*(-1) + 1*1) := by decide
theorem hadamard_2x2_strict :
    (1*1 - 1*0) * (1*1 - 1*0) < (1*1 + 0*0) * (1*1 + 1*1) := by decide
theorem hadamard_2x2_id :
    (1*1 - 0*0) * (1*1 - 0*0) = (1*1 + 0*0) * (0*0 + 1*1) := by decide
theorem hadamard_3x3_diag (d1 d2 d3 : Int) :
    (d1*d2*d3) * (d1*d2*d3) = (d1*d1) * (d2*d2) * (d3*d3) := by grind
theorem hadamard_3x3_witness_1 : (1 : Int) * 1 ≤ 2 * 2 * 1 := by decide
theorem hadamard_3x3_witness_2 : (4 : Int) * 4 ≤ 4 * 4 * 4 := by decide
theorem hadamard_3x3_walsh_eq : (4 : Int) * 4 = 4 * 4 := by decide
theorem hadamard_reverse_fails : ¬ ((1*1 + 0*0) * (1*1 + 1*1) ≤ (1*1 - 1*0) * (1*1 - 1*0)) := by decide

def hadamardStratum : VerifiedStratum where
  name := "Hadamard2x2Bound"
  α := M2
  op := id
  inv := fun m => det2 m * det2 m ≤ (m.a*m.a + m.c*m.c) * (m.b*m.b + m.d*m.d) ∧ 0 < det2 m
  preserves := fun _ hm => hm
  negWitness := ⟨0, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam98
