import DTBRCore
namespace MinedFam143
open DTBRCore
private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'
def specTrace : Nat := 5 * 4
def specEdges : Nat := 10
def specQuad (x y : Int) : Int := (x - y) * (x - y)
theorem t1_trace_eq : specTrace = 20 := by decide
theorem t2_handshake : specEdges * 2 = 20 := by decide
theorem t3_quad_psd (x y : Int) : 0 ≤ specQuad x y := sq_nn (x - y)
theorem t4_const_kernel (c : Int) : specQuad c c = 0 := by unfold specQuad; grind
theorem t5_shift_inv (s x y : Int) : specQuad (x + s) (y + s) = specQuad x y := by unfold specQuad; grind
theorem t6_rayleigh_ub (x y : Int) : specQuad x y ≤ 2 * (x * x + y * y) := by
  have h := sq_nn (x + y)
  have heq : 2 * (x * x + y * y) - (x - y) * (x - y) = (x + y) * (x + y) := by grind
  unfold specQuad; omega
theorem t7_symm (x y : Int) : specQuad x y = specQuad y x := by unfold specQuad; grind
theorem t8_scale (c x y : Int) : specQuad (c * x) (c * y) = c * c * specQuad x y := by unfold specQuad; grind
theorem t9_neg_quad_fails : ¬ (specQuad 1 0 < 0) := by decide
def sStratum : VerifiedStratum where
  name := "MinedFam143_SpectralPSD"
  α := Int
  op := fun x => x + 1
  inv := fun x => 0 ≤ specQuad x 0 ∧ 0 ≤ x
  preserves := fun _ hx => ⟨sq_nn _, by omega⟩
  negWitness := -1
  negBreaks := by decide
end MinedFam143
