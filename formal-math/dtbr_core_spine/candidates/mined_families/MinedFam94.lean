import DTBRCore
namespace MinedFam94
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

theorem lagrange_2d (a1 a2 b1 b2 : Int) :
    (a1*a1 + a2*a2) * (b1*b1 + b2*b2) - (a1*b1 + a2*b2) * (a1*b1 + a2*b2) =
    (a1*b2 - a2*b1) * (a1*b2 - a2*b1) := by grind

theorem lagrange_3d (a1 a2 a3 b1 b2 b3 : Int) :
    (a1*a1 + a2*a2 + a3*a3) * (b1*b1 + b2*b2 + b3*b3) -
    (a1*b1 + a2*b2 + a3*b3) * (a1*b1 + a2*b2 + a3*b3) =
    (a1*b2 - a2*b1)*(a1*b2 - a2*b1) +
    (a1*b3 - a3*b1)*(a1*b3 - a3*b1) +
    (a2*b3 - a3*b2)*(a2*b3 - a3*b2) := by grind

theorem cs_3d (a1 a2 a3 b1 b2 b3 : Int) :
    (a1*b1 + a2*b2 + a3*b3) * (a1*b1 + a2*b2 + a3*b3) ≤
    (a1*a1 + a2*a2 + a3*a3) * (b1*b1 + b2*b2 + b3*b3) := by
  have h := lagrange_3d a1 a2 a3 b1 b2 b3
  have p1 := sq_nn (a1*b2 - a2*b1)
  have p2 := sq_nn (a1*b3 - a3*b1)
  have p3 := sq_nn (a2*b3 - a3*b2)
  omega

theorem lagrange_4d_eq_gap (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0*a0+a1*a1+a2*a2+a3*a3)*(b0*b0+b1*b1+b2*b2+b3*b3) -
    (a0*b0+a1*b1+a2*b2+a3*b3)*(a0*b0+a1*b1+a2*b2+a3*b3) =
    (a0*b1-a1*b0)*(a0*b1-a1*b0) + (a0*b2-a2*b0)*(a0*b2-a2*b0) +
    (a0*b3-a3*b0)*(a0*b3-a3*b0) + (a1*b2-a2*b1)*(a1*b2-a2*b1) +
    (a1*b3-a3*b1)*(a1*b3-a3*b1) + (a2*b3-a3*b2)*(a2*b3-a3*b2) := by grind

theorem cs_4d_dtbr4 (x y : DTBR4) :
    (x.w0*y.w0+x.w1*y.w1+x.w2*y.w2+x.w3*y.w3)*(x.w0*y.w0+x.w1*y.w1+x.w2*y.w2+x.w3*y.w3) ≤
    (x.w0*x.w0+x.w1*x.w1+x.w2*x.w2+x.w3*x.w3)*(y.w0*y.w0+y.w1*y.w1+y.w2*y.w2+y.w3*y.w3) := by
  cases x with | mk a0 a1 a2 a3 =>
    cases y with | mk b0 b1 b2 b3 =>
      dsimp only
      have h := lagrange_4d_eq_gap a0 a1 a2 a3 b0 b1 b2 b3
      have p1 := sq_nn (a0*b1-a1*b0)
      have p2 := sq_nn (a0*b2-a2*b0)
      have p3 := sq_nn (a0*b3-a3*b0)
      have p4 := sq_nn (a1*b2-a2*b1)
      have p5 := sq_nn (a1*b3-a3*b1)
      have p6 := sq_nn (a2*b3-a3*b2)
      omega

theorem lagrange_noncollinear_strict :
    (1*0 + 0*1) * (1*0 + 0*1) < (1*1 + 0*0) * (0*0 + 1*1) := by decide

theorem lagrange_2d_collinear_eq (k a1 a2 : Int) :
    (a1*a1 + a2*a2) * ((k*a1)*(k*a1) + (k*a2)*(k*a2)) =
    (a1*(k*a1) + a2*(k*a2)) * (a1*(k*a1) + a2*(k*a2)) := by grind

theorem lagrange_3d_orth_witness :
    (1*0 + 0*1 + 0*0) * (1*0 + 0*1 + 0*0) = 0 := by decide

theorem lagrange_2d_nonneg (a1 a2 b1 b2 : Int) :
    0 ≤ (a1*b2 - a2*b1) * (a1*b2 - a2*b1) := sq_nn _

def lagrangeStratum : VerifiedStratum where
  name := "LagrangeNonnegGap"
  α := Int
  op := fun x => x + 1
  inv := fun x => 0 ≤ x * x ∧ 0 ≤ x
  preserves := fun _ hx => ⟨sq_nn _, by omega⟩
  negWitness := -2
  negBreaks := by decide

end MinedFam94
