import DTBRCore
namespace RR_Geo_DiscreteMetricDTBR4
open DTBRCore

def absI (z : Int) : Int := if 0 ≤ z then z else -z

def l1 (x y : DTBR4) : Int :=
  absI (x.w0 - y.w0) + absI (x.w1 - y.w1) + absI (x.w2 - y.w2) + absI (x.w3 - y.w3)

theorem absI_nonneg (z : Int) : 0 ≤ absI z := by unfold absI; split <;> omega
theorem absI_symm (a b : Int) : absI (a - b) = absI (b - a) := by unfold absI; split <;> split <;> omega
theorem absI_tri (a b c : Int) : absI (a - c) ≤ absI (a - b) + absI (b - c) := by
  unfold absI; split <;> split <;> split <;> omega

theorem l1_nonneg (x y : DTBR4) : 0 ≤ l1 x y := by
  unfold l1
  have h0 := absI_nonneg (x.w0 - y.w0)
  have h1 := absI_nonneg (x.w1 - y.w1)
  have h2 := absI_nonneg (x.w2 - y.w2)
  have h3 := absI_nonneg (x.w3 - y.w3)
  omega

theorem l1_symm (x y : DTBR4) : l1 x y = l1 y x := by
  unfold l1
  rw [absI_symm x.w0 y.w0, absI_symm x.w1 y.w1, absI_symm x.w2 y.w2, absI_symm x.w3 y.w3]

theorem l1_triangle (x y z : DTBR4) : l1 x z ≤ l1 x y + l1 y z := by
  unfold l1
  have h0 := absI_tri x.w0 y.w0 z.w0
  have h1 := absI_tri x.w1 y.w1 z.w1
  have h2 := absI_tri x.w2 y.w2 z.w2
  have h3 := absI_tri x.w3 y.w3 z.w3
  omega

end RR_Geo_DiscreteMetricDTBR4
