import DTBRCore
namespace MinedFam85
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

theorem jensen_sq_midpoint (x y : Int) :
    (x + y) * (x + y) ≤ 2 * (x * x + y * y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nn (x - y)
  have heq : 2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by grind
  omega

theorem jensen_sq_weighted (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x + b * y) * (a * x + b * y) ≤ (a + b) * (a * x * x + b * y * y) := by
  have h : 0 ≤ a * b * ((x - y) * (x - y)) :=
    Int.mul_nonneg (Int.mul_nonneg ha hb) (sq_nn (x - y))
  have heq : (a + b) * (a * x * x + b * y * y) - (a * x + b * y) * (a * x + b * y) =
             a * b * ((x - y) * (x - y)) := by grind
  omega

theorem jensen_sq_3pt (x y z : Int) :
    (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := sq_nn (x - y)
  have h2 := sq_nn (y - z)
  have h3 := sq_nn (z - x)
  have heq : 3 * (x * x + y * y + z * z) - (x + y + z) * (x + y + z) =
             (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by grind
  omega

theorem am_gm_2 (x y : Int) : 4 * x * y ≤ (x + y) * (x + y) := by
  have h := sq_nn (x - y)
  have heq : (x + y) * (x + y) - 4 * x * y = (x - y) * (x - y) := by grind
  omega

theorem cauchy_schwarz_2 (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h := sq_nn (a * d - b * c)
  have heq : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
             (a * d - b * c) * (a * d - b * c) := by grind
  omega

theorem sq_convex_neg_weight_fails :
    ¬ ((1 * 0 + (-1) * 2) * (1 * 0 + (-1) * 2) ≤ (1 + (-1)) * (1 * 0 * 0 + (-1) * 2 * 2)) := by
  decide

theorem jensen_midpoint_eq_at_diag (x : Int) :
    (x + x) * (x + x) = 2 * (x * x + x * x) := by grind

theorem cs2_eq_at_parallel (k a b : Int) :
    (a * (k * a) + b * (k * b)) * (a * (k * a) + b * (k * b)) =
    (a * a + b * b) * ((k * a) * (k * a) + (k * b) * (k * b)) := by grind

theorem jensen_sq_weighted_ref (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x + b * y) * (a * x + b * y) ≤ (a + b) * (a * x * x + b * y * y) :=
  jensen_sq_weighted a b x y ha hb

def convexStratum : VerifiedStratum where
  name := "JensenNonnegWeight"
  α := Int
  op := fun a => a + 1
  inv := fun a => 0 ≤ a
  preserves := fun _ ha => by omega
  negWitness := -1
  negBreaks := by decide

end MinedFam85
