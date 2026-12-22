import DTBRCore
namespace MSC49_DiscreteEulerLagrange
def dirichlet (a x b : Int) : Int := (x - a) * (x - a) + (b - x) * (b - x)
theorem midpoint_minimizes_dirichlet (a b x : Int) :
    2 * dirichlet a x b ≥ (b - a) * (b - a) := by
  unfold dirichlet
  have h : 0 ≤ (2 * x - (a + b)) * (2 * x - (a + b)) := by
    by_cases hn : 0 ≤ 2 * x - (a + b)
    · exact Int.mul_nonneg hn hn
    · have hp : 0 ≤ -(2 * x - (a + b)) := by omega
      have hm := Int.mul_nonneg hp hp
      rwa [Int.neg_mul_neg] at hm
  have he : 2 * ((x - a) * (x - a) + (b - x) * (b - x)) - (b - a) * (b - a) =
      (2 * x - (a + b)) * (2 * x - (a + b)) := by grind
  omega
end MSC49_DiscreteEulerLagrange
