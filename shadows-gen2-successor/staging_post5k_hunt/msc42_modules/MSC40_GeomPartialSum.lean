import DTBRCore
namespace MSC40_GeomPartialSum
def gSum (r : Int) : Nat → Int
  | 0 => 0
  | n + 1 => gSum r n + r ^ n
theorem geom_partial_sum (r : Int) (n : Nat) :
    (1 - r) * gSum r n = 1 - r ^ n := by
  induction n with
  | zero => simp [gSum]
  | succ k ih =>
    simp only [gSum, Int.mul_add, ih, Int.pow_succ]; grind
end MSC40_GeomPartialSum
