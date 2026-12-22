import DTBRCore
namespace MSC16_RingHomPow
def iPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * iPow x n
theorem ring_hom_preserves_pow (f : Int → Int) (h1 : f 1 = 1)
    (hmul : ∀ a b, f (a * b) = f a * f b) (x : Int) (n : Nat) :
    f (iPow x n) = iPow (f x) n := by
  induction n with
  | zero => exact h1
  | succ k ih => simp only [iPow, hmul, ih]
end MSC16_RingHomPow
