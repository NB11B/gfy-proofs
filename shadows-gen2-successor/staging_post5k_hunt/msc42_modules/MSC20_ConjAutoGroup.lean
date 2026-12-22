import DTBRCore
namespace MSC20_ConjAutoGroup
theorem conj_preserves_involution (g gi s : Int → Int)
    (h1 : ∀ x, g (gi x) = x) (h2 : ∀ x, gi (g x) = x)
    (hs : ∀ x, s (s x) = x) (x : Int) :
    (g (s (gi (g (s (gi x)))))) = x := by
  rw [h2, hs, h1]
end MSC20_ConjAutoGroup
