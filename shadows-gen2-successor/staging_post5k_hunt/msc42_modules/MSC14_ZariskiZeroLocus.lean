import DTBRCore
namespace MSC14_ZariskiZeroLocus
def zeroLocus (S : List (Int → Int)) (x : Int) : Prop := ∀ p ∈ S, p x = 0
theorem zeroLocus_antitone (S T : List (Int → Int)) (hsub : ∀ p ∈ S, p ∈ T) (x : Int)
    (hx : zeroLocus T x) : zeroLocus S x :=
  fun p hp => hx p (hsub p hp)
end MSC14_ZariskiZeroLocus
