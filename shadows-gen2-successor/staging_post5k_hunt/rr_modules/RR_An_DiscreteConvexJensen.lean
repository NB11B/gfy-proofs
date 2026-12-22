import DTBRCore
namespace RR_An_DiscreteConvexJensen

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hm := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

theorem quad_strict_midpoint_gap (x y : Int) (hne : x ≠ y) :
    (x + y) * (x + y) < 2 * (x * x + y * y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hnz : (x - y) * (x - y) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> exact hne (by omega)
  have he : 2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by grind
  omega

theorem lipschitz_comp (f g : Int → Int) (Lf Lg : Int) (hLf : 0 ≤ Lf)
    (hf : ∀ x y, (f x - f y) * (f x - f y) ≤ Lf * (x - y) * (x - y))
    (hg : ∀ x y, (g x - g y) * (g x - g y) ≤ Lg * (x - y) * (x - y))
    (x y : Int) :
    (f (g x) - f (g y)) * (f (g x) - f (g y)) ≤ (Lf * Lg) * (x - y) * (x - y) := by
  have h1 := hf (g x) (g y)
  have h2 := hg x y
  have hm : Lf * ((g x - g y) * (g x - g y)) ≤ Lf * (Lg * (x - y) * (x - y)) :=
    Int.mul_le_mul_of_nonneg_left h2 hLf
  have he1 : Lf * (g x - g y) * (g x - g y) = Lf * ((g x - g y) * (g x - g y)) := by grind
  have he2 : (Lf * Lg) * (x - y) * (x - y) = Lf * (Lg * (x - y) * (x - y)) := by grind
  omega

def teleDiff : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + teleDiff (b :: rest)

theorem teleDiff_eq_last_sub_first (a : Int) (rest : List Int) :
    teleDiff (a :: rest) = (a :: rest).getLast! - a := by
  induction rest generalizing a with
  | nil => simp [teleDiff]
  | cons b rs ih =>
    simp only [teleDiff, ih b]
    have hgl : (a :: b :: rs).getLast! = (b :: rs).getLast! := rfl
    omega

end RR_An_DiscreteConvexJensen
