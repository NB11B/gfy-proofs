import DTBRCore
namespace MSC30_CauchyRiemannDisc
theorem discrete_cr_linear (ar ai x y : Int) :
    let u := fun p q : Int => ar * p - ai * q
    let v := fun p q : Int => ai * p + ar * q
    (u (x + 1) y - u x y = v x (y + 1) - v x y) ∧
    (u x (y + 1) - u x y = -(v (x + 1) y - v x y)) := by
  dsimp only; constructor <;> grind
end MSC30_CauchyRiemannDisc
