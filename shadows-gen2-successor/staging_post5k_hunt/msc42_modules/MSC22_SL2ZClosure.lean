import DTBRCore
namespace MSC22_SL2ZClosure
structure S2 where
  a : Int
  b : Int
  c : Int
  d : Int
def det (m : S2) : Int := m.a * m.d - m.b * m.c
def mul (x y : S2) : S2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
theorem sl2_mul_closed (x y : S2) (hx : det x = 1) (hy : det y = 1) :
    det (mul x y) = 1 := by
  unfold det mul at *; dsimp only at *
  have h : (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) -
      (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c) =
      (x.a * x.d - x.b * x.c) * (y.a * y.d - y.b * y.c) := by grind
  rw [h, hx, hy]; decide
end MSC22_SL2ZClosure
