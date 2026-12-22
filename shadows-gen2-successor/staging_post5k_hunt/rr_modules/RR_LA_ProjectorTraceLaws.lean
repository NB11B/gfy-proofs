import DTBRCore
namespace RR_LA_ProjectorTraceLaws

structure M2I where
  a : Int
  b : Int
  c : Int
  d : Int

def tr2 (m : M2I) : Int := m.a + m.d
def det2 (m : M2I) : Int := m.a * m.d - m.b * m.c
def mul2 (x y : M2I) : M2I :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

theorem tr2_cyclic (x y : M2I) : tr2 (mul2 x y) = tr2 (mul2 y x) := by
  unfold tr2 mul2; dsimp only; grind

theorem det2_mul (x y : M2I) : det2 (mul2 x y) = det2 x * det2 y := by
  unfold det2 mul2; dsimp only; grind

theorem tr2_scale (k : Int) (m : M2I) :
    tr2 ⟨k * m.a, k * m.b, k * m.c, k * m.d⟩ = k * tr2 m := by
  unfold tr2; dsimp only; grind

theorem det2_transpose (m : M2I) : det2 ⟨m.a, m.c, m.b, m.d⟩ = det2 m := by
  unfold det2; dsimp only; grind

end RR_LA_ProjectorTraceLaws
