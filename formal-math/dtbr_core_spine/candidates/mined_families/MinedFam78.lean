import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam78
open DTBRCore MinedFam7LinearAlgebra

structure QForm where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def disc (q : QForm) : Int := q.b * q.b - 4 * q.a * q.c
def actQF (m : M2) (q : QForm) : QForm :=
  ⟨q.a * m.a * m.a + q.b * m.a * m.c + q.c * m.c * m.c,
   2 * q.a * m.a * m.b + q.b * (m.a * m.d + m.b * m.c) + 2 * q.c * m.c * m.d,
   q.a * m.b * m.b + q.b * m.b * m.d + q.c * m.d * m.d⟩

theorem disc_act_mul (m : M2) (q : QForm) :
    disc (actQF m q) = det2 m * det2 m * disc q := by
  cases m; cases q; unfold disc actQF det2; grind

theorem disc_sl2z_invariant (m : M2) (q : QForm) (h : det2 m = 1) :
    disc (actQF m q) = disc q := by
  rw [disc_act_mul, h]; grind

theorem disc_id_act (q : QForm) : actQF ⟨1, 0, 0, 1⟩ q = q := by
  cases q; unfold actQF; simp only [QForm.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

theorem disc_sum_sq : disc ⟨1, 0, 1⟩ = -4 := by decide
theorem disc_eisen : disc ⟨1, 1, 1⟩ = -3 := by decide
theorem disc_pell2 : disc ⟨1, 0, -2⟩ = 8 := by decide
theorem disc_shear_preserves_sum_sq : disc (actQF ⟨1, 1, 0, 1⟩ ⟨1, 0, 1⟩) = -4 := by decide
theorem disc_scale2_quadruples : disc (actQF ⟨2, 0, 0, 1⟩ ⟨1, 0, 1⟩) = -16 := by decide
theorem disc_swap_preserves : disc (actQF ⟨0, -1, 1, 0⟩ ⟨1, 0, 1⟩) = -4 := by decide

def quadFormStratum : VerifiedStratum where
  name := "QuadraticDiscInvariant"
  α := QForm
  op := actQF ⟨1, 1, 0, 1⟩
  inv := fun q => disc q = -4
  preserves := fun q hq => by rw [disc_sl2z_invariant ⟨1, 1, 0, 1⟩ q (by decide)]; exact hq
  negWitness := ⟨1, 1, 1⟩
  negBreaks := by decide

end MinedFam78
