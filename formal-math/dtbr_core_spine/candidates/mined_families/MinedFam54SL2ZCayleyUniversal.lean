import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam54SL2ZCayleyUniversal
open DTBRCore MinedFam7LinearAlgebra

def mOne : M2 := ⟨1, 0, 0, 1⟩
def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def adj2 (m : M2) : M2 := ⟨m.d, -m.b, -m.c, m.a⟩
def chCheck (A : M2) : M2 :=
  let a2 := mul2 A A
  let t := tr2 A
  let d := det2 A
  ⟨a2.a - t * A.a + d, a2.b - t * A.b, a2.c - t * A.c, a2.d - t * A.d + d⟩

theorem m2_mul_assoc (x y z : M2) : mul2 (mul2 x y) z = mul2 x (mul2 y z) := by
  cases x; cases y; cases z; unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_mul_one (x : M2) : mul2 x mOne = x := by
  cases x; unfold mul2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_one_mul (x : M2) : mul2 mOne x = x := by
  cases x; unfold mul2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_det_mul (x y : M2) : det2 (mul2 x y) = det2 x * det2 y := by
  cases x; cases y; unfold det2 mul2; grind

theorem m2_det_scale (k : Int) (x : M2) : det2 (scale2 k x) = k * k * det2 x := by
  cases x; unfold det2 scale2; grind

theorem m2_tr_add (x y : M2) : tr2 (mAdd x y) = tr2 x + tr2 y := by
  cases x; cases y; unfold tr2 mAdd; dsimp only; omega

theorem m2_tr_scale (k : Int) (x : M2) : tr2 (scale2 k x) = k * tr2 x := by
  cases x; unfold tr2 scale2; grind

theorem m2_tr_mul_comm (x y : M2) : tr2 (mul2 x y) = tr2 (mul2 y x) := by
  cases x; cases y; unfold tr2 mul2; grind

theorem m2_cayley_hamilton (a b c d : Int) : chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ := by
  unfold chCheck mul2 tr2 det2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_det_adj_mul (x : M2) : mul2 x (adj2 x) = scale2 (det2 x) mOne := by
  cases x; unfold mul2 adj2 scale2 det2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

end MinedFam54SL2ZCayleyUniversal
