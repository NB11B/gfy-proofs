import DTBRCore
namespace MinedFam52EisensteinUniversal
open DTBRCore

structure Eisen where
  a : Int
  b : Int
  deriving DecidableEq

def eOne : Eisen := ⟨1, 0⟩
def eAdd (x y : Eisen) : Eisen := ⟨x.a + y.a, x.b + y.b⟩
def eMul (x y : Eisen) : Eisen := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eConj (x : Eisen) : Eisen := ⟨x.a - x.b, -x.b⟩
def eNorm (x : Eisen) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem e_mul_comm (x y : Eisen) : eMul x y = eMul y x := by
  cases x; cases y; unfold eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_mul_assoc (x y z : Eisen) : eMul (eMul x y) z = eMul x (eMul y z) := by
  cases x; cases y; cases z; unfold eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_mul_one (x : Eisen) : eMul x eOne = x := by
  cases x; unfold eMul eOne; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_one_mul (x : Eisen) : eMul eOne x = x := by
  cases x; unfold eMul eOne; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_add_comm (x y : Eisen) : eAdd x y = eAdd y x := by
  cases x; cases y; unfold eAdd; simp only [Eisen.mk.injEq]; exact ⟨by omega, by omega⟩

theorem e_conj_invol (x : Eisen) : eConj (eConj x) = x := by
  cases x; unfold eConj; simp only [Eisen.mk.injEq]; exact ⟨by omega, by omega⟩

theorem e_conj_mul (x y : Eisen) : eConj (eMul x y) = eMul (eConj x) (eConj y) := by
  cases x; cases y; unfold eConj eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_norm_conj (x : Eisen) : eNorm (eConj x) = eNorm x := by
  cases x; unfold eNorm eConj; grind

theorem e_norm_mul (a b c d : Int) : eNorm (eMul ⟨a, b⟩ ⟨c, d⟩) = eNorm ⟨a, b⟩ * eNorm ⟨c, d⟩ := by
  unfold eNorm eMul; grind

theorem e_mul_add_distrib (x y z : Eisen) : eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) := by
  cases x; cases y; cases z; unfold eMul eAdd; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

end MinedFam52EisensteinUniversal
