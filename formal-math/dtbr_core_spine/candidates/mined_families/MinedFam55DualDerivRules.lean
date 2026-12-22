import DTBRCore
namespace MinedFam55DualDerivRules
open DTBRCore

structure Dual where
  v : Int
  d : Int
  deriving DecidableEq

def dAdd (x y : Dual) : Dual := ⟨x.v + y.v, x.d + y.d⟩
def dSub (x y : Dual) : Dual := ⟨x.v - y.v, x.d - y.d⟩
def dMul (x y : Dual) : Dual := ⟨x.v * y.v, x.v * y.d + x.d * y.v⟩
def dScale (k : Int) (x : Dual) : Dual := ⟨k * x.v, k * x.d⟩
def dConst (c : Int) : Dual := ⟨c, 0⟩
def dVar (x : Int) : Dual := ⟨x, 1⟩
def dPow : Dual → Nat → Dual
  | _, 0 => ⟨1, 0⟩
  | x, n + 1 => dMul (dPow x n) x

theorem d_add_rule (x y : Dual) : (dAdd x y).d = x.d + y.d := rfl

theorem d_sub_rule (x y : Dual) : (dSub x y).d = x.d - y.d := rfl

theorem d_leibniz_rule (x y : Dual) : (dMul x y).d = x.v * y.d + x.d * y.v := rfl

theorem d_scale_rule (k : Int) (x : Dual) : (dScale k x).d = k * x.d := rfl

theorem d_const_zero_deriv (c : Int) : (dConst c).d = 0 := rfl

theorem d_mul_comm (x y : Dual) : dMul x y = dMul y x := by
  cases x; cases y; unfold dMul; simp only [Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_mul_assoc (x y z : Dual) : dMul (dMul x y) z = dMul x (dMul y z) := by
  cases x; cases y; cases z; unfold dMul; simp only [Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_sq_rule (x : Int) : dPow (dVar x) 2 = ⟨x * x, 2 * x⟩ := by
  simp only [dPow, dMul, dVar, Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_cube_rule (x : Int) : dPow (dVar x) 3 = ⟨x * x * x, 3 * x * x⟩ := by
  simp only [dPow, dMul, dVar, Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_chain_linear_rule (m b n c : Int) (x : Int) :
    (dAdd (dScale m (dAdd (dScale n (dVar x)) (dConst c))) (dConst b)).d = m * n := by
  unfold dAdd dScale dVar dConst; grind

end MinedFam55DualDerivRules
