import DTBRCore
namespace MSC17_LieJacobi2x2

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mSub (x y : M2) : M2 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def mMul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def lieB (x y : M2) : M2 := mSub (mMul x y) (mMul y x)

theorem lie_antisymm (x y : M2) : mAdd (lieB x y) (lieB y x) = ⟨0, 0, 0, 0⟩ := by
  cases x; cases y; simp only [lieB, mAdd, mSub, mMul, M2.mk.injEq]; grind

theorem lie_jacobi (x y z : M2) :
    mAdd (mAdd (lieB x (lieB y z)) (lieB y (lieB z x))) (lieB z (lieB x y)) = ⟨0, 0, 0, 0⟩ := by
  cases x; cases y; cases z; simp only [lieB, mAdd, mSub, mMul, M2.mk.injEq]; grind

end MSC17_LieJacobi2x2
