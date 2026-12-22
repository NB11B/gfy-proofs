import DTBRCore
namespace MSC81_PauliClifford

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mMul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def sigI : M2 := ⟨1, 0, 0, 1⟩
def sigX : M2 := ⟨0, 1, 1, 0⟩
def sigZ : M2 := ⟨1, 0, 0, -1⟩

theorem pauli_x_sq_id : mMul sigX sigX = sigI := by decide
theorem pauli_z_sq_id : mMul sigZ sigZ = sigI := by decide
theorem pauli_xz_anticommute : mAdd (mMul sigX sigZ) (mMul sigZ sigX) = ⟨0, 0, 0, 0⟩ := by decide

end MSC81_PauliClifford
