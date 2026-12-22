import DTBRCore
namespace MinedFam73
open DTBRCore

structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq

def id3 : M3 := ⟨1,0,0, 0,1,0, 0,0,1⟩
def tr3 (m : M3) : Int := m.a11 + m.a22 + m.a33
def transpose3 (m : M3) : M3 :=
  ⟨m.a11, m.a21, m.a31, m.a12, m.a22, m.a32, m.a13, m.a23, m.a33⟩
def det3 (m : M3) : Int :=
  m.a11 * (m.a22 * m.a33 - m.a23 * m.a32) -
  m.a12 * (m.a21 * m.a33 - m.a23 * m.a31) +
  m.a13 * (m.a21 * m.a32 - m.a22 * m.a31)
def mul3 (x y : M3) : M3 :=
  ⟨x.a11*y.a11 + x.a12*y.a21 + x.a13*y.a31,
   x.a11*y.a12 + x.a12*y.a22 + x.a13*y.a32,
   x.a11*y.a13 + x.a12*y.a23 + x.a13*y.a33,
   x.a21*y.a11 + x.a22*y.a21 + x.a23*y.a31,
   x.a21*y.a12 + x.a22*y.a22 + x.a23*y.a32,
   x.a21*y.a13 + x.a22*y.a23 + x.a23*y.a33,
   x.a31*y.a11 + x.a32*y.a21 + x.a33*y.a31,
   x.a31*y.a12 + x.a32*y.a22 + x.a33*y.a32,
   x.a31*y.a13 + x.a32*y.a23 + x.a33*y.a33⟩
def cycShift3 (m : M3) : M3 :=
  ⟨m.a22, m.a23, m.a21, m.a32, m.a33, m.a31, m.a12, m.a13, m.a11⟩

theorem tr3_id : tr3 id3 = 3 := by decide
theorem det3_id : det3 id3 = 1 := by decide
theorem transpose3_invol (m : M3) : transpose3 (transpose3 m) = m := by cases m; rfl
theorem tr3_transpose (m : M3) : tr3 (transpose3 m) = tr3 m := by cases m; rfl
theorem det3_transpose (m : M3) : det3 (transpose3 m) = det3 m := by cases m; unfold det3 transpose3; grind
theorem tr3_mul_comm (x y : M3) : tr3 (mul3 x y) = tr3 (mul3 y x) := by cases x; cases y; unfold tr3 mul3; grind
theorem tr3_cyc_shift (m : M3) : tr3 (cycShift3 m) = tr3 m := by cases m; unfold tr3 cycShift3; dsimp only; omega
theorem det3_cyc_shift (m : M3) : det3 (cycShift3 m) = det3 m := by cases m; unfold det3 cycShift3; grind
theorem mul3_noncomm_witness :
    mul3 ⟨0,1,0, 0,0,0, 0,0,0⟩ ⟨0,0,0, 0,0,1, 0,0,0⟩ ≠
    mul3 ⟨0,0,0, 0,0,1, 0,0,0⟩ ⟨0,1,0, 0,0,0, 0,0,0⟩ := by decide

def mat3Stratum : VerifiedStratum where
  name := "Mat3UnimodularTranspose"
  α := M3
  op := transpose3
  inv := fun m => det3 m = 1
  preserves := fun m hm => by rw [det3_transpose]; exact hm
  negWitness := ⟨2,0,0, 0,1,0, 0,0,1⟩
  negBreaks := by decide

end MinedFam73
