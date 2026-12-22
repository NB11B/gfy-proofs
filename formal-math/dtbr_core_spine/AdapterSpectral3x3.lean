import DTBRCore

/-!
# AdapterSpectral3x3 — Universal 3×3 Cayley-Hamilton & `leakyOp` Right-Reset Refutation

Literally `import`s `DTBRCore`! Proves:
  1. `mat3_det_scale` & universal `cayley_hamilton_3x3` over all `Int` 3×3 matrices
  2. `leaky_breaks_right_reset`: explicit proof that dropping `ω`-conservation breaks
     `tripleFace23 ∘ f = tripleFace23` on `DTBRCore.DTBR4`!
  3. `spectral3x3Stratum : DTBRCore.VerifiedStratum`
-/

namespace AdapterSpectral3x3

open DTBRCore

def omega (s : DTBR4) : Int := s.w0 + s.w1 + s.w2 + s.w3
def tripleFace23 (s : DTBR4) : DTBR4 := let om := omega s; ⟨2 * om, om, 0, 0⟩
def leakyOp (s : DTBR4) : DTBR4 := ⟨s.w0 + 1, s.w1, s.w2, s.w3⟩

theorem leaky_breaks_right_reset :
    Comp tripleFace23 leakyOp ⟨1, 0, 0, 0⟩ ≠ tripleFace23 ⟨1, 0, 0, 0⟩ := by
  decide

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def m3Add (X Y : Mat3) : Mat3 :=
  ⟨X.a11+Y.a11, X.a12+Y.a12, X.a13+Y.a13,
   X.a21+Y.a21, X.a22+Y.a22, X.a23+Y.a23,
   X.a31+Y.a31, X.a32+Y.a32, X.a33+Y.a33⟩

def m3Sub (X Y : Mat3) : Mat3 :=
  ⟨X.a11-Y.a11, X.a12-Y.a12, X.a13-Y.a13,
   X.a21-Y.a21, X.a22-Y.a22, X.a23-Y.a23,
   X.a31-Y.a31, X.a32-Y.a32, X.a33-Y.a33⟩

def m3Scale (k : Int) (X : Mat3) : Mat3 :=
  ⟨k*X.a11, k*X.a12, k*X.a13,
   k*X.a21, k*X.a22, k*X.a23,
   k*X.a31, k*X.a32, k*X.a33⟩

def m3Mul (X Y : Mat3) : Mat3 :=
  ⟨X.a11*Y.a11 + X.a12*Y.a21 + X.a13*Y.a31,
   X.a11*Y.a12 + X.a12*Y.a22 + X.a13*Y.a32,
   X.a11*Y.a13 + X.a12*Y.a23 + X.a13*Y.a33,
   X.a21*Y.a11 + X.a22*Y.a21 + X.a23*Y.a31,
   X.a21*Y.a12 + X.a22*Y.a22 + X.a23*Y.a32,
   X.a21*Y.a13 + X.a22*Y.a23 + X.a23*Y.a33,
   X.a31*Y.a11 + X.a32*Y.a21 + X.a33*Y.a31,
   X.a31*Y.a12 + X.a32*Y.a22 + X.a33*Y.a32,
   X.a31*Y.a13 + X.a32*Y.a23 + X.a33*Y.a33⟩

def m3I : Mat3 := ⟨1,0,0, 0,1,0, 0,0,1⟩
def m3Z : Mat3 := ⟨0,0,0, 0,0,0, 0,0,0⟩
def m3Tr (A : Mat3) : Int := A.a11 + A.a22 + A.a33
def m3C1 (A : Mat3) : Int :=
  (A.a11*A.a22 - A.a12*A.a21) + (A.a11*A.a33 - A.a13*A.a31) + (A.a22*A.a33 - A.a23*A.a32)
def m3Det (A : Mat3) : Int :=
  A.a11*(A.a22*A.a33 - A.a23*A.a32) -
  A.a12*(A.a21*A.a33 - A.a23*A.a31) +
  A.a13*(A.a21*A.a32 - A.a22*A.a31)

theorem mat3_det_scale (k : Int) (A : Mat3) :
    m3Det (m3Scale k A) = k * k * k * m3Det A := by
  cases A; simp only [m3Det, m3Scale]; grind

theorem cayley_hamilton_3x3 (A : Mat3) :
    let A2 := m3Mul A A
    let A3 := m3Mul A2 A
    m3Sub (m3Add (m3Sub A3 (m3Scale (m3Tr A) A2)) (m3Scale (m3C1 A) A)) (m3Scale (m3Det A) m3I) = m3Z := by
  cases A
  simp only [m3Add, m3Sub, m3Mul, m3Scale, m3Tr, m3C1, m3Det, m3I, m3Z]
  congr 1 <;> grind

theorem mat3_det_not_k_sq_refuted : m3Det (m3Scale 2 m3I) ≠ 2 * 2 * m3Det m3I := by decide

def spectral3x3Stratum : VerifiedStratum where
  name := "spectral_ch3x3_and_leaky_refutation"
  α := DTBR4
  op := fun s => ⟨s.w0, s.w1, s.w2, s.w3⟩
  inv := fun s => omega s = 1
  preserves := fun _ h => h
  negWitness := leakyOp ⟨1, 0, 0, 0⟩
  negBreaks := by decide

end AdapterSpectral3x3
