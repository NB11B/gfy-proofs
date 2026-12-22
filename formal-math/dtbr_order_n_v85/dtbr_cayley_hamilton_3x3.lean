/-!
# SHADOWS-SPACE-001 (WP 6.172) — Universal 3×3 Cayley-Hamilton Theorem over `Int` (25th Capstone)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `mat3_det_scale`: `det (k • A) = k^3 * det A` universally for ALL `k : Int`, `A : Mat3`
  2. `cayley_hamilton_3x3`: `A^3 - tr(A)*A^2 + c1(A)*A - det(A)*I = 0` universally for ALL `A : Mat3`!
  3. `mat3_det_not_k_sq_refuted`: negative control `det (2 • I) = 8 ≠ 4 = 2^2 * det I`
  4. `linalg_3x3_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV85CayleyHamilton3x3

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
  (A.a11*A.a22 - A.a12*A.a21) +
  (A.a11*A.a33 - A.a13*A.a31) +
  (A.a22*A.a33 - A.a23*A.a32)

def m3Det (A : Mat3) : Int :=
  A.a11 * (A.a22*A.a33 - A.a23*A.a32) -
  A.a12 * (A.a21*A.a33 - A.a23*A.a31) +
  A.a13 * (A.a21*A.a32 - A.a22*A.a31)

theorem mat3_det_scale (k : Int) (A : Mat3) :
    m3Det (m3Scale k A) = k * k * k * m3Det A := by
  cases A
  simp only [m3Det, m3Scale]
  grind

theorem cayley_hamilton_3x3 (A : Mat3) :
    let A2 := m3Mul A A
    let A3 := m3Mul A2 A
    m3Sub (m3Add (m3Sub A3 (m3Scale (m3Tr A) A2)) (m3Scale (m3C1 A) A)) (m3Scale (m3Det A) m3I) = m3Z := by
  cases A
  simp only [m3Add, m3Sub, m3Mul, m3Scale, m3Tr, m3C1, m3Det, m3I, m3Z]
  congr 1 <;> grind

theorem mat3_det_not_k_sq_refuted :
    m3Det (m3Scale 2 m3I) ≠ 2 * 2 * m3Det m3I := by
  decide

theorem linalg_3x3_master :
    (∀ k : Int, ∀ A : Mat3, m3Det (m3Scale k A) = k * k * k * m3Det A) ∧
    (∀ A : Mat3,
      let A2 := m3Mul A A
      let A3 := m3Mul A2 A
      m3Sub (m3Add (m3Sub A3 (m3Scale (m3Tr A) A2)) (m3Scale (m3C1 A) A)) (m3Scale (m3Det A) m3I) = m3Z) ∧
    (m3Det (m3Scale 2 m3I) ≠ 2 * 2 * m3Det m3I) := by
  exact ⟨mat3_det_scale, cayley_hamilton_3x3, mat3_det_not_k_sq_refuted⟩

end DTBROrderNV85CayleyHamilton3x3
