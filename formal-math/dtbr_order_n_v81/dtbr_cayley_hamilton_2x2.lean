/-!
# SHADOWS-SPACE-001 (WP 6.168) — Linear Algebra & Spectral Theory: 2×2 Cayley-Hamilton (Family 1)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `mat2_det_mul`: `det (A * B) = det A * det B` for ALL `A B : Mat2`
  2. `mat2_trace_add`: `tr (A + B) = tr A + tr B` for ALL `A B : Mat2`
  3. `cayley_hamilton_2x2`: `A^2 - tr(A)*A + det(A)*I = 0` for ALL `A : Mat2`
  4. `det_non_additive_refutation`: negative control `det (I + I) ≠ det I + det I` (`4 ≠ 2`)
  5. `linalg_spectral_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV81LinAlgSpectral

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def matAdd (X Y : Mat2) : Mat2 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def matSub (X Y : Mat2) : Mat2 :=
  ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩

def matMul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def matScale (k : Int) (X : Mat2) : Mat2 :=
  ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩

def matI : Mat2 := ⟨1, 0, 0, 1⟩
def matZ : Mat2 := ⟨0, 0, 0, 0⟩
def matDet (X : Mat2) : Int := X.a * X.d - X.b * X.c
def matTr (X : Mat2) : Int := X.a + X.d

theorem mat2_det_mul (X Y : Mat2) :
    matDet (matMul X Y) = matDet X * matDet Y := by
  cases X; cases Y
  simp only [matDet, matMul]
  grind

theorem mat2_trace_add (X Y : Mat2) :
    matTr (matAdd X Y) = matTr X + matTr Y := by
  cases X; cases Y
  simp only [matTr, matAdd]
  grind

theorem cayley_hamilton_2x2 (A : Mat2) :
    matAdd (matSub (matMul A A) (matScale (matTr A) A)) (matScale (matDet A) matI) = matZ := by
  cases A
  simp only [matAdd, matSub, matMul, matScale, matTr, matDet, matI, matZ]
  congr 1 <;> grind

theorem det_non_additive_refutation :
    matDet (matAdd matI matI) ≠ matDet matI + matDet matI := by
  decide

theorem linalg_spectral_master :
    (∀ X Y : Mat2, matDet (matMul X Y) = matDet X * matDet Y) ∧
    (∀ X Y : Mat2, matTr (matAdd X Y) = matTr X + matTr Y) ∧
    (∀ A : Mat2, matAdd (matSub (matMul A A) (matScale (matTr A) A)) (matScale (matDet A) matI) = matZ) ∧
    (matDet (matAdd matI matI) ≠ matDet matI + matDet matI) := by
  exact ⟨mat2_det_mul, mat2_trace_add, cayley_hamilton_2x2, det_non_additive_refutation⟩

end DTBROrderNV81LinAlgSpectral
