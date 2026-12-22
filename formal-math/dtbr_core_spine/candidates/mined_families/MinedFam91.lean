import DTBRCore
import MinedFam73
namespace MinedFam91
open DTBRCore MinedFam73

def scale3 (k : Int) (m : M3) : M3 :=
  ⟨k*m.a11, k*m.a12, k*m.a13, k*m.a21, k*m.a22, k*m.a23, k*m.a31, k*m.a32, k*m.a33⟩
def diag3 (d1 d2 d3 : Int) : M3 := ⟨d1,0,0, 0,d2,0, 0,0,d3⟩
def shear3_12 (k : Int) : M3 := ⟨1,k,0, 0,1,0, 0,0,1⟩

theorem det3_diag (d1 d2 d3 : Int) : det3 (diag3 d1 d2 d3) = d1 * d2 * d3 := by
  unfold det3 diag3; grind

theorem det3_scale (k : Int) (m : M3) : det3 (scale3 k m) = k * k * k * det3 m := by
  cases m; unfold det3 scale3; grind

theorem det3_shear12 (k : Int) : det3 (shear3_12 k) = 1 := by
  unfold det3 shear3_12; grind

theorem det3_mul_diag (d1 d2 d3 e1 e2 e3 : Int) :
    det3 (mul3 (diag3 d1 d2 d3) (diag3 e1 e2 e3)) =
    det3 (diag3 d1 d2 d3) * det3 (diag3 e1 e2 e3) := by
  unfold det3 mul3 diag3; grind

theorem det3_mul_shear12 (k : Int) (m : M3) :
    det3 (mul3 (shear3_12 k) m) = det3 m := by
  cases m; unfold det3 mul3 shear3_12; grind

theorem det3_mul_shear12_right (k : Int) (m : M3) :
    det3 (mul3 m (shear3_12 k)) = det3 m := by
  cases m; unfold det3 mul3 shear3_12; grind

theorem det3_mul_two_witness :
    det3 (mul3 ⟨1,2,0, 0,1,1, 1,0,2⟩ ⟨2,0,1, 1,3,0, 0,1,1⟩) =
    det3 ⟨1,2,0, 0,1,1, 1,0,2⟩ * det3 ⟨2,0,1, 1,3,0, 0,1,1⟩ := by decide

theorem det3_non_additive_witness :
    det3 ⟨2,0,0, 0,2,0, 0,0,2⟩ ≠ det3 id3 + det3 id3 := by decide

theorem det3_zero_row : ∀ a b c d e f : Int, det3 ⟨0,0,0, a,b,c, d,e,f⟩ = 0 := by
  intro a b c d e f; unfold det3; grind

def det3ShearStratum : VerifiedStratum where
  name := "Det3ShearInvariant"
  α := M3
  op := mul3 (shear3_12 3)
  inv := fun m => det3 m = 1
  preserves := fun m hm => by rw [det3_mul_shear12]; exact hm
  negWitness := diag3 2 1 1
  negBreaks := by decide

end MinedFam91
