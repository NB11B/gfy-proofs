import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam73
namespace MinedFam100
open DTBRCore MinedFam7LinearAlgebra MinedFam73

def circ2 (a b : Int) : M2 := ⟨a, b, b, a⟩
def circ3 (a b c : Int) : M3 := ⟨a, b, c, c, a, b, b, c, a⟩

theorem circ2_comm (a b c d : Int) :
    mul2 (circ2 a b) (circ2 c d) = mul2 (circ2 c d) (circ2 a b) := by
  unfold mul2 circ2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem circ3_comm (a b c d e f : Int) :
    mul3 (circ3 a b c) (circ3 d e f) = mul3 (circ3 d e f) (circ3 a b c) := by
  unfold mul3 circ3; simp only [M3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem circ2_det (a b : Int) : det2 (circ2 a b) = a * a - b * b := by
  unfold det2 circ2; grind

theorem circ2_tr (a b : Int) : tr2 (circ2 a b) = 2 * a := by
  unfold tr2 circ2; grind

theorem circ3_tr (a b c : Int) : tr3 (circ3 a b c) = 3 * a := by
  unfold tr3 circ3; grind

theorem circ2_prod_is_circ (a b c d : Int) :
    mul2 (circ2 a b) (circ2 c d) = circ2 (a*c + b*d) (a*d + b*c) := by
  unfold mul2 circ2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem circ2_transpose_self (a b : Int) : (circ2 a b).b = (circ2 a b).c := rfl
theorem circ3_id_is_circ : circ3 1 0 0 = id3 := rfl
theorem toeplitz_noncomm_witness :
    mul2 ⟨1, 2, 0, 1⟩ ⟨1, 0, 3, 1⟩ ≠ mul2 ⟨1, 0, 3, 1⟩ ⟨1, 2, 0, 1⟩ := by decide

def circulantStratum : VerifiedStratum where
  name := "Circulant2x2Closure"
  α := M2
  op := mul2 (circ2 1 1)
  inv := fun m => m.a = m.d ∧ m.b = m.c
  preserves := fun m hm => by
    cases m; simp only at hm
    unfold mul2 circ2; simp only [hm.1, hm.2]
    exact ⟨by grind, by grind⟩
  negWitness := ⟨1, 2, 0, 1⟩
  negBreaks := by decide

end MinedFam100
