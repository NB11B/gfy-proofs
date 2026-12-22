import DTBRCore
import MinedFam73
namespace MinedFam92
open DTBRCore MinedFam73

def adj3 (m : M3) : M3 :=
  ⟨ m.a22*m.a33 - m.a23*m.a32, -(m.a12*m.a33 - m.a13*m.a32),  m.a12*m.a23 - m.a13*m.a22,
   -(m.a21*m.a33 - m.a23*m.a31),  m.a11*m.a33 - m.a13*m.a31, -(m.a11*m.a23 - m.a13*m.a21),
    m.a21*m.a32 - m.a22*m.a31, -(m.a11*m.a32 - m.a12*m.a31),  m.a11*m.a22 - m.a12*m.a21⟩

def diagScalar (k : Int) : M3 := ⟨k,0,0, 0,k,0, 0,0,k⟩

theorem adj3_id : adj3 id3 = id3 := by decide

theorem adj3_mul_diag (d1 d2 d3 : Int) :
    mul3 ⟨d1,0,0, 0,d2,0, 0,0,d3⟩ (adj3 ⟨d1,0,0, 0,d2,0, 0,0,d3⟩) = diagScalar (d1 * d2 * d3) := by
  unfold mul3 adj3 diagScalar; simp only [M3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem adj3_witness_1 :
    mul3 ⟨1,2,0, 0,1,1, 1,0,2⟩ (adj3 ⟨1,2,0, 0,1,1, 1,0,2⟩) = diagScalar (det3 ⟨1,2,0, 0,1,1, 1,0,2⟩) := by decide

theorem adj3_witness_2 :
    mul3 (adj3 ⟨1,2,0, 0,1,1, 1,0,2⟩) ⟨1,2,0, 0,1,1, 1,0,2⟩ = diagScalar (det3 ⟨1,2,0, 0,1,1, 1,0,2⟩) := by decide

theorem adj3_witness_diag_left :
    mul3 (adj3 ⟨2,0,0, 0,3,0, 0,0,5⟩) ⟨2,0,0, 0,3,0, 0,0,5⟩ = diagScalar 30 := by decide

theorem adj3_transpose_comm (m : M3) : adj3 (transpose3 m) = transpose3 (adj3 m) := by
  cases m; unfold adj3 transpose3; simp only [M3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem det3_adj3_diag (d1 d2 d3 : Int) :
    det3 (adj3 ⟨d1,0,0, 0,d2,0, 0,0,d3⟩) = (d1 * d2 * d3) * (d1 * d2 * d3) := by
  unfold det3 adj3; grind

theorem adj3_no_transpose_fails :
    mul3 ⟨1,2,0, 0,1,1, 1,0,2⟩ (transpose3 (adj3 ⟨1,2,0, 0,1,1, 1,0,2⟩)) ≠
    diagScalar (det3 ⟨1,2,0, 0,1,1, 1,0,2⟩) := by decide

theorem adj3_trace_id : tr3 (adj3 id3) = 3 := by decide

def adj3Stratum : VerifiedStratum where
  name := "Adj3IdUnimodular"
  α := M3
  op := adj3
  inv := fun m => m = id3
  preserves := fun _ hm => by rw [hm]; exact adj3_id
  negWitness := ⟨2,0,0, 0,1,0, 0,0,1⟩
  negBreaks := by decide

end MinedFam92
