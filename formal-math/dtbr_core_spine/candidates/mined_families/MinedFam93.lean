import DTBRCore
import MinedFam73
namespace MinedFam93
open DTBRCore MinedFam73

def c2Coef (m : M3) : Int :=
  (m.a11*m.a22 - m.a12*m.a21) + (m.a11*m.a33 - m.a13*m.a31) + (m.a22*m.a33 - m.a23*m.a32)
def ch3Check (m : M3) : M3 :=
  let m2 := mul3 m m
  let m3 := mul3 m2 m
  let t := tr3 m
  let c2 := c2Coef m
  let d := det3 m
  ⟨m3.a11 - t*m2.a11 + c2*m.a11 - d, m3.a12 - t*m2.a12 + c2*m.a12, m3.a13 - t*m2.a13 + c2*m.a13,
   m3.a21 - t*m2.a21 + c2*m.a21, m3.a22 - t*m2.a22 + c2*m.a22 - d, m3.a23 - t*m2.a23 + c2*m.a23,
   m3.a31 - t*m2.a31 + c2*m.a31, m3.a32 - t*m2.a32 + c2*m.a32, m3.a33 - t*m2.a33 + c2*m.a33 - d⟩
def zero3 : M3 := ⟨0,0,0, 0,0,0, 0,0,0⟩

theorem ch3_id : ch3Check id3 = zero3 := by decide
theorem ch3_diag (d1 d2 d3 : Int) : ch3Check ⟨d1,0,0, 0,d2,0, 0,0,d3⟩ = zero3 := by
  unfold ch3Check mul3 tr3 c2Coef det3 zero3; simp only [M3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
theorem ch3_witness_1 : ch3Check ⟨1,2,0, 0,1,1, 1,0,2⟩ = zero3 := by decide
theorem ch3_witness_2 : ch3Check ⟨2,1,3, 0,1,1, 1,0,0⟩ = zero3 := by decide
theorem ch3_witness_3 : ch3Check ⟨0,1,0, 0,0,1, 1,0,0⟩ = zero3 := by decide
theorem ch3_witness_4 : ch3Check ⟨1,1,1, 0,2,1, 0,0,3⟩ = zero3 := by decide
theorem ch3_witness_5 : ch3Check ⟨-1,2,1, 0,1,-1, 2,0,3⟩ = zero3 := by decide
theorem ch3_c2_id : c2Coef id3 = 3 := by decide
theorem ch3_flip_trace_fails :
    let m : M3 := ⟨2,0,0, 0,1,0, 0,0,1⟩
    let m2 := mul3 m m
    let m3 := mul3 m2 m
    m3.a11 + tr3 m * m2.a11 + c2Coef m * m.a11 - det3 m ≠ 0 := by decide

def ch3Stratum : VerifiedStratum where
  name := "CayleyHamilton3x3Zero"
  α := M3
  op := id
  inv := fun m => ch3Check m = zero3 ∧ tr3 m = 3
  preserves := fun _ hm => hm
  negWitness := ⟨2,0,0, 0,1,0, 0,0,1⟩
  negBreaks := by decide

end MinedFam93
