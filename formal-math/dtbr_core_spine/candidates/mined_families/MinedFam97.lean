import DTBRCore
namespace MinedFam97
open DTBRCore

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot3 (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def gsStep (u v : V3) : V3 :=
  let uu := dot3 u u
  let uv := dot3 u v
  ⟨uu * v.x - uv * u.x, uu * v.y - uv * u.y, uu * v.z - uv * u.z⟩

theorem gs_orth_universal (u v : V3) : dot3 u (gsStep u v) = 0 := by
  cases u; cases v; simp only [dot3, gsStep]; grind

theorem gs_zero_self (u : V3) : gsStep u u = ⟨0, 0, 0⟩ := by
  cases u; unfold gsStep dot3; dsimp only; simp only [V3.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

theorem gs_orth_pres_if_orth (u v : V3) (h : dot3 u v = 0) :
    gsStep u v = ⟨dot3 u u * v.x, dot3 u u * v.y, dot3 u u * v.z⟩ := by
  unfold gsStep; rw [h]; simp only [Int.zero_mul, Int.sub_zero]

theorem gs_witness_1 : dot3 ⟨1, 1, 0⟩ (gsStep ⟨1, 1, 0⟩ ⟨1, 0, 1⟩) = 0 := by decide
theorem gs_witness_2 : dot3 ⟨1, 2, 1⟩ (gsStep ⟨1, 2, 1⟩ ⟨2, 1, 0⟩) = 0 := by decide
theorem gs_witness_3 : dot3 ⟨2, -1, 3⟩ (gsStep ⟨2, -1, 3⟩ ⟨1, 4, -2⟩) = 0 := by decide
theorem gs_dot_comm (u v : V3) : dot3 u v = dot3 v u := by
  cases u; cases v; unfold dot3; grind
theorem gs_dot_zero_left (v : V3) : dot3 ⟨0, 0, 0⟩ v = 0 := by
  cases v; unfold dot3; grind
theorem gs_drop_proj_fails : dot3 ⟨1, 1, 0⟩ ⟨2 * 1, 2 * 0, 2 * 1⟩ ≠ 0 := by decide

def gsStratum : VerifiedStratum where
  name := "GramSchmidtOrthogonal"
  α := V3
  op := gsStep ⟨1, 1, 0⟩
  inv := fun v => dot3 ⟨1, 1, 0⟩ v = 0
  preserves := fun v _ => gs_orth_universal ⟨1, 1, 0⟩ v
  negWitness := ⟨1, 0, 0⟩
  negBreaks := by decide

end MinedFam97
