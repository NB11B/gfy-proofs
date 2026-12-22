import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam96
open DTBRCore MinedFam7LinearAlgebra

def covol2 (m : M2) : Int := if 0 ≤ det2 m then det2 m else -det2 m
def absI (a : Int) : Int := if 0 ≤ a then a else -a

theorem covol2_nonneg (m : M2) : 0 ≤ covol2 m := by unfold covol2; split <;> omega
theorem covol2_id : covol2 ⟨1, 0, 0, 1⟩ = 1 := by decide
theorem covol2_shear_pres (k : Int) (m : M2) :
    covol2 (mul2 ⟨1, k, 0, 1⟩ m) = covol2 m := by
  have hd : det2 (mul2 ⟨1, k, 0, 1⟩ m) = det2 m := by unfold det2 mul2; grind
  unfold covol2; rw [hd]
theorem covol2_swap_pres (m : M2) :
    covol2 (mul2 ⟨0, 1, 1, 0⟩ m) = covol2 m := by
  have hd : det2 (mul2 ⟨0, 1, 1, 0⟩ m) = -det2 m := by unfold det2 mul2; grind
  unfold covol2; rw [hd]; split <;> split <;> omega
theorem covol2_unimod_mul (u m : M2) (hu : det2 u = 1) :
    covol2 (mul2 u m) = covol2 m := by
  have hd : det2 (mul2 u m) = det2 m := by
    have := la_01_det_mul u m; rw [this, hu, Int.one_mul]
  unfold covol2; rw [hd]
theorem covol2_scale_det2 : covol2 ⟨2, 0, 0, 1⟩ = 2 := by decide
theorem covol2_det2_breaks_unit : covol2 ⟨2, 0, 0, 1⟩ ≠ 1 := by decide
theorem covol2_rot90 : covol2 ⟨0, -1, 1, 0⟩ = 1 := by decide
theorem covol2_fib_mat : covol2 ⟨1, 1, 1, 0⟩ = 1 := by decide

def lattice2dStratum : VerifiedStratum where
  name := "Lattice2DUnimodular"
  α := M2
  op := mul2 ⟨1, 2, 0, 1⟩
  inv := fun m => covol2 m = 1
  preserves := fun m hm => by rw [covol2_shear_pres]; exact hm
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

end MinedFam96
