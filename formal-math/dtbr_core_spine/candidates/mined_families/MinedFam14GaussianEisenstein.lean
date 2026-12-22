import DTBRCore
namespace MinedFam14GaussianEisenstein
open DTBRCore
def gNorm (p : Int × Int) : Int := p.1*p.1 + p.2*p.2
def gMul (x y : Int × Int) : Int × Int := (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def gRot (p : Int × Int) : Int × Int := (-p.2, p.1)
def eNorm (p : Int × Int) : Int := p.1*p.1 - p.1*p.2 + p.2*p.2
def eRot6 (p : Int × Int) : Int × Int := (p.1 - p.2, p.1)

theorem ge_01_g_norm_mul : ∀ x y : Int × Int, gNorm (gMul x y) = gNorm x * gNorm y := by intro x y; unfold gNorm gMul; grind
theorem ge_02_g_rot_norm : ∀ p : Int × Int, gNorm (gRot p) = gNorm p := by intro p; unfold gNorm gRot; grind
theorem ge_03_g_rot_ord4 : ∀ p : Int × Int, Iter gRot 4 p = p := by intro ⟨a,b⟩; simp [Iter, gRot]
theorem ge_04_g_rot_ord8 : ∀ p : Int × Int, Iter gRot 8 p = p := by intro ⟨a,b⟩; simp [Iter, gRot]
theorem ge_05_g_rot_iter_norm : ∀ p : Int × Int, ∀ k : Nat, gNorm (Iter gRot k p) = gNorm p := by intro p k; induction k generalizing p with | zero => rfl | succ k ih => simp only [Iter]; rw [ih, ge_02_g_rot_norm]
theorem ge_06_e_rot6_norm : ∀ p : Int × Int, eNorm (eRot6 p) = eNorm p := by intro p; unfold eNorm eRot6; grind
theorem ge_07_e_rot6_ord6 : ∀ p : Int × Int, Iter eRot6 6 p = p := by intro ⟨a,b⟩; simp only [Iter, eRot6]; congr 1 <;> grind
theorem ge_08_e_rot6_iter_norm : ∀ p : Int × Int, ∀ k : Nat, eNorm (Iter eRot6 k p) = eNorm p := by intro p k; induction k generalizing p with | zero => rfl | succ k ih => simp only [Iter]; rw [ih, ge_06_e_rot6_norm]
theorem ge_09_g_c4_distinct_01 : Iter gRot 0 (1,0) ≠ Iter gRot 1 (1,0) := by decide
theorem ge_10_g_c4_distinct_12 : Iter gRot 1 (1,0) ≠ Iter gRot 2 (1,0) := by decide
theorem ge_11_g_c4_distinct_23 : Iter gRot 2 (1,0) ≠ Iter gRot 3 (1,0) := by decide
theorem ge_12_e_c6_distinct_01 : Iter eRot6 0 (1,0) ≠ Iter eRot6 1 (1,0) := by decide
theorem ge_13_e_c6_distinct_12 : Iter eRot6 1 (1,0) ≠ Iter eRot6 2 (1,0) := by decide
theorem ge_14_e_c6_distinct_23 : Iter eRot6 2 (1,0) ≠ Iter eRot6 3 (1,0) := by decide
theorem ge_15_e_c6_distinct_34 : Iter eRot6 3 (1,0) ≠ Iter eRot6 4 (1,0) := by decide
theorem ge_16_e_c6_distinct_45 : Iter eRot6 4 (1,0) ≠ Iter eRot6 5 (1,0) := by decide
theorem ge_17_g_scale_1_norm_1 : gNorm (1, 0) = 1 := by decide
theorem ge_18_g_scale_2_norm_4 : gNorm (2, 0) = 4 := by decide
theorem ge_19_g_scale_3_norm_9 : gNorm (3, 0) = 9 := by decide
theorem ge_20_g_scale_4_norm_16 : gNorm (4, 0) = 16 := by decide
theorem ge_21_g_scale_5_norm_25 : gNorm (5, 0) = 25 := by decide
theorem ge_22_g_scale_6_norm_36 : gNorm (6, 0) = 36 := by decide
theorem ge_23_g_scale_7_norm_49 : gNorm (7, 0) = 49 := by decide
theorem ge_24_g_scale_8_norm_64 : gNorm (8, 0) = 64 := by decide
theorem ge_25_g_scale_9_norm_81 : gNorm (9, 0) = 81 := by decide
end MinedFam14GaussianEisenstein
