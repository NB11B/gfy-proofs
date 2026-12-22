import DTBRCore
namespace MinedFam9CubicFields
open DTBRCore
structure C3 where
  a : Int
  b : Int
  c : Int
deriving DecidableEq
def cubicNorm (x : C3) : Int := x.a*x.a*x.a + 2*x.b*x.b*x.b + 4*x.c*x.c*x.c - 6*x.a*x.b*x.c
def cubicMul (x y : C3) : C3 :=
  ⟨x.a*y.a + 2*(x.b*y.c + x.c*y.b), x.a*y.b + x.b*y.a + 2*x.c*y.c, x.a*y.c + x.b*y.b + x.c*y.a⟩
def cubicScale (k : Int) (x : C3) : C3 := ⟨k*x.a, k*x.b, k*x.c⟩
def cubicMonoid : MonoidInvariant where
  α := C3
  mul := cubicMul
  one := ⟨1,0,0⟩
  norm := cubicNorm
  norm_one := by decide
  norm_mul := fun x y => by unfold cubicNorm cubicMul; grind

theorem cub_01_unit_norm_one : cubicNorm ⟨-1, 1, 0⟩ = 1 := by decide
theorem cub_02_inv_unit_norm_one : cubicNorm ⟨1, 1, 1⟩ = 1 := by decide
theorem cub_03_unit_inv_product : cubicMul ⟨-1, 1, 0⟩ ⟨1, 1, 1⟩ = ⟨1, 0, 0⟩ := by decide
theorem cub_04_unit_iter_preserves : ∀ x : C3, ∀ k : Nat, cubicNorm (Iter (cubicMul ⟨-1,1,0⟩) k x) = cubicNorm x := fun x k => MonoidInvariant.iter_unit_preserves_norm cubicMonoid ⟨-1,1,0⟩ x (by decide) k
theorem cub_05_scale_cube_law : ∀ k : Int, ∀ x : C3, cubicNorm (cubicScale k x) = k*k*k * cubicNorm x := by intro k x; unfold cubicNorm cubicScale; grind
theorem cub_06_scale_2_norm_8 : cubicNorm (cubicScale 2 ⟨1,1,1⟩) = 8 := by decide
theorem cub_07_scale_3_norm_27 : cubicNorm (cubicScale 3 ⟨1,1,1⟩) = 27 := by decide
theorem cub_08_scale_4_norm_64 : cubicNorm (cubicScale 4 ⟨1,1,1⟩) = 64 := by decide
theorem cub_09_scale_5_norm_125 : cubicNorm (cubicScale 5 ⟨1,1,1⟩) = 125 := by decide
theorem cub_10_scale_6_norm_216 : cubicNorm (cubicScale 6 ⟨1,1,1⟩) = 216 := by decide
theorem cub_11_scale_7_norm_343 : cubicNorm (cubicScale 7 ⟨1,1,1⟩) = 343 := by decide
theorem cub_12_scale_8_norm_512 : cubicNorm (cubicScale 8 ⟨1,1,1⟩) = 512 := by decide
theorem cub_13_scale_9_norm_729 : cubicNorm (cubicScale 9 ⟨1,1,1⟩) = 729 := by decide
theorem cub_14_scale_10_norm_1000 : cubicNorm (cubicScale 10 ⟨1,1,1⟩) = 1000 := by decide
theorem cub_15_scale_11_norm_1331 : cubicNorm (cubicScale 11 ⟨1,1,1⟩) = 1331 := by decide
theorem cub_16_scale_12_norm_1728 : cubicNorm (cubicScale 12 ⟨1,1,1⟩) = 1728 := by decide
theorem cub_17_scale_13_norm_2197 : cubicNorm (cubicScale 13 ⟨1,1,1⟩) = 2197 := by decide
theorem cub_18_scale_14_norm_2744 : cubicNorm (cubicScale 14 ⟨1,1,1⟩) = 2744 := by decide
theorem cub_19_scale_15_norm_3375 : cubicNorm (cubicScale 15 ⟨1,1,1⟩) = 3375 := by decide
theorem cub_20_scale_16_norm_4096 : cubicNorm (cubicScale 16 ⟨1,1,1⟩) = 4096 := by decide
theorem cub_21_scale_17_norm_4913 : cubicNorm (cubicScale 17 ⟨1,1,1⟩) = 4913 := by decide
theorem cub_22_scale_18_norm_5832 : cubicNorm (cubicScale 18 ⟨1,1,1⟩) = 5832 := by decide
theorem cub_23_scale_19_norm_6859 : cubicNorm (cubicScale 19 ⟨1,1,1⟩) = 6859 := by decide
theorem cub_24_scale_20_norm_8000 : cubicNorm (cubicScale 20 ⟨1,1,1⟩) = 8000 := by decide
theorem cub_25_scale_21_norm_9261 : cubicNorm (cubicScale 21 ⟨1,1,1⟩) = 9261 := by decide
end MinedFam9CubicFields
