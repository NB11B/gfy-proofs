import DTBRCore
namespace MinedFam7LinearAlgebra
open DTBRCore
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq
def det2 (m : M2) : Int := m.a * m.d - m.b * m.c
def tr2 (m : M2) : Int := m.a + m.d
def mul2 (x y : M2) : M2 := ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d, x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩
def scale2 (k : Int) (m : M2) : M2 := ⟨k*m.a, k*m.b, k*m.c, k*m.d⟩
def detMonoid : MonoidInvariant where
  α := M2
  mul := mul2
  one := ⟨1,0,0,1⟩
  norm := det2
  norm_one := by decide
  norm_mul := fun x y => by unfold det2 mul2; grind

theorem la_01_det_mul : ∀ x y : M2, det2 (mul2 x y) = det2 x * det2 y := detMonoid.norm_mul
theorem la_02_det_unit_iter : ∀ u x : M2, det2 u = 1 → ∀ k : Nat, det2 (Iter (mul2 u) k x) = det2 x := MonoidInvariant.iter_unit_preserves_norm detMonoid
theorem la_03_tr_mul_comm : ∀ x y : M2, tr2 (mul2 x y) = tr2 (mul2 y x) := by intro x y; unfold tr2 mul2; grind
theorem la_04_cayley_hamilton_2x2 : ∀ m : M2, (mul2 m m).a - tr2 m * m.a + det2 m = 0 ∧ (mul2 m m).b - tr2 m * m.b = 0 ∧ (mul2 m m).c - tr2 m * m.c = 0 ∧ (mul2 m m).d - tr2 m * m.d + det2 m = 0 := by intro m; unfold mul2 tr2 det2; refine ⟨by grind, by grind, by grind, by grind⟩
theorem la_05_det_scale_sq : ∀ k : Int, ∀ m : M2, det2 (scale2 k m) = k * k * det2 m := by intro k m; unfold det2 scale2; grind
theorem la_06_shear_sl2z_1 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 1, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 1, 0, 1⟩ x (by decide) k
theorem la_07_shear_sl2z_2 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 2, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 2, 0, 1⟩ x (by decide) k
theorem la_08_shear_sl2z_3 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 3, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 3, 0, 1⟩ x (by decide) k
theorem la_09_shear_sl2z_4 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 4, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 4, 0, 1⟩ x (by decide) k
theorem la_10_shear_sl2z_5 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 5, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 5, 0, 1⟩ x (by decide) k
theorem la_11_shear_sl2z_6 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 6, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 6, 0, 1⟩ x (by decide) k
theorem la_12_shear_sl2z_7 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 7, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 7, 0, 1⟩ x (by decide) k
theorem la_13_shear_sl2z_8 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 8, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 8, 0, 1⟩ x (by decide) k
theorem la_14_shear_sl2z_9 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 9, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 9, 0, 1⟩ x (by decide) k
theorem la_15_shear_sl2z_10 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 10, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 10, 0, 1⟩ x (by decide) k
theorem la_16_shear_sl2z_11 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 11, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 11, 0, 1⟩ x (by decide) k
theorem la_17_shear_sl2z_12 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 12, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 12, 0, 1⟩ x (by decide) k
theorem la_18_shear_sl2z_13 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 13, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 13, 0, 1⟩ x (by decide) k
theorem la_19_shear_sl2z_14 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 14, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 14, 0, 1⟩ x (by decide) k
theorem la_20_shear_sl2z_15 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 15, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 15, 0, 1⟩ x (by decide) k
theorem la_21_shear_sl2z_16 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 16, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 16, 0, 1⟩ x (by decide) k
theorem la_22_shear_sl2z_17 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 17, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 17, 0, 1⟩ x (by decide) k
theorem la_23_shear_sl2z_18 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 18, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 18, 0, 1⟩ x (by decide) k
theorem la_24_shear_sl2z_19 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 19, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 19, 0, 1⟩ x (by decide) k
theorem la_25_shear_sl2z_20 (x : M2) (k : Nat) : det2 (Iter (mul2 ⟨1, 20, 0, 1⟩) k x) = det2 x := la_02_det_unit_iter ⟨1, 20, 0, 1⟩ x (by decide) k
end MinedFam7LinearAlgebra
