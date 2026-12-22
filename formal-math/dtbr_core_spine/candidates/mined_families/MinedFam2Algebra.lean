import DTBRCore
import AdapterGroupHom
namespace MinedFam2Algebra
open DTBRCore AdapterGroupHom

def pellNorm (d u v : Int) : Int := u * u - d * v * v
def pellMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + d * x.2 * y.2, x.2 * y.1 + x.1 * y.2)
def pellMonoid (d : Int) : MonoidInvariant where
  α := Int × Int
  mul := pellMul d
  one := (1, 0)
  norm := fun p => pellNorm d p.1 p.2
  norm_one := by unfold pellNorm; omega
  norm_mul := fun x y => by unfold pellNorm pellMul; grind

theorem alg_01_pell_iter_norm_dm11 (u x : Int × Int) (hu : pellNorm (-11) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-11)).norm (Iter (fun s => (pellMonoid (-11)).mul u s) k x) = (pellMonoid (-11)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-11)) u x hu k
theorem alg_02_pell_iter_norm_dm7 (u x : Int × Int) (hu : pellNorm (-7) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-7)).norm (Iter (fun s => (pellMonoid (-7)).mul u s) k x) = (pellMonoid (-7)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-7)) u x hu k
theorem alg_03_pell_iter_norm_dm5 (u x : Int × Int) (hu : pellNorm (-5) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-5)).norm (Iter (fun s => (pellMonoid (-5)).mul u s) k x) = (pellMonoid (-5)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-5)) u x hu k
theorem alg_04_pell_iter_norm_dm3 (u x : Int × Int) (hu : pellNorm (-3) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-3)).norm (Iter (fun s => (pellMonoid (-3)).mul u s) k x) = (pellMonoid (-3)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-3)) u x hu k
theorem alg_05_pell_iter_norm_dm2 (u x : Int × Int) (hu : pellNorm (-2) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-2)).norm (Iter (fun s => (pellMonoid (-2)).mul u s) k x) = (pellMonoid (-2)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-2)) u x hu k
theorem alg_06_pell_iter_norm_dm1 (u x : Int × Int) (hu : pellNorm (-1) u.1 u.2 = 1) (k : Nat) :
    (pellMonoid (-1)).norm (Iter (fun s => (pellMonoid (-1)).mul u s) k x) = (pellMonoid (-1)).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid (-1)) u x hu k
theorem alg_07_pell_iter_norm_d2 (u x : Int × Int) (hu : pellNorm 2 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 2).norm (Iter (fun s => (pellMonoid 2).mul u s) k x) = (pellMonoid 2).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 2) u x hu k
theorem alg_08_pell_iter_norm_d3 (u x : Int × Int) (hu : pellNorm 3 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 3).norm (Iter (fun s => (pellMonoid 3).mul u s) k x) = (pellMonoid 3).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 3) u x hu k
theorem alg_09_pell_iter_norm_d5 (u x : Int × Int) (hu : pellNorm 5 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 5).norm (Iter (fun s => (pellMonoid 5).mul u s) k x) = (pellMonoid 5).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 5) u x hu k
theorem alg_10_pell_iter_norm_d6 (u x : Int × Int) (hu : pellNorm 6 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 6).norm (Iter (fun s => (pellMonoid 6).mul u s) k x) = (pellMonoid 6).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 6) u x hu k
theorem alg_11_pell_iter_norm_d7 (u x : Int × Int) (hu : pellNorm 7 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 7).norm (Iter (fun s => (pellMonoid 7).mul u s) k x) = (pellMonoid 7).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 7) u x hu k
theorem alg_12_pell_iter_norm_d10 (u x : Int × Int) (hu : pellNorm 10 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 10).norm (Iter (fun s => (pellMonoid 10).mul u s) k x) = (pellMonoid 10).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 10) u x hu k
theorem alg_13_pell_iter_norm_d11 (u x : Int × Int) (hu : pellNorm 11 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 11).norm (Iter (fun s => (pellMonoid 11).mul u s) k x) = (pellMonoid 11).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 11) u x hu k
theorem alg_14_pell_iter_norm_d13 (u x : Int × Int) (hu : pellNorm 13 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 13).norm (Iter (fun s => (pellMonoid 13).mul u s) k x) = (pellMonoid 13).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 13) u x hu k
theorem alg_15_pell_iter_norm_d14 (u x : Int × Int) (hu : pellNorm 14 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 14).norm (Iter (fun s => (pellMonoid 14).mul u s) k x) = (pellMonoid 14).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 14) u x hu k
theorem alg_16_pell_iter_norm_d15 (u x : Int × Int) (hu : pellNorm 15 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 15).norm (Iter (fun s => (pellMonoid 15).mul u s) k x) = (pellMonoid 15).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 15) u x hu k
theorem alg_17_pell_iter_norm_d17 (u x : Int × Int) (hu : pellNorm 17 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 17).norm (Iter (fun s => (pellMonoid 17).mul u s) k x) = (pellMonoid 17).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 17) u x hu k
theorem alg_18_pell_iter_norm_d19 (u x : Int × Int) (hu : pellNorm 19 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 19).norm (Iter (fun s => (pellMonoid 19).mul u s) k x) = (pellMonoid 19).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 19) u x hu k
theorem alg_19_pell_iter_norm_d21 (u x : Int × Int) (hu : pellNorm 21 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 21).norm (Iter (fun s => (pellMonoid 21).mul u s) k x) = (pellMonoid 21).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 21) u x hu k
theorem alg_20_pell_iter_norm_d23 (u x : Int × Int) (hu : pellNorm 23 u.1 u.2 = 1) (k : Nat) :
    (pellMonoid 23).norm (Iter (fun s => (pellMonoid 23).mul u s) k x) = (pellMonoid 23).norm x :=
  MonoidInvariant.iter_unit_preserves_norm (pellMonoid 23) u x hu k
def mod2Hom : GroupHom Int Int (· + ·) (fun a b => (a + b) % 2) 0 0 where
  f := fun a => a % 2
  map_one := by decide
  map_mul := fun a b => by omega
theorem alg_21_mod2_hom_ker_closed (x y : Int) (hx : x % 2 = 0) (hy : y % 2 = 0) : (x + y) % 2 = 0 :=
  ker_closed_under_mul mod2Hom (by decide) x y hx hy
def mod3Hom : GroupHom Int Int (· + ·) (fun a b => (a + b) % 3) 0 0 where
  f := fun a => a % 3
  map_one := by decide
  map_mul := fun a b => by omega
theorem alg_22_mod3_hom_ker_closed (x y : Int) (hx : x % 3 = 0) (hy : y % 3 = 0) : (x + y) % 3 = 0 :=
  ker_closed_under_mul mod3Hom (by decide) x y hx hy
def mod5Hom : GroupHom Int Int (· + ·) (fun a b => (a + b) % 5) 0 0 where
  f := fun a => a % 5
  map_one := by decide
  map_mul := fun a b => by omega
theorem alg_23_mod5_hom_ker_closed (x y : Int) (hx : x % 5 = 0) (hy : y % 5 = 0) : (x + y) % 5 = 0 :=
  ker_closed_under_mul mod5Hom (by decide) x y hx hy
def mod7Hom : GroupHom Int Int (· + ·) (fun a b => (a + b) % 7) 0 0 where
  f := fun a => a % 7
  map_one := by decide
  map_mul := fun a b => by omega
theorem alg_24_mod7_hom_ker_closed (x y : Int) (hx : x % 7 = 0) (hy : y % 7 = 0) : (x + y) % 7 = 0 :=
  ker_closed_under_mul mod7Hom (by decide) x y hx hy
def mod11Hom : GroupHom Int Int (· + ·) (fun a b => (a + b) % 11) 0 0 where
  f := fun a => a % 11
  map_one := by decide
  map_mul := fun a b => by omega
theorem alg_25_mod11_hom_ker_closed (x y : Int) (hx : x % 11 = 0) (hy : y % 11 = 0) : (x + y) % 11 = 0 :=
  ker_closed_under_mul mod11Hom (by decide) x y hx hy
end MinedFam2Algebra
