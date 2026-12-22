import DTBRCore
namespace MinedFam27PellOrbits
open DTBRCore
def pNorm (d u v : Int) : Int := u * u - d * v * v
def pMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + d * x.2 * y.2, x.2 * y.1 + x.1 * y.2)
def pMonoid (d : Int) : MonoidInvariant where
  α := Int × Int
  mul := pMul d
  one := (1, 0)
  norm := fun p => pNorm d p.1 p.2
  norm_one := by unfold pNorm; omega
  norm_mul := fun x y => by unfold pNorm pMul; grind

theorem po_001_pell_orbit_d25 (u x : Int × Int) (hu : pNorm 25 u.1 u.2 = 1) (k : Nat) :
    pNorm 25 (Iter (pMul 25 u) k x).1 (Iter (pMul 25 u) k x).2 = pNorm 25 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 25) u x hu k
theorem po_002_pell_orbit_d26 (u x : Int × Int) (hu : pNorm 26 u.1 u.2 = 1) (k : Nat) :
    pNorm 26 (Iter (pMul 26 u) k x).1 (Iter (pMul 26 u) k x).2 = pNorm 26 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 26) u x hu k
theorem po_003_pell_orbit_d27 (u x : Int × Int) (hu : pNorm 27 u.1 u.2 = 1) (k : Nat) :
    pNorm 27 (Iter (pMul 27 u) k x).1 (Iter (pMul 27 u) k x).2 = pNorm 27 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 27) u x hu k
theorem po_004_pell_orbit_d28 (u x : Int × Int) (hu : pNorm 28 u.1 u.2 = 1) (k : Nat) :
    pNorm 28 (Iter (pMul 28 u) k x).1 (Iter (pMul 28 u) k x).2 = pNorm 28 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 28) u x hu k
theorem po_005_pell_orbit_d29 (u x : Int × Int) (hu : pNorm 29 u.1 u.2 = 1) (k : Nat) :
    pNorm 29 (Iter (pMul 29 u) k x).1 (Iter (pMul 29 u) k x).2 = pNorm 29 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 29) u x hu k
theorem po_006_pell_orbit_d30 (u x : Int × Int) (hu : pNorm 30 u.1 u.2 = 1) (k : Nat) :
    pNorm 30 (Iter (pMul 30 u) k x).1 (Iter (pMul 30 u) k x).2 = pNorm 30 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 30) u x hu k
theorem po_007_pell_orbit_d31 (u x : Int × Int) (hu : pNorm 31 u.1 u.2 = 1) (k : Nat) :
    pNorm 31 (Iter (pMul 31 u) k x).1 (Iter (pMul 31 u) k x).2 = pNorm 31 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 31) u x hu k
theorem po_008_pell_orbit_d32 (u x : Int × Int) (hu : pNorm 32 u.1 u.2 = 1) (k : Nat) :
    pNorm 32 (Iter (pMul 32 u) k x).1 (Iter (pMul 32 u) k x).2 = pNorm 32 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 32) u x hu k
theorem po_009_pell_orbit_d33 (u x : Int × Int) (hu : pNorm 33 u.1 u.2 = 1) (k : Nat) :
    pNorm 33 (Iter (pMul 33 u) k x).1 (Iter (pMul 33 u) k x).2 = pNorm 33 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 33) u x hu k
theorem po_010_pell_orbit_d34 (u x : Int × Int) (hu : pNorm 34 u.1 u.2 = 1) (k : Nat) :
    pNorm 34 (Iter (pMul 34 u) k x).1 (Iter (pMul 34 u) k x).2 = pNorm 34 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 34) u x hu k
theorem po_011_pell_orbit_d35 (u x : Int × Int) (hu : pNorm 35 u.1 u.2 = 1) (k : Nat) :
    pNorm 35 (Iter (pMul 35 u) k x).1 (Iter (pMul 35 u) k x).2 = pNorm 35 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 35) u x hu k
theorem po_012_pell_orbit_d36 (u x : Int × Int) (hu : pNorm 36 u.1 u.2 = 1) (k : Nat) :
    pNorm 36 (Iter (pMul 36 u) k x).1 (Iter (pMul 36 u) k x).2 = pNorm 36 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 36) u x hu k
theorem po_013_pell_orbit_d37 (u x : Int × Int) (hu : pNorm 37 u.1 u.2 = 1) (k : Nat) :
    pNorm 37 (Iter (pMul 37 u) k x).1 (Iter (pMul 37 u) k x).2 = pNorm 37 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 37) u x hu k
theorem po_014_pell_orbit_d38 (u x : Int × Int) (hu : pNorm 38 u.1 u.2 = 1) (k : Nat) :
    pNorm 38 (Iter (pMul 38 u) k x).1 (Iter (pMul 38 u) k x).2 = pNorm 38 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 38) u x hu k
theorem po_015_pell_orbit_d39 (u x : Int × Int) (hu : pNorm 39 u.1 u.2 = 1) (k : Nat) :
    pNorm 39 (Iter (pMul 39 u) k x).1 (Iter (pMul 39 u) k x).2 = pNorm 39 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 39) u x hu k
theorem po_016_pell_orbit_d40 (u x : Int × Int) (hu : pNorm 40 u.1 u.2 = 1) (k : Nat) :
    pNorm 40 (Iter (pMul 40 u) k x).1 (Iter (pMul 40 u) k x).2 = pNorm 40 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 40) u x hu k
theorem po_017_pell_orbit_d41 (u x : Int × Int) (hu : pNorm 41 u.1 u.2 = 1) (k : Nat) :
    pNorm 41 (Iter (pMul 41 u) k x).1 (Iter (pMul 41 u) k x).2 = pNorm 41 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 41) u x hu k
theorem po_018_pell_orbit_d42 (u x : Int × Int) (hu : pNorm 42 u.1 u.2 = 1) (k : Nat) :
    pNorm 42 (Iter (pMul 42 u) k x).1 (Iter (pMul 42 u) k x).2 = pNorm 42 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 42) u x hu k
theorem po_019_pell_orbit_d43 (u x : Int × Int) (hu : pNorm 43 u.1 u.2 = 1) (k : Nat) :
    pNorm 43 (Iter (pMul 43 u) k x).1 (Iter (pMul 43 u) k x).2 = pNorm 43 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 43) u x hu k
theorem po_020_pell_orbit_d44 (u x : Int × Int) (hu : pNorm 44 u.1 u.2 = 1) (k : Nat) :
    pNorm 44 (Iter (pMul 44 u) k x).1 (Iter (pMul 44 u) k x).2 = pNorm 44 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 44) u x hu k
theorem po_021_pell_orbit_d45 (u x : Int × Int) (hu : pNorm 45 u.1 u.2 = 1) (k : Nat) :
    pNorm 45 (Iter (pMul 45 u) k x).1 (Iter (pMul 45 u) k x).2 = pNorm 45 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 45) u x hu k
theorem po_022_pell_orbit_d46 (u x : Int × Int) (hu : pNorm 46 u.1 u.2 = 1) (k : Nat) :
    pNorm 46 (Iter (pMul 46 u) k x).1 (Iter (pMul 46 u) k x).2 = pNorm 46 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 46) u x hu k
theorem po_023_pell_orbit_d47 (u x : Int × Int) (hu : pNorm 47 u.1 u.2 = 1) (k : Nat) :
    pNorm 47 (Iter (pMul 47 u) k x).1 (Iter (pMul 47 u) k x).2 = pNorm 47 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 47) u x hu k
theorem po_024_pell_orbit_d48 (u x : Int × Int) (hu : pNorm 48 u.1 u.2 = 1) (k : Nat) :
    pNorm 48 (Iter (pMul 48 u) k x).1 (Iter (pMul 48 u) k x).2 = pNorm 48 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 48) u x hu k
theorem po_025_pell_orbit_d49 (u x : Int × Int) (hu : pNorm 49 u.1 u.2 = 1) (k : Nat) :
    pNorm 49 (Iter (pMul 49 u) k x).1 (Iter (pMul 49 u) k x).2 = pNorm 49 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 49) u x hu k
theorem po_026_pell_orbit_d50 (u x : Int × Int) (hu : pNorm 50 u.1 u.2 = 1) (k : Nat) :
    pNorm 50 (Iter (pMul 50 u) k x).1 (Iter (pMul 50 u) k x).2 = pNorm 50 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 50) u x hu k
theorem po_027_pell_orbit_d51 (u x : Int × Int) (hu : pNorm 51 u.1 u.2 = 1) (k : Nat) :
    pNorm 51 (Iter (pMul 51 u) k x).1 (Iter (pMul 51 u) k x).2 = pNorm 51 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 51) u x hu k
theorem po_028_pell_orbit_d52 (u x : Int × Int) (hu : pNorm 52 u.1 u.2 = 1) (k : Nat) :
    pNorm 52 (Iter (pMul 52 u) k x).1 (Iter (pMul 52 u) k x).2 = pNorm 52 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 52) u x hu k
theorem po_029_pell_orbit_d53 (u x : Int × Int) (hu : pNorm 53 u.1 u.2 = 1) (k : Nat) :
    pNorm 53 (Iter (pMul 53 u) k x).1 (Iter (pMul 53 u) k x).2 = pNorm 53 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 53) u x hu k
theorem po_030_pell_orbit_d54 (u x : Int × Int) (hu : pNorm 54 u.1 u.2 = 1) (k : Nat) :
    pNorm 54 (Iter (pMul 54 u) k x).1 (Iter (pMul 54 u) k x).2 = pNorm 54 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 54) u x hu k
theorem po_031_pell_orbit_d55 (u x : Int × Int) (hu : pNorm 55 u.1 u.2 = 1) (k : Nat) :
    pNorm 55 (Iter (pMul 55 u) k x).1 (Iter (pMul 55 u) k x).2 = pNorm 55 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 55) u x hu k
theorem po_032_pell_orbit_d56 (u x : Int × Int) (hu : pNorm 56 u.1 u.2 = 1) (k : Nat) :
    pNorm 56 (Iter (pMul 56 u) k x).1 (Iter (pMul 56 u) k x).2 = pNorm 56 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 56) u x hu k
theorem po_033_pell_orbit_d57 (u x : Int × Int) (hu : pNorm 57 u.1 u.2 = 1) (k : Nat) :
    pNorm 57 (Iter (pMul 57 u) k x).1 (Iter (pMul 57 u) k x).2 = pNorm 57 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 57) u x hu k
theorem po_034_pell_orbit_d58 (u x : Int × Int) (hu : pNorm 58 u.1 u.2 = 1) (k : Nat) :
    pNorm 58 (Iter (pMul 58 u) k x).1 (Iter (pMul 58 u) k x).2 = pNorm 58 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 58) u x hu k
theorem po_035_pell_orbit_d59 (u x : Int × Int) (hu : pNorm 59 u.1 u.2 = 1) (k : Nat) :
    pNorm 59 (Iter (pMul 59 u) k x).1 (Iter (pMul 59 u) k x).2 = pNorm 59 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 59) u x hu k
theorem po_036_pell_orbit_d60 (u x : Int × Int) (hu : pNorm 60 u.1 u.2 = 1) (k : Nat) :
    pNorm 60 (Iter (pMul 60 u) k x).1 (Iter (pMul 60 u) k x).2 = pNorm 60 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 60) u x hu k
theorem po_037_pell_orbit_d61 (u x : Int × Int) (hu : pNorm 61 u.1 u.2 = 1) (k : Nat) :
    pNorm 61 (Iter (pMul 61 u) k x).1 (Iter (pMul 61 u) k x).2 = pNorm 61 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 61) u x hu k
theorem po_038_pell_orbit_d62 (u x : Int × Int) (hu : pNorm 62 u.1 u.2 = 1) (k : Nat) :
    pNorm 62 (Iter (pMul 62 u) k x).1 (Iter (pMul 62 u) k x).2 = pNorm 62 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 62) u x hu k
theorem po_039_pell_orbit_d63 (u x : Int × Int) (hu : pNorm 63 u.1 u.2 = 1) (k : Nat) :
    pNorm 63 (Iter (pMul 63 u) k x).1 (Iter (pMul 63 u) k x).2 = pNorm 63 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 63) u x hu k
theorem po_040_pell_orbit_d64 (u x : Int × Int) (hu : pNorm 64 u.1 u.2 = 1) (k : Nat) :
    pNorm 64 (Iter (pMul 64 u) k x).1 (Iter (pMul 64 u) k x).2 = pNorm 64 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 64) u x hu k
theorem po_041_pell_orbit_d65 (u x : Int × Int) (hu : pNorm 65 u.1 u.2 = 1) (k : Nat) :
    pNorm 65 (Iter (pMul 65 u) k x).1 (Iter (pMul 65 u) k x).2 = pNorm 65 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 65) u x hu k
theorem po_042_pell_orbit_d66 (u x : Int × Int) (hu : pNorm 66 u.1 u.2 = 1) (k : Nat) :
    pNorm 66 (Iter (pMul 66 u) k x).1 (Iter (pMul 66 u) k x).2 = pNorm 66 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 66) u x hu k
theorem po_043_pell_orbit_d67 (u x : Int × Int) (hu : pNorm 67 u.1 u.2 = 1) (k : Nat) :
    pNorm 67 (Iter (pMul 67 u) k x).1 (Iter (pMul 67 u) k x).2 = pNorm 67 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 67) u x hu k
theorem po_044_pell_orbit_d68 (u x : Int × Int) (hu : pNorm 68 u.1 u.2 = 1) (k : Nat) :
    pNorm 68 (Iter (pMul 68 u) k x).1 (Iter (pMul 68 u) k x).2 = pNorm 68 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 68) u x hu k
theorem po_045_pell_orbit_d69 (u x : Int × Int) (hu : pNorm 69 u.1 u.2 = 1) (k : Nat) :
    pNorm 69 (Iter (pMul 69 u) k x).1 (Iter (pMul 69 u) k x).2 = pNorm 69 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 69) u x hu k
theorem po_046_pell_orbit_d70 (u x : Int × Int) (hu : pNorm 70 u.1 u.2 = 1) (k : Nat) :
    pNorm 70 (Iter (pMul 70 u) k x).1 (Iter (pMul 70 u) k x).2 = pNorm 70 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 70) u x hu k
theorem po_047_pell_orbit_d71 (u x : Int × Int) (hu : pNorm 71 u.1 u.2 = 1) (k : Nat) :
    pNorm 71 (Iter (pMul 71 u) k x).1 (Iter (pMul 71 u) k x).2 = pNorm 71 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 71) u x hu k
theorem po_048_pell_orbit_d72 (u x : Int × Int) (hu : pNorm 72 u.1 u.2 = 1) (k : Nat) :
    pNorm 72 (Iter (pMul 72 u) k x).1 (Iter (pMul 72 u) k x).2 = pNorm 72 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 72) u x hu k
theorem po_049_pell_orbit_d73 (u x : Int × Int) (hu : pNorm 73 u.1 u.2 = 1) (k : Nat) :
    pNorm 73 (Iter (pMul 73 u) k x).1 (Iter (pMul 73 u) k x).2 = pNorm 73 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 73) u x hu k
theorem po_050_pell_orbit_d74 (u x : Int × Int) (hu : pNorm 74 u.1 u.2 = 1) (k : Nat) :
    pNorm 74 (Iter (pMul 74 u) k x).1 (Iter (pMul 74 u) k x).2 = pNorm 74 x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid 74) u x hu k
theorem po_051_imag_orbit_dm12 (u x : Int × Int) (hu : pNorm (-12) u.1 u.2 = 1) (k : Nat) :
    pNorm (-12) (Iter (pMul (-12) u) k x).1 (Iter (pMul (-12) u) k x).2 = pNorm (-12) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-12)) u x hu k
theorem po_052_imag_orbit_dm13 (u x : Int × Int) (hu : pNorm (-13) u.1 u.2 = 1) (k : Nat) :
    pNorm (-13) (Iter (pMul (-13) u) k x).1 (Iter (pMul (-13) u) k x).2 = pNorm (-13) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-13)) u x hu k
theorem po_053_imag_orbit_dm14 (u x : Int × Int) (hu : pNorm (-14) u.1 u.2 = 1) (k : Nat) :
    pNorm (-14) (Iter (pMul (-14) u) k x).1 (Iter (pMul (-14) u) k x).2 = pNorm (-14) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-14)) u x hu k
theorem po_054_imag_orbit_dm15 (u x : Int × Int) (hu : pNorm (-15) u.1 u.2 = 1) (k : Nat) :
    pNorm (-15) (Iter (pMul (-15) u) k x).1 (Iter (pMul (-15) u) k x).2 = pNorm (-15) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-15)) u x hu k
theorem po_055_imag_orbit_dm16 (u x : Int × Int) (hu : pNorm (-16) u.1 u.2 = 1) (k : Nat) :
    pNorm (-16) (Iter (pMul (-16) u) k x).1 (Iter (pMul (-16) u) k x).2 = pNorm (-16) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-16)) u x hu k
theorem po_056_imag_orbit_dm17 (u x : Int × Int) (hu : pNorm (-17) u.1 u.2 = 1) (k : Nat) :
    pNorm (-17) (Iter (pMul (-17) u) k x).1 (Iter (pMul (-17) u) k x).2 = pNorm (-17) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-17)) u x hu k
theorem po_057_imag_orbit_dm18 (u x : Int × Int) (hu : pNorm (-18) u.1 u.2 = 1) (k : Nat) :
    pNorm (-18) (Iter (pMul (-18) u) k x).1 (Iter (pMul (-18) u) k x).2 = pNorm (-18) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-18)) u x hu k
theorem po_058_imag_orbit_dm19 (u x : Int × Int) (hu : pNorm (-19) u.1 u.2 = 1) (k : Nat) :
    pNorm (-19) (Iter (pMul (-19) u) k x).1 (Iter (pMul (-19) u) k x).2 = pNorm (-19) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-19)) u x hu k
theorem po_059_imag_orbit_dm20 (u x : Int × Int) (hu : pNorm (-20) u.1 u.2 = 1) (k : Nat) :
    pNorm (-20) (Iter (pMul (-20) u) k x).1 (Iter (pMul (-20) u) k x).2 = pNorm (-20) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-20)) u x hu k
theorem po_060_imag_orbit_dm21 (u x : Int × Int) (hu : pNorm (-21) u.1 u.2 = 1) (k : Nat) :
    pNorm (-21) (Iter (pMul (-21) u) k x).1 (Iter (pMul (-21) u) k x).2 = pNorm (-21) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-21)) u x hu k
theorem po_061_imag_orbit_dm22 (u x : Int × Int) (hu : pNorm (-22) u.1 u.2 = 1) (k : Nat) :
    pNorm (-22) (Iter (pMul (-22) u) k x).1 (Iter (pMul (-22) u) k x).2 = pNorm (-22) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-22)) u x hu k
theorem po_062_imag_orbit_dm23 (u x : Int × Int) (hu : pNorm (-23) u.1 u.2 = 1) (k : Nat) :
    pNorm (-23) (Iter (pMul (-23) u) k x).1 (Iter (pMul (-23) u) k x).2 = pNorm (-23) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-23)) u x hu k
theorem po_063_imag_orbit_dm24 (u x : Int × Int) (hu : pNorm (-24) u.1 u.2 = 1) (k : Nat) :
    pNorm (-24) (Iter (pMul (-24) u) k x).1 (Iter (pMul (-24) u) k x).2 = pNorm (-24) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-24)) u x hu k
theorem po_064_imag_orbit_dm25 (u x : Int × Int) (hu : pNorm (-25) u.1 u.2 = 1) (k : Nat) :
    pNorm (-25) (Iter (pMul (-25) u) k x).1 (Iter (pMul (-25) u) k x).2 = pNorm (-25) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-25)) u x hu k
theorem po_065_imag_orbit_dm26 (u x : Int × Int) (hu : pNorm (-26) u.1 u.2 = 1) (k : Nat) :
    pNorm (-26) (Iter (pMul (-26) u) k x).1 (Iter (pMul (-26) u) k x).2 = pNorm (-26) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-26)) u x hu k
theorem po_066_imag_orbit_dm27 (u x : Int × Int) (hu : pNorm (-27) u.1 u.2 = 1) (k : Nat) :
    pNorm (-27) (Iter (pMul (-27) u) k x).1 (Iter (pMul (-27) u) k x).2 = pNorm (-27) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-27)) u x hu k
theorem po_067_imag_orbit_dm28 (u x : Int × Int) (hu : pNorm (-28) u.1 u.2 = 1) (k : Nat) :
    pNorm (-28) (Iter (pMul (-28) u) k x).1 (Iter (pMul (-28) u) k x).2 = pNorm (-28) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-28)) u x hu k
theorem po_068_imag_orbit_dm29 (u x : Int × Int) (hu : pNorm (-29) u.1 u.2 = 1) (k : Nat) :
    pNorm (-29) (Iter (pMul (-29) u) k x).1 (Iter (pMul (-29) u) k x).2 = pNorm (-29) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-29)) u x hu k
theorem po_069_imag_orbit_dm30 (u x : Int × Int) (hu : pNorm (-30) u.1 u.2 = 1) (k : Nat) :
    pNorm (-30) (Iter (pMul (-30) u) k x).1 (Iter (pMul (-30) u) k x).2 = pNorm (-30) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-30)) u x hu k
theorem po_070_imag_orbit_dm31 (u x : Int × Int) (hu : pNorm (-31) u.1 u.2 = 1) (k : Nat) :
    pNorm (-31) (Iter (pMul (-31) u) k x).1 (Iter (pMul (-31) u) k x).2 = pNorm (-31) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-31)) u x hu k
theorem po_071_imag_orbit_dm32 (u x : Int × Int) (hu : pNorm (-32) u.1 u.2 = 1) (k : Nat) :
    pNorm (-32) (Iter (pMul (-32) u) k x).1 (Iter (pMul (-32) u) k x).2 = pNorm (-32) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-32)) u x hu k
theorem po_072_imag_orbit_dm33 (u x : Int × Int) (hu : pNorm (-33) u.1 u.2 = 1) (k : Nat) :
    pNorm (-33) (Iter (pMul (-33) u) k x).1 (Iter (pMul (-33) u) k x).2 = pNorm (-33) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-33)) u x hu k
theorem po_073_imag_orbit_dm34 (u x : Int × Int) (hu : pNorm (-34) u.1 u.2 = 1) (k : Nat) :
    pNorm (-34) (Iter (pMul (-34) u) k x).1 (Iter (pMul (-34) u) k x).2 = pNorm (-34) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-34)) u x hu k
theorem po_074_imag_orbit_dm35 (u x : Int × Int) (hu : pNorm (-35) u.1 u.2 = 1) (k : Nat) :
    pNorm (-35) (Iter (pMul (-35) u) k x).1 (Iter (pMul (-35) u) k x).2 = pNorm (-35) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-35)) u x hu k
theorem po_075_imag_orbit_dm36 (u x : Int × Int) (hu : pNorm (-36) u.1 u.2 = 1) (k : Nat) :
    pNorm (-36) (Iter (pMul (-36) u) k x).1 (Iter (pMul (-36) u) k x).2 = pNorm (-36) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-36)) u x hu k
theorem po_076_imag_orbit_dm37 (u x : Int × Int) (hu : pNorm (-37) u.1 u.2 = 1) (k : Nat) :
    pNorm (-37) (Iter (pMul (-37) u) k x).1 (Iter (pMul (-37) u) k x).2 = pNorm (-37) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-37)) u x hu k
theorem po_077_imag_orbit_dm38 (u x : Int × Int) (hu : pNorm (-38) u.1 u.2 = 1) (k : Nat) :
    pNorm (-38) (Iter (pMul (-38) u) k x).1 (Iter (pMul (-38) u) k x).2 = pNorm (-38) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-38)) u x hu k
theorem po_078_imag_orbit_dm39 (u x : Int × Int) (hu : pNorm (-39) u.1 u.2 = 1) (k : Nat) :
    pNorm (-39) (Iter (pMul (-39) u) k x).1 (Iter (pMul (-39) u) k x).2 = pNorm (-39) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-39)) u x hu k
theorem po_079_imag_orbit_dm40 (u x : Int × Int) (hu : pNorm (-40) u.1 u.2 = 1) (k : Nat) :
    pNorm (-40) (Iter (pMul (-40) u) k x).1 (Iter (pMul (-40) u) k x).2 = pNorm (-40) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-40)) u x hu k
theorem po_080_imag_orbit_dm41 (u x : Int × Int) (hu : pNorm (-41) u.1 u.2 = 1) (k : Nat) :
    pNorm (-41) (Iter (pMul (-41) u) k x).1 (Iter (pMul (-41) u) k x).2 = pNorm (-41) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-41)) u x hu k
theorem po_081_imag_orbit_dm42 (u x : Int × Int) (hu : pNorm (-42) u.1 u.2 = 1) (k : Nat) :
    pNorm (-42) (Iter (pMul (-42) u) k x).1 (Iter (pMul (-42) u) k x).2 = pNorm (-42) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-42)) u x hu k
theorem po_082_imag_orbit_dm43 (u x : Int × Int) (hu : pNorm (-43) u.1 u.2 = 1) (k : Nat) :
    pNorm (-43) (Iter (pMul (-43) u) k x).1 (Iter (pMul (-43) u) k x).2 = pNorm (-43) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-43)) u x hu k
theorem po_083_imag_orbit_dm44 (u x : Int × Int) (hu : pNorm (-44) u.1 u.2 = 1) (k : Nat) :
    pNorm (-44) (Iter (pMul (-44) u) k x).1 (Iter (pMul (-44) u) k x).2 = pNorm (-44) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-44)) u x hu k
theorem po_084_imag_orbit_dm45 (u x : Int × Int) (hu : pNorm (-45) u.1 u.2 = 1) (k : Nat) :
    pNorm (-45) (Iter (pMul (-45) u) k x).1 (Iter (pMul (-45) u) k x).2 = pNorm (-45) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-45)) u x hu k
theorem po_085_imag_orbit_dm46 (u x : Int × Int) (hu : pNorm (-46) u.1 u.2 = 1) (k : Nat) :
    pNorm (-46) (Iter (pMul (-46) u) k x).1 (Iter (pMul (-46) u) k x).2 = pNorm (-46) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-46)) u x hu k
theorem po_086_imag_orbit_dm47 (u x : Int × Int) (hu : pNorm (-47) u.1 u.2 = 1) (k : Nat) :
    pNorm (-47) (Iter (pMul (-47) u) k x).1 (Iter (pMul (-47) u) k x).2 = pNorm (-47) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-47)) u x hu k
theorem po_087_imag_orbit_dm48 (u x : Int × Int) (hu : pNorm (-48) u.1 u.2 = 1) (k : Nat) :
    pNorm (-48) (Iter (pMul (-48) u) k x).1 (Iter (pMul (-48) u) k x).2 = pNorm (-48) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-48)) u x hu k
theorem po_088_imag_orbit_dm49 (u x : Int × Int) (hu : pNorm (-49) u.1 u.2 = 1) (k : Nat) :
    pNorm (-49) (Iter (pMul (-49) u) k x).1 (Iter (pMul (-49) u) k x).2 = pNorm (-49) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-49)) u x hu k
theorem po_089_imag_orbit_dm50 (u x : Int × Int) (hu : pNorm (-50) u.1 u.2 = 1) (k : Nat) :
    pNorm (-50) (Iter (pMul (-50) u) k x).1 (Iter (pMul (-50) u) k x).2 = pNorm (-50) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-50)) u x hu k
theorem po_090_imag_orbit_dm51 (u x : Int × Int) (hu : pNorm (-51) u.1 u.2 = 1) (k : Nat) :
    pNorm (-51) (Iter (pMul (-51) u) k x).1 (Iter (pMul (-51) u) k x).2 = pNorm (-51) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-51)) u x hu k
theorem po_091_imag_orbit_dm52 (u x : Int × Int) (hu : pNorm (-52) u.1 u.2 = 1) (k : Nat) :
    pNorm (-52) (Iter (pMul (-52) u) k x).1 (Iter (pMul (-52) u) k x).2 = pNorm (-52) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-52)) u x hu k
theorem po_092_imag_orbit_dm53 (u x : Int × Int) (hu : pNorm (-53) u.1 u.2 = 1) (k : Nat) :
    pNorm (-53) (Iter (pMul (-53) u) k x).1 (Iter (pMul (-53) u) k x).2 = pNorm (-53) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-53)) u x hu k
theorem po_093_imag_orbit_dm54 (u x : Int × Int) (hu : pNorm (-54) u.1 u.2 = 1) (k : Nat) :
    pNorm (-54) (Iter (pMul (-54) u) k x).1 (Iter (pMul (-54) u) k x).2 = pNorm (-54) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-54)) u x hu k
theorem po_094_imag_orbit_dm55 (u x : Int × Int) (hu : pNorm (-55) u.1 u.2 = 1) (k : Nat) :
    pNorm (-55) (Iter (pMul (-55) u) k x).1 (Iter (pMul (-55) u) k x).2 = pNorm (-55) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-55)) u x hu k
theorem po_095_imag_orbit_dm56 (u x : Int × Int) (hu : pNorm (-56) u.1 u.2 = 1) (k : Nat) :
    pNorm (-56) (Iter (pMul (-56) u) k x).1 (Iter (pMul (-56) u) k x).2 = pNorm (-56) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-56)) u x hu k
theorem po_096_imag_orbit_dm57 (u x : Int × Int) (hu : pNorm (-57) u.1 u.2 = 1) (k : Nat) :
    pNorm (-57) (Iter (pMul (-57) u) k x).1 (Iter (pMul (-57) u) k x).2 = pNorm (-57) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-57)) u x hu k
theorem po_097_imag_orbit_dm58 (u x : Int × Int) (hu : pNorm (-58) u.1 u.2 = 1) (k : Nat) :
    pNorm (-58) (Iter (pMul (-58) u) k x).1 (Iter (pMul (-58) u) k x).2 = pNorm (-58) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-58)) u x hu k
theorem po_098_imag_orbit_dm59 (u x : Int × Int) (hu : pNorm (-59) u.1 u.2 = 1) (k : Nat) :
    pNorm (-59) (Iter (pMul (-59) u) k x).1 (Iter (pMul (-59) u) k x).2 = pNorm (-59) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-59)) u x hu k
theorem po_099_imag_orbit_dm60 (u x : Int × Int) (hu : pNorm (-60) u.1 u.2 = 1) (k : Nat) :
    pNorm (-60) (Iter (pMul (-60) u) k x).1 (Iter (pMul (-60) u) k x).2 = pNorm (-60) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-60)) u x hu k
theorem po_100_imag_orbit_dm61 (u x : Int × Int) (hu : pNorm (-61) u.1 u.2 = 1) (k : Nat) :
    pNorm (-61) (Iter (pMul (-61) u) k x).1 (Iter (pMul (-61) u) k x).2 = pNorm (-61) x.1 x.2 :=
  MonoidInvariant.iter_unit_preserves_norm (pMonoid (-61)) u x hu k
end MinedFam27PellOrbits
