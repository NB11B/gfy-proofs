import DTBRCore
import AdapterLattice
namespace MinedFam23ClosureGalois
open DTBRCore AdapterLattice
def ceilMod (k : Nat) (n : Nat) : Nat := ((n + k - 1) / k) * k
def ceilModClosure (k : Nat) (hk : 0 < k) : ClosureOp Nat (fun a b => a ≤ b) where
  cl := ceilMod k
  extensive := fun n => by
    unfold ceilMod
    have hdm := Nat.div_add_mod (n + k - 1) k
    have hml := Nat.mod_lt (n + k - 1) hk
    have hcomm := Nat.mul_comm k ((n + k - 1) / k)
    omega
  monotone := fun a b h => by
    unfold ceilMod
    exact Nat.mul_le_mul_right k (Nat.div_le_div_right (by omega))
  idempotent := fun n => by
    unfold ceilMod
    have hq : ((n + k - 1) / k * k + k - 1) / k = (n + k - 1) / k := by
      have h1 : (n + k - 1) / k * k + (k - 1) = (n + k - 1) / k * k + k - 1 := by omega
      rw [← h1, Nat.mul_comm ((n + k - 1) / k) k, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.add_zero]
    rw [hq]

theorem cg_001_ceilmod_2_idemp (n : Nat) : ceilMod 2 (ceilMod 2 n) = ceilMod 2 n := closure_image_is_fixed_point (ceilModClosure 2 (by decide)) n
theorem cg_002_ceilmod_3_idemp (n : Nat) : ceilMod 3 (ceilMod 3 n) = ceilMod 3 n := closure_image_is_fixed_point (ceilModClosure 3 (by decide)) n
theorem cg_003_ceilmod_4_idemp (n : Nat) : ceilMod 4 (ceilMod 4 n) = ceilMod 4 n := closure_image_is_fixed_point (ceilModClosure 4 (by decide)) n
theorem cg_004_ceilmod_5_idemp (n : Nat) : ceilMod 5 (ceilMod 5 n) = ceilMod 5 n := closure_image_is_fixed_point (ceilModClosure 5 (by decide)) n
theorem cg_005_ceilmod_6_idemp (n : Nat) : ceilMod 6 (ceilMod 6 n) = ceilMod 6 n := closure_image_is_fixed_point (ceilModClosure 6 (by decide)) n
theorem cg_006_ceilmod_7_idemp (n : Nat) : ceilMod 7 (ceilMod 7 n) = ceilMod 7 n := closure_image_is_fixed_point (ceilModClosure 7 (by decide)) n
theorem cg_007_ceilmod_8_idemp (n : Nat) : ceilMod 8 (ceilMod 8 n) = ceilMod 8 n := closure_image_is_fixed_point (ceilModClosure 8 (by decide)) n
theorem cg_008_ceilmod_9_idemp (n : Nat) : ceilMod 9 (ceilMod 9 n) = ceilMod 9 n := closure_image_is_fixed_point (ceilModClosure 9 (by decide)) n
theorem cg_009_ceilmod_10_idemp (n : Nat) : ceilMod 10 (ceilMod 10 n) = ceilMod 10 n := closure_image_is_fixed_point (ceilModClosure 10 (by decide)) n
theorem cg_010_ceilmod_11_idemp (n : Nat) : ceilMod 11 (ceilMod 11 n) = ceilMod 11 n := closure_image_is_fixed_point (ceilModClosure 11 (by decide)) n
theorem cg_011_ceilmod_12_idemp (n : Nat) : ceilMod 12 (ceilMod 12 n) = ceilMod 12 n := closure_image_is_fixed_point (ceilModClosure 12 (by decide)) n
theorem cg_012_ceilmod_13_idemp (n : Nat) : ceilMod 13 (ceilMod 13 n) = ceilMod 13 n := closure_image_is_fixed_point (ceilModClosure 13 (by decide)) n
theorem cg_013_ceilmod_14_idemp (n : Nat) : ceilMod 14 (ceilMod 14 n) = ceilMod 14 n := closure_image_is_fixed_point (ceilModClosure 14 (by decide)) n
theorem cg_014_ceilmod_15_idemp (n : Nat) : ceilMod 15 (ceilMod 15 n) = ceilMod 15 n := closure_image_is_fixed_point (ceilModClosure 15 (by decide)) n
theorem cg_015_ceilmod_16_idemp (n : Nat) : ceilMod 16 (ceilMod 16 n) = ceilMod 16 n := closure_image_is_fixed_point (ceilModClosure 16 (by decide)) n
theorem cg_016_ceilmod_17_idemp (n : Nat) : ceilMod 17 (ceilMod 17 n) = ceilMod 17 n := closure_image_is_fixed_point (ceilModClosure 17 (by decide)) n
theorem cg_017_ceilmod_18_idemp (n : Nat) : ceilMod 18 (ceilMod 18 n) = ceilMod 18 n := closure_image_is_fixed_point (ceilModClosure 18 (by decide)) n
theorem cg_018_ceilmod_19_idemp (n : Nat) : ceilMod 19 (ceilMod 19 n) = ceilMod 19 n := closure_image_is_fixed_point (ceilModClosure 19 (by decide)) n
theorem cg_019_ceilmod_20_idemp (n : Nat) : ceilMod 20 (ceilMod 20 n) = ceilMod 20 n := closure_image_is_fixed_point (ceilModClosure 20 (by decide)) n
theorem cg_020_ceilmod_21_idemp (n : Nat) : ceilMod 21 (ceilMod 21 n) = ceilMod 21 n := closure_image_is_fixed_point (ceilModClosure 21 (by decide)) n
theorem cg_021_ceilmod_22_idemp (n : Nat) : ceilMod 22 (ceilMod 22 n) = ceilMod 22 n := closure_image_is_fixed_point (ceilModClosure 22 (by decide)) n
theorem cg_022_ceilmod_23_idemp (n : Nat) : ceilMod 23 (ceilMod 23 n) = ceilMod 23 n := closure_image_is_fixed_point (ceilModClosure 23 (by decide)) n
theorem cg_023_ceilmod_24_idemp (n : Nat) : ceilMod 24 (ceilMod 24 n) = ceilMod 24 n := closure_image_is_fixed_point (ceilModClosure 24 (by decide)) n
theorem cg_024_ceilmod_25_idemp (n : Nat) : ceilMod 25 (ceilMod 25 n) = ceilMod 25 n := closure_image_is_fixed_point (ceilModClosure 25 (by decide)) n
theorem cg_025_ceilmod_26_idemp (n : Nat) : ceilMod 26 (ceilMod 26 n) = ceilMod 26 n := closure_image_is_fixed_point (ceilModClosure 26 (by decide)) n
theorem cg_026_ceilmod_27_idemp (n : Nat) : ceilMod 27 (ceilMod 27 n) = ceilMod 27 n := closure_image_is_fixed_point (ceilModClosure 27 (by decide)) n
theorem cg_027_ceilmod_28_idemp (n : Nat) : ceilMod 28 (ceilMod 28 n) = ceilMod 28 n := closure_image_is_fixed_point (ceilModClosure 28 (by decide)) n
theorem cg_028_ceilmod_29_idemp (n : Nat) : ceilMod 29 (ceilMod 29 n) = ceilMod 29 n := closure_image_is_fixed_point (ceilModClosure 29 (by decide)) n
theorem cg_029_ceilmod_30_idemp (n : Nat) : ceilMod 30 (ceilMod 30 n) = ceilMod 30 n := closure_image_is_fixed_point (ceilModClosure 30 (by decide)) n
theorem cg_030_ceilmod_31_idemp (n : Nat) : ceilMod 31 (ceilMod 31 n) = ceilMod 31 n := closure_image_is_fixed_point (ceilModClosure 31 (by decide)) n
theorem cg_031_ceilmod_32_idemp (n : Nat) : ceilMod 32 (ceilMod 32 n) = ceilMod 32 n := closure_image_is_fixed_point (ceilModClosure 32 (by decide)) n
theorem cg_032_ceilmod_33_idemp (n : Nat) : ceilMod 33 (ceilMod 33 n) = ceilMod 33 n := closure_image_is_fixed_point (ceilModClosure 33 (by decide)) n
theorem cg_033_ceilmod_34_idemp (n : Nat) : ceilMod 34 (ceilMod 34 n) = ceilMod 34 n := closure_image_is_fixed_point (ceilModClosure 34 (by decide)) n
theorem cg_034_ceilmod_35_idemp (n : Nat) : ceilMod 35 (ceilMod 35 n) = ceilMod 35 n := closure_image_is_fixed_point (ceilModClosure 35 (by decide)) n
theorem cg_035_ceilmod_36_idemp (n : Nat) : ceilMod 36 (ceilMod 36 n) = ceilMod 36 n := closure_image_is_fixed_point (ceilModClosure 36 (by decide)) n
theorem cg_036_ceilmod_37_idemp (n : Nat) : ceilMod 37 (ceilMod 37 n) = ceilMod 37 n := closure_image_is_fixed_point (ceilModClosure 37 (by decide)) n
theorem cg_037_ceilmod_38_idemp (n : Nat) : ceilMod 38 (ceilMod 38 n) = ceilMod 38 n := closure_image_is_fixed_point (ceilModClosure 38 (by decide)) n
theorem cg_038_ceilmod_39_idemp (n : Nat) : ceilMod 39 (ceilMod 39 n) = ceilMod 39 n := closure_image_is_fixed_point (ceilModClosure 39 (by decide)) n
theorem cg_039_ceilmod_40_idemp (n : Nat) : ceilMod 40 (ceilMod 40 n) = ceilMod 40 n := closure_image_is_fixed_point (ceilModClosure 40 (by decide)) n
theorem cg_040_ceilmod_41_idemp (n : Nat) : ceilMod 41 (ceilMod 41 n) = ceilMod 41 n := closure_image_is_fixed_point (ceilModClosure 41 (by decide)) n
theorem cg_041_ceilmod_42_idemp (n : Nat) : ceilMod 42 (ceilMod 42 n) = ceilMod 42 n := closure_image_is_fixed_point (ceilModClosure 42 (by decide)) n
theorem cg_042_ceilmod_43_idemp (n : Nat) : ceilMod 43 (ceilMod 43 n) = ceilMod 43 n := closure_image_is_fixed_point (ceilModClosure 43 (by decide)) n
theorem cg_043_ceilmod_44_idemp (n : Nat) : ceilMod 44 (ceilMod 44 n) = ceilMod 44 n := closure_image_is_fixed_point (ceilModClosure 44 (by decide)) n
theorem cg_044_ceilmod_45_idemp (n : Nat) : ceilMod 45 (ceilMod 45 n) = ceilMod 45 n := closure_image_is_fixed_point (ceilModClosure 45 (by decide)) n
theorem cg_045_ceilmod_46_idemp (n : Nat) : ceilMod 46 (ceilMod 46 n) = ceilMod 46 n := closure_image_is_fixed_point (ceilModClosure 46 (by decide)) n
theorem cg_046_ceilmod_47_idemp (n : Nat) : ceilMod 47 (ceilMod 47 n) = ceilMod 47 n := closure_image_is_fixed_point (ceilModClosure 47 (by decide)) n
theorem cg_047_ceilmod_48_idemp (n : Nat) : ceilMod 48 (ceilMod 48 n) = ceilMod 48 n := closure_image_is_fixed_point (ceilModClosure 48 (by decide)) n
theorem cg_048_ceilmod_49_idemp (n : Nat) : ceilMod 49 (ceilMod 49 n) = ceilMod 49 n := closure_image_is_fixed_point (ceilModClosure 49 (by decide)) n
theorem cg_049_ceilmod_50_idemp (n : Nat) : ceilMod 50 (ceilMod 50 n) = ceilMod 50 n := closure_image_is_fixed_point (ceilModClosure 50 (by decide)) n
theorem cg_050_ceilmod_51_idemp (n : Nat) : ceilMod 51 (ceilMod 51 n) = ceilMod 51 n := closure_image_is_fixed_point (ceilModClosure 51 (by decide)) n
theorem cg_051_ceilmod_2_ext (n : Nat) : n ≤ ceilMod 2 n := (ceilModClosure 2 (by decide)).extensive n
theorem cg_052_ceilmod_3_ext (n : Nat) : n ≤ ceilMod 3 n := (ceilModClosure 3 (by decide)).extensive n
theorem cg_053_ceilmod_4_ext (n : Nat) : n ≤ ceilMod 4 n := (ceilModClosure 4 (by decide)).extensive n
theorem cg_054_ceilmod_5_ext (n : Nat) : n ≤ ceilMod 5 n := (ceilModClosure 5 (by decide)).extensive n
theorem cg_055_ceilmod_6_ext (n : Nat) : n ≤ ceilMod 6 n := (ceilModClosure 6 (by decide)).extensive n
theorem cg_056_ceilmod_7_ext (n : Nat) : n ≤ ceilMod 7 n := (ceilModClosure 7 (by decide)).extensive n
theorem cg_057_ceilmod_8_ext (n : Nat) : n ≤ ceilMod 8 n := (ceilModClosure 8 (by decide)).extensive n
theorem cg_058_ceilmod_9_ext (n : Nat) : n ≤ ceilMod 9 n := (ceilModClosure 9 (by decide)).extensive n
theorem cg_059_ceilmod_10_ext (n : Nat) : n ≤ ceilMod 10 n := (ceilModClosure 10 (by decide)).extensive n
theorem cg_060_ceilmod_11_ext (n : Nat) : n ≤ ceilMod 11 n := (ceilModClosure 11 (by decide)).extensive n
theorem cg_061_ceilmod_12_ext (n : Nat) : n ≤ ceilMod 12 n := (ceilModClosure 12 (by decide)).extensive n
theorem cg_062_ceilmod_13_ext (n : Nat) : n ≤ ceilMod 13 n := (ceilModClosure 13 (by decide)).extensive n
theorem cg_063_ceilmod_14_ext (n : Nat) : n ≤ ceilMod 14 n := (ceilModClosure 14 (by decide)).extensive n
theorem cg_064_ceilmod_15_ext (n : Nat) : n ≤ ceilMod 15 n := (ceilModClosure 15 (by decide)).extensive n
theorem cg_065_ceilmod_16_ext (n : Nat) : n ≤ ceilMod 16 n := (ceilModClosure 16 (by decide)).extensive n
theorem cg_066_ceilmod_17_ext (n : Nat) : n ≤ ceilMod 17 n := (ceilModClosure 17 (by decide)).extensive n
theorem cg_067_ceilmod_18_ext (n : Nat) : n ≤ ceilMod 18 n := (ceilModClosure 18 (by decide)).extensive n
theorem cg_068_ceilmod_19_ext (n : Nat) : n ≤ ceilMod 19 n := (ceilModClosure 19 (by decide)).extensive n
theorem cg_069_ceilmod_20_ext (n : Nat) : n ≤ ceilMod 20 n := (ceilModClosure 20 (by decide)).extensive n
theorem cg_070_ceilmod_21_ext (n : Nat) : n ≤ ceilMod 21 n := (ceilModClosure 21 (by decide)).extensive n
theorem cg_071_ceilmod_22_ext (n : Nat) : n ≤ ceilMod 22 n := (ceilModClosure 22 (by decide)).extensive n
theorem cg_072_ceilmod_23_ext (n : Nat) : n ≤ ceilMod 23 n := (ceilModClosure 23 (by decide)).extensive n
theorem cg_073_ceilmod_24_ext (n : Nat) : n ≤ ceilMod 24 n := (ceilModClosure 24 (by decide)).extensive n
theorem cg_074_ceilmod_25_ext (n : Nat) : n ≤ ceilMod 25 n := (ceilModClosure 25 (by decide)).extensive n
theorem cg_075_ceilmod_26_ext (n : Nat) : n ≤ ceilMod 26 n := (ceilModClosure 26 (by decide)).extensive n
theorem cg_076_ceilmod_27_ext (n : Nat) : n ≤ ceilMod 27 n := (ceilModClosure 27 (by decide)).extensive n
theorem cg_077_ceilmod_28_ext (n : Nat) : n ≤ ceilMod 28 n := (ceilModClosure 28 (by decide)).extensive n
theorem cg_078_ceilmod_29_ext (n : Nat) : n ≤ ceilMod 29 n := (ceilModClosure 29 (by decide)).extensive n
theorem cg_079_ceilmod_30_ext (n : Nat) : n ≤ ceilMod 30 n := (ceilModClosure 30 (by decide)).extensive n
theorem cg_080_ceilmod_31_ext (n : Nat) : n ≤ ceilMod 31 n := (ceilModClosure 31 (by decide)).extensive n
theorem cg_081_ceilmod_32_ext (n : Nat) : n ≤ ceilMod 32 n := (ceilModClosure 32 (by decide)).extensive n
theorem cg_082_ceilmod_33_ext (n : Nat) : n ≤ ceilMod 33 n := (ceilModClosure 33 (by decide)).extensive n
theorem cg_083_ceilmod_34_ext (n : Nat) : n ≤ ceilMod 34 n := (ceilModClosure 34 (by decide)).extensive n
theorem cg_084_ceilmod_35_ext (n : Nat) : n ≤ ceilMod 35 n := (ceilModClosure 35 (by decide)).extensive n
theorem cg_085_ceilmod_36_ext (n : Nat) : n ≤ ceilMod 36 n := (ceilModClosure 36 (by decide)).extensive n
theorem cg_086_ceilmod_37_ext (n : Nat) : n ≤ ceilMod 37 n := (ceilModClosure 37 (by decide)).extensive n
theorem cg_087_ceilmod_38_ext (n : Nat) : n ≤ ceilMod 38 n := (ceilModClosure 38 (by decide)).extensive n
theorem cg_088_ceilmod_39_ext (n : Nat) : n ≤ ceilMod 39 n := (ceilModClosure 39 (by decide)).extensive n
theorem cg_089_ceilmod_40_ext (n : Nat) : n ≤ ceilMod 40 n := (ceilModClosure 40 (by decide)).extensive n
theorem cg_090_ceilmod_41_ext (n : Nat) : n ≤ ceilMod 41 n := (ceilModClosure 41 (by decide)).extensive n
theorem cg_091_ceilmod_42_ext (n : Nat) : n ≤ ceilMod 42 n := (ceilModClosure 42 (by decide)).extensive n
theorem cg_092_ceilmod_43_ext (n : Nat) : n ≤ ceilMod 43 n := (ceilModClosure 43 (by decide)).extensive n
theorem cg_093_ceilmod_44_ext (n : Nat) : n ≤ ceilMod 44 n := (ceilModClosure 44 (by decide)).extensive n
theorem cg_094_ceilmod_45_ext (n : Nat) : n ≤ ceilMod 45 n := (ceilModClosure 45 (by decide)).extensive n
theorem cg_095_ceilmod_46_ext (n : Nat) : n ≤ ceilMod 46 n := (ceilModClosure 46 (by decide)).extensive n
theorem cg_096_ceilmod_47_ext (n : Nat) : n ≤ ceilMod 47 n := (ceilModClosure 47 (by decide)).extensive n
theorem cg_097_ceilmod_48_ext (n : Nat) : n ≤ ceilMod 48 n := (ceilModClosure 48 (by decide)).extensive n
theorem cg_098_ceilmod_49_ext (n : Nat) : n ≤ ceilMod 49 n := (ceilModClosure 49 (by decide)).extensive n
theorem cg_099_ceilmod_50_ext (n : Nat) : n ≤ ceilMod 50 n := (ceilModClosure 50 (by decide)).extensive n
theorem cg_100_ceilmod_51_ext (n : Nat) : n ≤ ceilMod 51 n := (ceilModClosure 51 (by decide)).extensive n
end MinedFam23ClosureGalois
