import DTBRCore
namespace MinedFam35MobiusFunction
open DTBRCore
def muSqFree (n : Nat) : Int :=
  let rec go (d tmp : Nat) (cnt : Nat) (fuel : Nat) : Int :=
    match fuel with
    | 0 => if tmp > 1 then (if (cnt + 1) % 2 == 1 then -1 else 1) else (if cnt % 2 == 1 then -1 else 1)
    | fuel' + 1 =>
      if d * d > tmp then (if tmp > 1 then (if (cnt + 1) % 2 == 1 then -1 else 1) else (if cnt % 2 == 1 then -1 else 1))
      else if tmp % d == 0 then
        let t' := tmp / d
        if t' % d == 0 then 0 else go (d + 1) t' (cnt + 1) fuel'
      else go (d + 1) tmp cnt fuel'
  if n == 0 then 0 else go 2 n 0 n

theorem mu_001_mobius_1 : muSqFree 1 = 1 := by decide
theorem mu_002_mobius_2 : muSqFree 2 = (-1) := by decide
theorem mu_003_mobius_3 : muSqFree 3 = (-1) := by decide
theorem mu_004_mobius_4 : muSqFree 4 = 0 := by decide
theorem mu_005_mobius_5 : muSqFree 5 = (-1) := by decide
theorem mu_006_mobius_6 : muSqFree 6 = 1 := by decide
theorem mu_007_mobius_7 : muSqFree 7 = (-1) := by decide
theorem mu_008_mobius_8 : muSqFree 8 = 0 := by decide
theorem mu_009_mobius_9 : muSqFree 9 = 0 := by decide
theorem mu_010_mobius_10 : muSqFree 10 = 1 := by decide
theorem mu_011_mobius_11 : muSqFree 11 = (-1) := by decide
theorem mu_012_mobius_12 : muSqFree 12 = 0 := by decide
theorem mu_013_mobius_13 : muSqFree 13 = (-1) := by decide
theorem mu_014_mobius_14 : muSqFree 14 = 1 := by decide
theorem mu_015_mobius_15 : muSqFree 15 = 1 := by decide
theorem mu_016_mobius_16 : muSqFree 16 = 0 := by decide
theorem mu_017_mobius_17 : muSqFree 17 = (-1) := by decide
theorem mu_018_mobius_18 : muSqFree 18 = 0 := by decide
theorem mu_019_mobius_19 : muSqFree 19 = (-1) := by decide
theorem mu_020_mobius_20 : muSqFree 20 = 0 := by decide
theorem mu_021_mobius_21 : muSqFree 21 = 1 := by decide
theorem mu_022_mobius_22 : muSqFree 22 = 1 := by decide
theorem mu_023_mobius_23 : muSqFree 23 = (-1) := by decide
theorem mu_024_mobius_24 : muSqFree 24 = 0 := by decide
theorem mu_025_mobius_25 : muSqFree 25 = 0 := by decide
theorem mu_026_mobius_26 : muSqFree 26 = 1 := by decide
theorem mu_027_mobius_27 : muSqFree 27 = 0 := by decide
theorem mu_028_mobius_28 : muSqFree 28 = 0 := by decide
theorem mu_029_mobius_29 : muSqFree 29 = (-1) := by decide
theorem mu_030_mobius_30 : muSqFree 30 = (-1) := by decide
theorem mu_031_mobius_31 : muSqFree 31 = (-1) := by decide
theorem mu_032_mobius_32 : muSqFree 32 = 0 := by decide
theorem mu_033_mobius_33 : muSqFree 33 = 1 := by decide
theorem mu_034_mobius_34 : muSqFree 34 = 1 := by decide
theorem mu_035_mobius_35 : muSqFree 35 = 1 := by decide
theorem mu_036_mobius_36 : muSqFree 36 = 0 := by decide
theorem mu_037_mobius_37 : muSqFree 37 = (-1) := by decide
theorem mu_038_mobius_38 : muSqFree 38 = 1 := by decide
theorem mu_039_mobius_39 : muSqFree 39 = 1 := by decide
theorem mu_040_mobius_40 : muSqFree 40 = 0 := by decide
theorem mu_041_mobius_41 : muSqFree 41 = (-1) := by decide
theorem mu_042_mobius_42 : muSqFree 42 = (-1) := by decide
theorem mu_043_mobius_43 : muSqFree 43 = (-1) := by decide
theorem mu_044_mobius_44 : muSqFree 44 = 0 := by decide
theorem mu_045_mobius_45 : muSqFree 45 = 0 := by decide
theorem mu_046_mobius_46 : muSqFree 46 = 1 := by decide
theorem mu_047_mobius_47 : muSqFree 47 = (-1) := by decide
theorem mu_048_mobius_48 : muSqFree 48 = 0 := by decide
theorem mu_049_mobius_49 : muSqFree 49 = 0 := by decide
theorem mu_050_mobius_50 : muSqFree 50 = 0 := by decide
theorem mu_051_mobius_51 : muSqFree 51 = 1 := by decide
theorem mu_052_mobius_52 : muSqFree 52 = 0 := by decide
theorem mu_053_mobius_53 : muSqFree 53 = (-1) := by decide
theorem mu_054_mobius_54 : muSqFree 54 = 0 := by decide
theorem mu_055_mobius_55 : muSqFree 55 = 1 := by decide
theorem mu_056_mobius_56 : muSqFree 56 = 0 := by decide
theorem mu_057_mobius_57 : muSqFree 57 = 1 := by decide
theorem mu_058_mobius_58 : muSqFree 58 = 1 := by decide
theorem mu_059_mobius_59 : muSqFree 59 = (-1) := by decide
theorem mu_060_mobius_60 : muSqFree 60 = 0 := by decide
theorem mu_061_mobius_61 : muSqFree 61 = (-1) := by decide
theorem mu_062_mobius_62 : muSqFree 62 = 1 := by decide
theorem mu_063_mobius_63 : muSqFree 63 = 0 := by decide
theorem mu_064_mobius_64 : muSqFree 64 = 0 := by decide
theorem mu_065_mobius_65 : muSqFree 65 = 1 := by decide
theorem mu_066_mobius_66 : muSqFree 66 = (-1) := by decide
theorem mu_067_mobius_67 : muSqFree 67 = (-1) := by decide
theorem mu_068_mobius_68 : muSqFree 68 = 0 := by decide
theorem mu_069_mobius_69 : muSqFree 69 = 1 := by decide
theorem mu_070_mobius_70 : muSqFree 70 = (-1) := by decide
theorem mu_071_mobius_71 : muSqFree 71 = (-1) := by decide
theorem mu_072_mobius_72 : muSqFree 72 = 0 := by decide
theorem mu_073_mobius_73 : muSqFree 73 = (-1) := by decide
theorem mu_074_mobius_74 : muSqFree 74 = 1 := by decide
theorem mu_075_mobius_75 : muSqFree 75 = 0 := by decide
theorem mu_076_mobius_76 : muSqFree 76 = 0 := by decide
theorem mu_077_mobius_77 : muSqFree 77 = 1 := by decide
theorem mu_078_mobius_78 : muSqFree 78 = (-1) := by decide
theorem mu_079_mobius_79 : muSqFree 79 = (-1) := by decide
theorem mu_080_mobius_80 : muSqFree 80 = 0 := by decide
theorem mu_081_mobius_81 : muSqFree 81 = 0 := by decide
theorem mu_082_mobius_82 : muSqFree 82 = 1 := by decide
theorem mu_083_mobius_83 : muSqFree 83 = (-1) := by decide
theorem mu_084_mobius_84 : muSqFree 84 = 0 := by decide
theorem mu_085_mobius_85 : muSqFree 85 = 1 := by decide
theorem mu_086_mobius_86 : muSqFree 86 = 1 := by decide
theorem mu_087_mobius_87 : muSqFree 87 = 1 := by decide
theorem mu_088_mobius_88 : muSqFree 88 = 0 := by decide
theorem mu_089_mobius_89 : muSqFree 89 = (-1) := by decide
theorem mu_090_mobius_90 : muSqFree 90 = 0 := by decide
theorem mu_091_mobius_91 : muSqFree 91 = 1 := by decide
theorem mu_092_mobius_92 : muSqFree 92 = 0 := by decide
theorem mu_093_mobius_93 : muSqFree 93 = 1 := by decide
theorem mu_094_mobius_94 : muSqFree 94 = 1 := by decide
theorem mu_095_mobius_95 : muSqFree 95 = 1 := by decide
theorem mu_096_mobius_96 : muSqFree 96 = 0 := by decide
theorem mu_097_mobius_97 : muSqFree 97 = (-1) := by decide
theorem mu_098_mobius_98 : muSqFree 98 = 0 := by decide
theorem mu_099_mobius_99 : muSqFree 99 = 0 := by decide
theorem mu_100_mobius_100 : muSqFree 100 = 0 := by decide
end MinedFam35MobiusFunction
