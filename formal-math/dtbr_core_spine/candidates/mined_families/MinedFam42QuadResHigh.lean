import DTBRCore
namespace MinedFam42QuadResHigh
open DTBRCore
def modPowFast (b e m : Nat) : Nat :=
  let rec go (base exp acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        go ((base * base) % m) (exp / 2) acc' fuel'
  go (b % m) e (1 % m) 16

theorem qrh_001_euler_1_mod_47 : modPowFast 1 23 47 = 1 := by decide
theorem qrh_002_euler_2_mod_47 : modPowFast 2 23 47 = 1 := by decide
theorem qrh_003_euler_3_mod_47 : modPowFast 3 23 47 = 1 := by decide
theorem qrh_004_euler_4_mod_47 : modPowFast 4 23 47 = 1 := by decide
theorem qrh_005_euler_5_mod_47 : modPowFast 5 23 47 = 46 := by decide
theorem qrh_006_euler_6_mod_47 : modPowFast 6 23 47 = 1 := by decide
theorem qrh_007_euler_7_mod_47 : modPowFast 7 23 47 = 1 := by decide
theorem qrh_008_euler_8_mod_47 : modPowFast 8 23 47 = 1 := by decide
theorem qrh_009_euler_9_mod_47 : modPowFast 9 23 47 = 1 := by decide
theorem qrh_010_euler_10_mod_47 : modPowFast 10 23 47 = 46 := by decide
theorem qrh_011_euler_1_mod_53 : modPowFast 1 26 53 = 1 := by decide
theorem qrh_012_euler_2_mod_53 : modPowFast 2 26 53 = 52 := by decide
theorem qrh_013_euler_3_mod_53 : modPowFast 3 26 53 = 52 := by decide
theorem qrh_014_euler_4_mod_53 : modPowFast 4 26 53 = 1 := by decide
theorem qrh_015_euler_5_mod_53 : modPowFast 5 26 53 = 52 := by decide
theorem qrh_016_euler_6_mod_53 : modPowFast 6 26 53 = 1 := by decide
theorem qrh_017_euler_7_mod_53 : modPowFast 7 26 53 = 1 := by decide
theorem qrh_018_euler_8_mod_53 : modPowFast 8 26 53 = 52 := by decide
theorem qrh_019_euler_9_mod_53 : modPowFast 9 26 53 = 1 := by decide
theorem qrh_020_euler_10_mod_53 : modPowFast 10 26 53 = 1 := by decide
theorem qrh_021_euler_1_mod_59 : modPowFast 1 29 59 = 1 := by decide
theorem qrh_022_euler_2_mod_59 : modPowFast 2 29 59 = 58 := by decide
theorem qrh_023_euler_3_mod_59 : modPowFast 3 29 59 = 1 := by decide
theorem qrh_024_euler_4_mod_59 : modPowFast 4 29 59 = 1 := by decide
theorem qrh_025_euler_5_mod_59 : modPowFast 5 29 59 = 1 := by decide
theorem qrh_026_euler_6_mod_59 : modPowFast 6 29 59 = 58 := by decide
theorem qrh_027_euler_7_mod_59 : modPowFast 7 29 59 = 1 := by decide
theorem qrh_028_euler_8_mod_59 : modPowFast 8 29 59 = 58 := by decide
theorem qrh_029_euler_9_mod_59 : modPowFast 9 29 59 = 1 := by decide
theorem qrh_030_euler_10_mod_59 : modPowFast 10 29 59 = 58 := by decide
theorem qrh_031_euler_1_mod_61 : modPowFast 1 30 61 = 1 := by decide
theorem qrh_032_euler_2_mod_61 : modPowFast 2 30 61 = 60 := by decide
theorem qrh_033_euler_3_mod_61 : modPowFast 3 30 61 = 1 := by decide
theorem qrh_034_euler_4_mod_61 : modPowFast 4 30 61 = 1 := by decide
theorem qrh_035_euler_5_mod_61 : modPowFast 5 30 61 = 1 := by decide
theorem qrh_036_euler_6_mod_61 : modPowFast 6 30 61 = 60 := by decide
theorem qrh_037_euler_7_mod_61 : modPowFast 7 30 61 = 60 := by decide
theorem qrh_038_euler_8_mod_61 : modPowFast 8 30 61 = 60 := by decide
theorem qrh_039_euler_9_mod_61 : modPowFast 9 30 61 = 1 := by decide
theorem qrh_040_euler_10_mod_61 : modPowFast 10 30 61 = 60 := by decide
theorem qrh_041_euler_1_mod_67 : modPowFast 1 33 67 = 1 := by decide
theorem qrh_042_euler_2_mod_67 : modPowFast 2 33 67 = 66 := by decide
theorem qrh_043_euler_3_mod_67 : modPowFast 3 33 67 = 66 := by decide
theorem qrh_044_euler_4_mod_67 : modPowFast 4 33 67 = 1 := by decide
theorem qrh_045_euler_5_mod_67 : modPowFast 5 33 67 = 66 := by decide
theorem qrh_046_euler_6_mod_67 : modPowFast 6 33 67 = 1 := by decide
theorem qrh_047_euler_7_mod_67 : modPowFast 7 33 67 = 66 := by decide
theorem qrh_048_euler_8_mod_67 : modPowFast 8 33 67 = 66 := by decide
theorem qrh_049_euler_9_mod_67 : modPowFast 9 33 67 = 1 := by decide
theorem qrh_050_euler_10_mod_67 : modPowFast 10 33 67 = 1 := by decide
theorem qrh_051_euler_1_mod_71 : modPowFast 1 35 71 = 1 := by decide
theorem qrh_052_euler_2_mod_71 : modPowFast 2 35 71 = 1 := by decide
theorem qrh_053_euler_3_mod_71 : modPowFast 3 35 71 = 1 := by decide
theorem qrh_054_euler_4_mod_71 : modPowFast 4 35 71 = 1 := by decide
theorem qrh_055_euler_5_mod_71 : modPowFast 5 35 71 = 1 := by decide
theorem qrh_056_euler_6_mod_71 : modPowFast 6 35 71 = 1 := by decide
theorem qrh_057_euler_7_mod_71 : modPowFast 7 35 71 = 70 := by decide
theorem qrh_058_euler_8_mod_71 : modPowFast 8 35 71 = 1 := by decide
theorem qrh_059_euler_9_mod_71 : modPowFast 9 35 71 = 1 := by decide
theorem qrh_060_euler_10_mod_71 : modPowFast 10 35 71 = 1 := by decide
theorem qrh_061_euler_1_mod_73 : modPowFast 1 36 73 = 1 := by decide
theorem qrh_062_euler_2_mod_73 : modPowFast 2 36 73 = 1 := by decide
theorem qrh_063_euler_3_mod_73 : modPowFast 3 36 73 = 1 := by decide
theorem qrh_064_euler_4_mod_73 : modPowFast 4 36 73 = 1 := by decide
theorem qrh_065_euler_5_mod_73 : modPowFast 5 36 73 = 72 := by decide
theorem qrh_066_euler_6_mod_73 : modPowFast 6 36 73 = 1 := by decide
theorem qrh_067_euler_7_mod_73 : modPowFast 7 36 73 = 72 := by decide
theorem qrh_068_euler_8_mod_73 : modPowFast 8 36 73 = 1 := by decide
theorem qrh_069_euler_9_mod_73 : modPowFast 9 36 73 = 1 := by decide
theorem qrh_070_euler_10_mod_73 : modPowFast 10 36 73 = 72 := by decide
theorem qrh_071_euler_1_mod_79 : modPowFast 1 39 79 = 1 := by decide
theorem qrh_072_euler_2_mod_79 : modPowFast 2 39 79 = 1 := by decide
theorem qrh_073_euler_3_mod_79 : modPowFast 3 39 79 = 78 := by decide
theorem qrh_074_euler_4_mod_79 : modPowFast 4 39 79 = 1 := by decide
theorem qrh_075_euler_5_mod_79 : modPowFast 5 39 79 = 1 := by decide
theorem qrh_076_euler_6_mod_79 : modPowFast 6 39 79 = 78 := by decide
theorem qrh_077_euler_7_mod_79 : modPowFast 7 39 79 = 78 := by decide
theorem qrh_078_euler_8_mod_79 : modPowFast 8 39 79 = 1 := by decide
theorem qrh_079_euler_9_mod_79 : modPowFast 9 39 79 = 1 := by decide
theorem qrh_080_euler_10_mod_79 : modPowFast 10 39 79 = 1 := by decide
theorem qrh_081_euler_1_mod_83 : modPowFast 1 41 83 = 1 := by decide
theorem qrh_082_euler_2_mod_83 : modPowFast 2 41 83 = 82 := by decide
theorem qrh_083_euler_3_mod_83 : modPowFast 3 41 83 = 1 := by decide
theorem qrh_084_euler_4_mod_83 : modPowFast 4 41 83 = 1 := by decide
theorem qrh_085_euler_5_mod_83 : modPowFast 5 41 83 = 82 := by decide
theorem qrh_086_euler_6_mod_83 : modPowFast 6 41 83 = 82 := by decide
theorem qrh_087_euler_7_mod_83 : modPowFast 7 41 83 = 1 := by decide
theorem qrh_088_euler_8_mod_83 : modPowFast 8 41 83 = 82 := by decide
theorem qrh_089_euler_9_mod_83 : modPowFast 9 41 83 = 1 := by decide
theorem qrh_090_euler_10_mod_83 : modPowFast 10 41 83 = 1 := by decide
theorem qrh_091_euler_1_mod_89 : modPowFast 1 44 89 = 1 := by decide
theorem qrh_092_euler_2_mod_89 : modPowFast 2 44 89 = 1 := by decide
theorem qrh_093_euler_3_mod_89 : modPowFast 3 44 89 = 88 := by decide
theorem qrh_094_euler_4_mod_89 : modPowFast 4 44 89 = 1 := by decide
theorem qrh_095_euler_5_mod_89 : modPowFast 5 44 89 = 1 := by decide
theorem qrh_096_euler_6_mod_89 : modPowFast 6 44 89 = 88 := by decide
theorem qrh_097_euler_7_mod_89 : modPowFast 7 44 89 = 88 := by decide
theorem qrh_098_euler_8_mod_89 : modPowFast 8 44 89 = 1 := by decide
theorem qrh_099_euler_9_mod_89 : modPowFast 9 44 89 = 1 := by decide
theorem qrh_100_euler_10_mod_89 : modPowFast 10 44 89 = 1 := by decide
end MinedFam42QuadResHigh
