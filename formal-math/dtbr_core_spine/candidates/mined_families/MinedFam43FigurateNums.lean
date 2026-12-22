import DTBRCore
namespace MinedFam43FigurateNums
open DTBRCore
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)
def pent : Nat → Nat
  | 0 => 0
  | n + 1 => pent n + (3 * n + 1)

theorem fg_001_tri_1 : 2 * tri 1 = 1 * (1 + 1) := by decide
theorem fg_002_tri_2 : 2 * tri 2 = 2 * (2 + 1) := by decide
theorem fg_003_tri_3 : 2 * tri 3 = 3 * (3 + 1) := by decide
theorem fg_004_tri_4 : 2 * tri 4 = 4 * (4 + 1) := by decide
theorem fg_005_tri_5 : 2 * tri 5 = 5 * (5 + 1) := by decide
theorem fg_006_tri_6 : 2 * tri 6 = 6 * (6 + 1) := by decide
theorem fg_007_tri_7 : 2 * tri 7 = 7 * (7 + 1) := by decide
theorem fg_008_tri_8 : 2 * tri 8 = 8 * (8 + 1) := by decide
theorem fg_009_tri_9 : 2 * tri 9 = 9 * (9 + 1) := by decide
theorem fg_010_tri_10 : 2 * tri 10 = 10 * (10 + 1) := by decide
theorem fg_011_tri_11 : 2 * tri 11 = 11 * (11 + 1) := by decide
theorem fg_012_tri_12 : 2 * tri 12 = 12 * (12 + 1) := by decide
theorem fg_013_tri_13 : 2 * tri 13 = 13 * (13 + 1) := by decide
theorem fg_014_tri_14 : 2 * tri 14 = 14 * (14 + 1) := by decide
theorem fg_015_tri_15 : 2 * tri 15 = 15 * (15 + 1) := by decide
theorem fg_016_tri_16 : 2 * tri 16 = 16 * (16 + 1) := by decide
theorem fg_017_tri_17 : 2 * tri 17 = 17 * (17 + 1) := by decide
theorem fg_018_tri_18 : 2 * tri 18 = 18 * (18 + 1) := by decide
theorem fg_019_tri_19 : 2 * tri 19 = 19 * (19 + 1) := by decide
theorem fg_020_tri_20 : 2 * tri 20 = 20 * (20 + 1) := by decide
theorem fg_021_tri_21 : 2 * tri 21 = 21 * (21 + 1) := by decide
theorem fg_022_tri_22 : 2 * tri 22 = 22 * (22 + 1) := by decide
theorem fg_023_tri_23 : 2 * tri 23 = 23 * (23 + 1) := by decide
theorem fg_024_tri_24 : 2 * tri 24 = 24 * (24 + 1) := by decide
theorem fg_025_tri_25 : 2 * tri 25 = 25 * (25 + 1) := by decide
theorem fg_026_tri_26 : 2 * tri 26 = 26 * (26 + 1) := by decide
theorem fg_027_tri_27 : 2 * tri 27 = 27 * (27 + 1) := by decide
theorem fg_028_tri_28 : 2 * tri 28 = 28 * (28 + 1) := by decide
theorem fg_029_tri_29 : 2 * tri 29 = 29 * (29 + 1) := by decide
theorem fg_030_tri_30 : 2 * tri 30 = 30 * (30 + 1) := by decide
theorem fg_031_tri_31 : 2 * tri 31 = 31 * (31 + 1) := by decide
theorem fg_032_tri_32 : 2 * tri 32 = 32 * (32 + 1) := by decide
theorem fg_033_tri_33 : 2 * tri 33 = 33 * (33 + 1) := by decide
theorem fg_034_tri_34 : 2 * tri 34 = 34 * (34 + 1) := by decide
theorem fg_035_tri_35 : 2 * tri 35 = 35 * (35 + 1) := by decide
theorem fg_036_tri_36 : 2 * tri 36 = 36 * (36 + 1) := by decide
theorem fg_037_tri_37 : 2 * tri 37 = 37 * (37 + 1) := by decide
theorem fg_038_tri_38 : 2 * tri 38 = 38 * (38 + 1) := by decide
theorem fg_039_tri_39 : 2 * tri 39 = 39 * (39 + 1) := by decide
theorem fg_040_tri_40 : 2 * tri 40 = 40 * (40 + 1) := by decide
theorem fg_041_tri_41 : 2 * tri 41 = 41 * (41 + 1) := by decide
theorem fg_042_tri_42 : 2 * tri 42 = 42 * (42 + 1) := by decide
theorem fg_043_tri_43 : 2 * tri 43 = 43 * (43 + 1) := by decide
theorem fg_044_tri_44 : 2 * tri 44 = 44 * (44 + 1) := by decide
theorem fg_045_tri_45 : 2 * tri 45 = 45 * (45 + 1) := by decide
theorem fg_046_tri_46 : 2 * tri 46 = 46 * (46 + 1) := by decide
theorem fg_047_tri_47 : 2 * tri 47 = 47 * (47 + 1) := by decide
theorem fg_048_tri_48 : 2 * tri 48 = 48 * (48 + 1) := by decide
theorem fg_049_tri_49 : 2 * tri 49 = 49 * (49 + 1) := by decide
theorem fg_050_tri_50 : 2 * tri 50 = 50 * (50 + 1) := by decide
theorem fg_051_pent_1 : 2 * pent 1 = 1 * (3 * 1 - 1) := by decide
theorem fg_052_pent_2 : 2 * pent 2 = 2 * (3 * 2 - 1) := by decide
theorem fg_053_pent_3 : 2 * pent 3 = 3 * (3 * 3 - 1) := by decide
theorem fg_054_pent_4 : 2 * pent 4 = 4 * (3 * 4 - 1) := by decide
theorem fg_055_pent_5 : 2 * pent 5 = 5 * (3 * 5 - 1) := by decide
theorem fg_056_pent_6 : 2 * pent 6 = 6 * (3 * 6 - 1) := by decide
theorem fg_057_pent_7 : 2 * pent 7 = 7 * (3 * 7 - 1) := by decide
theorem fg_058_pent_8 : 2 * pent 8 = 8 * (3 * 8 - 1) := by decide
theorem fg_059_pent_9 : 2 * pent 9 = 9 * (3 * 9 - 1) := by decide
theorem fg_060_pent_10 : 2 * pent 10 = 10 * (3 * 10 - 1) := by decide
theorem fg_061_pent_11 : 2 * pent 11 = 11 * (3 * 11 - 1) := by decide
theorem fg_062_pent_12 : 2 * pent 12 = 12 * (3 * 12 - 1) := by decide
theorem fg_063_pent_13 : 2 * pent 13 = 13 * (3 * 13 - 1) := by decide
theorem fg_064_pent_14 : 2 * pent 14 = 14 * (3 * 14 - 1) := by decide
theorem fg_065_pent_15 : 2 * pent 15 = 15 * (3 * 15 - 1) := by decide
theorem fg_066_pent_16 : 2 * pent 16 = 16 * (3 * 16 - 1) := by decide
theorem fg_067_pent_17 : 2 * pent 17 = 17 * (3 * 17 - 1) := by decide
theorem fg_068_pent_18 : 2 * pent 18 = 18 * (3 * 18 - 1) := by decide
theorem fg_069_pent_19 : 2 * pent 19 = 19 * (3 * 19 - 1) := by decide
theorem fg_070_pent_20 : 2 * pent 20 = 20 * (3 * 20 - 1) := by decide
theorem fg_071_pent_21 : 2 * pent 21 = 21 * (3 * 21 - 1) := by decide
theorem fg_072_pent_22 : 2 * pent 22 = 22 * (3 * 22 - 1) := by decide
theorem fg_073_pent_23 : 2 * pent 23 = 23 * (3 * 23 - 1) := by decide
theorem fg_074_pent_24 : 2 * pent 24 = 24 * (3 * 24 - 1) := by decide
theorem fg_075_pent_25 : 2 * pent 25 = 25 * (3 * 25 - 1) := by decide
theorem fg_076_pent_26 : 2 * pent 26 = 26 * (3 * 26 - 1) := by decide
theorem fg_077_pent_27 : 2 * pent 27 = 27 * (3 * 27 - 1) := by decide
theorem fg_078_pent_28 : 2 * pent 28 = 28 * (3 * 28 - 1) := by decide
theorem fg_079_pent_29 : 2 * pent 29 = 29 * (3 * 29 - 1) := by decide
theorem fg_080_pent_30 : 2 * pent 30 = 30 * (3 * 30 - 1) := by decide
theorem fg_081_pent_31 : 2 * pent 31 = 31 * (3 * 31 - 1) := by decide
theorem fg_082_pent_32 : 2 * pent 32 = 32 * (3 * 32 - 1) := by decide
theorem fg_083_pent_33 : 2 * pent 33 = 33 * (3 * 33 - 1) := by decide
theorem fg_084_pent_34 : 2 * pent 34 = 34 * (3 * 34 - 1) := by decide
theorem fg_085_pent_35 : 2 * pent 35 = 35 * (3 * 35 - 1) := by decide
theorem fg_086_pent_36 : 2 * pent 36 = 36 * (3 * 36 - 1) := by decide
theorem fg_087_pent_37 : 2 * pent 37 = 37 * (3 * 37 - 1) := by decide
theorem fg_088_pent_38 : 2 * pent 38 = 38 * (3 * 38 - 1) := by decide
theorem fg_089_pent_39 : 2 * pent 39 = 39 * (3 * 39 - 1) := by decide
theorem fg_090_pent_40 : 2 * pent 40 = 40 * (3 * 40 - 1) := by decide
theorem fg_091_pent_41 : 2 * pent 41 = 41 * (3 * 41 - 1) := by decide
theorem fg_092_pent_42 : 2 * pent 42 = 42 * (3 * 42 - 1) := by decide
theorem fg_093_pent_43 : 2 * pent 43 = 43 * (3 * 43 - 1) := by decide
theorem fg_094_pent_44 : 2 * pent 44 = 44 * (3 * 44 - 1) := by decide
theorem fg_095_pent_45 : 2 * pent 45 = 45 * (3 * 45 - 1) := by decide
theorem fg_096_pent_46 : 2 * pent 46 = 46 * (3 * 46 - 1) := by decide
theorem fg_097_pent_47 : 2 * pent 47 = 47 * (3 * 47 - 1) := by decide
theorem fg_098_pent_48 : 2 * pent 48 = 48 * (3 * 48 - 1) := by decide
theorem fg_099_pent_49 : 2 * pent 49 = 49 * (3 * 49 - 1) := by decide
theorem fg_100_pent_50 : 2 * pent 50 = 50 * (3 * 50 - 1) := by decide
end MinedFam43FigurateNums
