import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam48SL2ZCayley
open DTBRCore MinedFam7LinearAlgebra
def chCheck (A : M2) : M2 :=
  let a2 := mul2 A A
  let t := tr2 A
  let d := det2 A
  ⟨a2.a - t * A.a + d, a2.b - t * A.b, a2.c - t * A.c, a2.d - t * A.d + d⟩

theorem ch_001_sl2z_1_1 : chCheck ⟨1, 1, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_002_sl2z_1_2 : chCheck ⟨1, 2, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_003_sl2z_1_3 : chCheck ⟨1, 3, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_004_sl2z_1_4 : chCheck ⟨1, 4, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_005_sl2z_1_5 : chCheck ⟨1, 5, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_006_sl2z_1_6 : chCheck ⟨1, 6, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_007_sl2z_1_7 : chCheck ⟨1, 7, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_008_sl2z_1_8 : chCheck ⟨1, 8, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_009_sl2z_1_9 : chCheck ⟨1, 9, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_010_sl2z_1_10 : chCheck ⟨1, 10, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_011_sl2z_2_1 : chCheck ⟨2, 1, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_012_sl2z_2_2 : chCheck ⟨2, 2, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_013_sl2z_2_3 : chCheck ⟨2, 3, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_014_sl2z_2_4 : chCheck ⟨2, 4, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_015_sl2z_2_5 : chCheck ⟨2, 5, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_016_sl2z_2_6 : chCheck ⟨2, 6, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_017_sl2z_2_7 : chCheck ⟨2, 7, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_018_sl2z_2_8 : chCheck ⟨2, 8, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_019_sl2z_2_9 : chCheck ⟨2, 9, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_020_sl2z_2_10 : chCheck ⟨2, 10, 1, 3⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_021_sl2z_3_1 : chCheck ⟨3, 1, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_022_sl2z_3_2 : chCheck ⟨3, 2, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_023_sl2z_3_3 : chCheck ⟨3, 3, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_024_sl2z_3_4 : chCheck ⟨3, 4, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_025_sl2z_3_5 : chCheck ⟨3, 5, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_026_sl2z_3_6 : chCheck ⟨3, 6, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_027_sl2z_3_7 : chCheck ⟨3, 7, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_028_sl2z_3_8 : chCheck ⟨3, 8, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_029_sl2z_3_9 : chCheck ⟨3, 9, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_030_sl2z_3_10 : chCheck ⟨3, 10, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_031_sl2z_4_1 : chCheck ⟨4, 1, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_032_sl2z_4_2 : chCheck ⟨4, 2, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_033_sl2z_4_3 : chCheck ⟨4, 3, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_034_sl2z_4_4 : chCheck ⟨4, 4, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_035_sl2z_4_5 : chCheck ⟨4, 5, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_036_sl2z_4_6 : chCheck ⟨4, 6, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_037_sl2z_4_7 : chCheck ⟨4, 7, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_038_sl2z_4_8 : chCheck ⟨4, 8, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_039_sl2z_4_9 : chCheck ⟨4, 9, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_040_sl2z_4_10 : chCheck ⟨4, 10, 1, 5⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_041_sl2z_5_1 : chCheck ⟨5, 1, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_042_sl2z_5_2 : chCheck ⟨5, 2, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_043_sl2z_5_3 : chCheck ⟨5, 3, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_044_sl2z_5_4 : chCheck ⟨5, 4, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_045_sl2z_5_5 : chCheck ⟨5, 5, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_046_sl2z_5_6 : chCheck ⟨5, 6, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_047_sl2z_5_7 : chCheck ⟨5, 7, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_048_sl2z_5_8 : chCheck ⟨5, 8, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_049_sl2z_5_9 : chCheck ⟨5, 9, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_050_sl2z_5_10 : chCheck ⟨5, 10, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_051_sl2z_6_1 : chCheck ⟨6, 1, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_052_sl2z_6_2 : chCheck ⟨6, 2, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_053_sl2z_6_3 : chCheck ⟨6, 3, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_054_sl2z_6_4 : chCheck ⟨6, 4, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_055_sl2z_6_5 : chCheck ⟨6, 5, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_056_sl2z_6_6 : chCheck ⟨6, 6, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_057_sl2z_6_7 : chCheck ⟨6, 7, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_058_sl2z_6_8 : chCheck ⟨6, 8, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_059_sl2z_6_9 : chCheck ⟨6, 9, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_060_sl2z_6_10 : chCheck ⟨6, 10, 1, 7⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_061_sl2z_7_1 : chCheck ⟨7, 1, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_062_sl2z_7_2 : chCheck ⟨7, 2, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_063_sl2z_7_3 : chCheck ⟨7, 3, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_064_sl2z_7_4 : chCheck ⟨7, 4, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_065_sl2z_7_5 : chCheck ⟨7, 5, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_066_sl2z_7_6 : chCheck ⟨7, 6, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_067_sl2z_7_7 : chCheck ⟨7, 7, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_068_sl2z_7_8 : chCheck ⟨7, 8, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_069_sl2z_7_9 : chCheck ⟨7, 9, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_070_sl2z_7_10 : chCheck ⟨7, 10, 1, 8⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_071_sl2z_8_1 : chCheck ⟨8, 1, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_072_sl2z_8_2 : chCheck ⟨8, 2, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_073_sl2z_8_3 : chCheck ⟨8, 3, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_074_sl2z_8_4 : chCheck ⟨8, 4, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_075_sl2z_8_5 : chCheck ⟨8, 5, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_076_sl2z_8_6 : chCheck ⟨8, 6, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_077_sl2z_8_7 : chCheck ⟨8, 7, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_078_sl2z_8_8 : chCheck ⟨8, 8, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_079_sl2z_8_9 : chCheck ⟨8, 9, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_080_sl2z_8_10 : chCheck ⟨8, 10, 1, 9⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_081_sl2z_9_1 : chCheck ⟨9, 1, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_082_sl2z_9_2 : chCheck ⟨9, 2, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_083_sl2z_9_3 : chCheck ⟨9, 3, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_084_sl2z_9_4 : chCheck ⟨9, 4, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_085_sl2z_9_5 : chCheck ⟨9, 5, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_086_sl2z_9_6 : chCheck ⟨9, 6, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_087_sl2z_9_7 : chCheck ⟨9, 7, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_088_sl2z_9_8 : chCheck ⟨9, 8, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_089_sl2z_9_9 : chCheck ⟨9, 9, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_090_sl2z_9_10 : chCheck ⟨9, 10, 1, 10⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_091_sl2z_10_1 : chCheck ⟨10, 1, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_092_sl2z_10_2 : chCheck ⟨10, 2, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_093_sl2z_10_3 : chCheck ⟨10, 3, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_094_sl2z_10_4 : chCheck ⟨10, 4, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_095_sl2z_10_5 : chCheck ⟨10, 5, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_096_sl2z_10_6 : chCheck ⟨10, 6, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_097_sl2z_10_7 : chCheck ⟨10, 7, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_098_sl2z_10_8 : chCheck ⟨10, 8, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_099_sl2z_10_9 : chCheck ⟨10, 9, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
theorem ch_100_sl2z_10_10 : chCheck ⟨10, 10, 1, 11⟩ = ⟨0, 0, 0, 0⟩ := by decide
end MinedFam48SL2ZCayley
