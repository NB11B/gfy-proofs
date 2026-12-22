import DTBRCore
namespace MinedFam45EisensteinNorms
open DTBRCore
structure Eisen where
  a : Int
  b : Int
  deriving DecidableEq
def eMul (x y : Eisen) : Eisen := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eNorm (x : Eisen) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem en_001_mul_1_1 : eNorm (eMul ⟨1, 1⟩ ⟨2, 1⟩) = eNorm ⟨1, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_002_mul_1_2 : eNorm (eMul ⟨1, 2⟩ ⟨2, 1⟩) = eNorm ⟨1, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_003_mul_1_3 : eNorm (eMul ⟨1, 3⟩ ⟨2, 1⟩) = eNorm ⟨1, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_004_mul_1_4 : eNorm (eMul ⟨1, 4⟩ ⟨2, 1⟩) = eNorm ⟨1, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_005_mul_1_5 : eNorm (eMul ⟨1, 5⟩ ⟨2, 1⟩) = eNorm ⟨1, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_006_mul_1_6 : eNorm (eMul ⟨1, 6⟩ ⟨2, 1⟩) = eNorm ⟨1, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_007_mul_1_7 : eNorm (eMul ⟨1, 7⟩ ⟨2, 1⟩) = eNorm ⟨1, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_008_mul_1_8 : eNorm (eMul ⟨1, 8⟩ ⟨2, 1⟩) = eNorm ⟨1, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_009_mul_1_9 : eNorm (eMul ⟨1, 9⟩ ⟨2, 1⟩) = eNorm ⟨1, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_010_mul_1_10 : eNorm (eMul ⟨1, 10⟩ ⟨2, 1⟩) = eNorm ⟨1, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_011_mul_2_1 : eNorm (eMul ⟨2, 1⟩ ⟨2, 1⟩) = eNorm ⟨2, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_012_mul_2_2 : eNorm (eMul ⟨2, 2⟩ ⟨2, 1⟩) = eNorm ⟨2, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_013_mul_2_3 : eNorm (eMul ⟨2, 3⟩ ⟨2, 1⟩) = eNorm ⟨2, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_014_mul_2_4 : eNorm (eMul ⟨2, 4⟩ ⟨2, 1⟩) = eNorm ⟨2, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_015_mul_2_5 : eNorm (eMul ⟨2, 5⟩ ⟨2, 1⟩) = eNorm ⟨2, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_016_mul_2_6 : eNorm (eMul ⟨2, 6⟩ ⟨2, 1⟩) = eNorm ⟨2, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_017_mul_2_7 : eNorm (eMul ⟨2, 7⟩ ⟨2, 1⟩) = eNorm ⟨2, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_018_mul_2_8 : eNorm (eMul ⟨2, 8⟩ ⟨2, 1⟩) = eNorm ⟨2, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_019_mul_2_9 : eNorm (eMul ⟨2, 9⟩ ⟨2, 1⟩) = eNorm ⟨2, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_020_mul_2_10 : eNorm (eMul ⟨2, 10⟩ ⟨2, 1⟩) = eNorm ⟨2, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_021_mul_3_1 : eNorm (eMul ⟨3, 1⟩ ⟨2, 1⟩) = eNorm ⟨3, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_022_mul_3_2 : eNorm (eMul ⟨3, 2⟩ ⟨2, 1⟩) = eNorm ⟨3, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_023_mul_3_3 : eNorm (eMul ⟨3, 3⟩ ⟨2, 1⟩) = eNorm ⟨3, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_024_mul_3_4 : eNorm (eMul ⟨3, 4⟩ ⟨2, 1⟩) = eNorm ⟨3, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_025_mul_3_5 : eNorm (eMul ⟨3, 5⟩ ⟨2, 1⟩) = eNorm ⟨3, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_026_mul_3_6 : eNorm (eMul ⟨3, 6⟩ ⟨2, 1⟩) = eNorm ⟨3, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_027_mul_3_7 : eNorm (eMul ⟨3, 7⟩ ⟨2, 1⟩) = eNorm ⟨3, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_028_mul_3_8 : eNorm (eMul ⟨3, 8⟩ ⟨2, 1⟩) = eNorm ⟨3, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_029_mul_3_9 : eNorm (eMul ⟨3, 9⟩ ⟨2, 1⟩) = eNorm ⟨3, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_030_mul_3_10 : eNorm (eMul ⟨3, 10⟩ ⟨2, 1⟩) = eNorm ⟨3, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_031_mul_4_1 : eNorm (eMul ⟨4, 1⟩ ⟨2, 1⟩) = eNorm ⟨4, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_032_mul_4_2 : eNorm (eMul ⟨4, 2⟩ ⟨2, 1⟩) = eNorm ⟨4, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_033_mul_4_3 : eNorm (eMul ⟨4, 3⟩ ⟨2, 1⟩) = eNorm ⟨4, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_034_mul_4_4 : eNorm (eMul ⟨4, 4⟩ ⟨2, 1⟩) = eNorm ⟨4, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_035_mul_4_5 : eNorm (eMul ⟨4, 5⟩ ⟨2, 1⟩) = eNorm ⟨4, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_036_mul_4_6 : eNorm (eMul ⟨4, 6⟩ ⟨2, 1⟩) = eNorm ⟨4, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_037_mul_4_7 : eNorm (eMul ⟨4, 7⟩ ⟨2, 1⟩) = eNorm ⟨4, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_038_mul_4_8 : eNorm (eMul ⟨4, 8⟩ ⟨2, 1⟩) = eNorm ⟨4, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_039_mul_4_9 : eNorm (eMul ⟨4, 9⟩ ⟨2, 1⟩) = eNorm ⟨4, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_040_mul_4_10 : eNorm (eMul ⟨4, 10⟩ ⟨2, 1⟩) = eNorm ⟨4, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_041_mul_5_1 : eNorm (eMul ⟨5, 1⟩ ⟨2, 1⟩) = eNorm ⟨5, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_042_mul_5_2 : eNorm (eMul ⟨5, 2⟩ ⟨2, 1⟩) = eNorm ⟨5, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_043_mul_5_3 : eNorm (eMul ⟨5, 3⟩ ⟨2, 1⟩) = eNorm ⟨5, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_044_mul_5_4 : eNorm (eMul ⟨5, 4⟩ ⟨2, 1⟩) = eNorm ⟨5, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_045_mul_5_5 : eNorm (eMul ⟨5, 5⟩ ⟨2, 1⟩) = eNorm ⟨5, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_046_mul_5_6 : eNorm (eMul ⟨5, 6⟩ ⟨2, 1⟩) = eNorm ⟨5, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_047_mul_5_7 : eNorm (eMul ⟨5, 7⟩ ⟨2, 1⟩) = eNorm ⟨5, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_048_mul_5_8 : eNorm (eMul ⟨5, 8⟩ ⟨2, 1⟩) = eNorm ⟨5, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_049_mul_5_9 : eNorm (eMul ⟨5, 9⟩ ⟨2, 1⟩) = eNorm ⟨5, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_050_mul_5_10 : eNorm (eMul ⟨5, 10⟩ ⟨2, 1⟩) = eNorm ⟨5, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_051_mul_6_1 : eNorm (eMul ⟨6, 1⟩ ⟨2, 1⟩) = eNorm ⟨6, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_052_mul_6_2 : eNorm (eMul ⟨6, 2⟩ ⟨2, 1⟩) = eNorm ⟨6, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_053_mul_6_3 : eNorm (eMul ⟨6, 3⟩ ⟨2, 1⟩) = eNorm ⟨6, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_054_mul_6_4 : eNorm (eMul ⟨6, 4⟩ ⟨2, 1⟩) = eNorm ⟨6, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_055_mul_6_5 : eNorm (eMul ⟨6, 5⟩ ⟨2, 1⟩) = eNorm ⟨6, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_056_mul_6_6 : eNorm (eMul ⟨6, 6⟩ ⟨2, 1⟩) = eNorm ⟨6, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_057_mul_6_7 : eNorm (eMul ⟨6, 7⟩ ⟨2, 1⟩) = eNorm ⟨6, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_058_mul_6_8 : eNorm (eMul ⟨6, 8⟩ ⟨2, 1⟩) = eNorm ⟨6, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_059_mul_6_9 : eNorm (eMul ⟨6, 9⟩ ⟨2, 1⟩) = eNorm ⟨6, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_060_mul_6_10 : eNorm (eMul ⟨6, 10⟩ ⟨2, 1⟩) = eNorm ⟨6, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_061_mul_7_1 : eNorm (eMul ⟨7, 1⟩ ⟨2, 1⟩) = eNorm ⟨7, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_062_mul_7_2 : eNorm (eMul ⟨7, 2⟩ ⟨2, 1⟩) = eNorm ⟨7, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_063_mul_7_3 : eNorm (eMul ⟨7, 3⟩ ⟨2, 1⟩) = eNorm ⟨7, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_064_mul_7_4 : eNorm (eMul ⟨7, 4⟩ ⟨2, 1⟩) = eNorm ⟨7, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_065_mul_7_5 : eNorm (eMul ⟨7, 5⟩ ⟨2, 1⟩) = eNorm ⟨7, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_066_mul_7_6 : eNorm (eMul ⟨7, 6⟩ ⟨2, 1⟩) = eNorm ⟨7, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_067_mul_7_7 : eNorm (eMul ⟨7, 7⟩ ⟨2, 1⟩) = eNorm ⟨7, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_068_mul_7_8 : eNorm (eMul ⟨7, 8⟩ ⟨2, 1⟩) = eNorm ⟨7, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_069_mul_7_9 : eNorm (eMul ⟨7, 9⟩ ⟨2, 1⟩) = eNorm ⟨7, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_070_mul_7_10 : eNorm (eMul ⟨7, 10⟩ ⟨2, 1⟩) = eNorm ⟨7, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_071_mul_8_1 : eNorm (eMul ⟨8, 1⟩ ⟨2, 1⟩) = eNorm ⟨8, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_072_mul_8_2 : eNorm (eMul ⟨8, 2⟩ ⟨2, 1⟩) = eNorm ⟨8, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_073_mul_8_3 : eNorm (eMul ⟨8, 3⟩ ⟨2, 1⟩) = eNorm ⟨8, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_074_mul_8_4 : eNorm (eMul ⟨8, 4⟩ ⟨2, 1⟩) = eNorm ⟨8, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_075_mul_8_5 : eNorm (eMul ⟨8, 5⟩ ⟨2, 1⟩) = eNorm ⟨8, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_076_mul_8_6 : eNorm (eMul ⟨8, 6⟩ ⟨2, 1⟩) = eNorm ⟨8, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_077_mul_8_7 : eNorm (eMul ⟨8, 7⟩ ⟨2, 1⟩) = eNorm ⟨8, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_078_mul_8_8 : eNorm (eMul ⟨8, 8⟩ ⟨2, 1⟩) = eNorm ⟨8, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_079_mul_8_9 : eNorm (eMul ⟨8, 9⟩ ⟨2, 1⟩) = eNorm ⟨8, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_080_mul_8_10 : eNorm (eMul ⟨8, 10⟩ ⟨2, 1⟩) = eNorm ⟨8, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_081_mul_9_1 : eNorm (eMul ⟨9, 1⟩ ⟨2, 1⟩) = eNorm ⟨9, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_082_mul_9_2 : eNorm (eMul ⟨9, 2⟩ ⟨2, 1⟩) = eNorm ⟨9, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_083_mul_9_3 : eNorm (eMul ⟨9, 3⟩ ⟨2, 1⟩) = eNorm ⟨9, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_084_mul_9_4 : eNorm (eMul ⟨9, 4⟩ ⟨2, 1⟩) = eNorm ⟨9, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_085_mul_9_5 : eNorm (eMul ⟨9, 5⟩ ⟨2, 1⟩) = eNorm ⟨9, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_086_mul_9_6 : eNorm (eMul ⟨9, 6⟩ ⟨2, 1⟩) = eNorm ⟨9, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_087_mul_9_7 : eNorm (eMul ⟨9, 7⟩ ⟨2, 1⟩) = eNorm ⟨9, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_088_mul_9_8 : eNorm (eMul ⟨9, 8⟩ ⟨2, 1⟩) = eNorm ⟨9, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_089_mul_9_9 : eNorm (eMul ⟨9, 9⟩ ⟨2, 1⟩) = eNorm ⟨9, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_090_mul_9_10 : eNorm (eMul ⟨9, 10⟩ ⟨2, 1⟩) = eNorm ⟨9, 10⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_091_mul_10_1 : eNorm (eMul ⟨10, 1⟩ ⟨2, 1⟩) = eNorm ⟨10, 1⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_092_mul_10_2 : eNorm (eMul ⟨10, 2⟩ ⟨2, 1⟩) = eNorm ⟨10, 2⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_093_mul_10_3 : eNorm (eMul ⟨10, 3⟩ ⟨2, 1⟩) = eNorm ⟨10, 3⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_094_mul_10_4 : eNorm (eMul ⟨10, 4⟩ ⟨2, 1⟩) = eNorm ⟨10, 4⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_095_mul_10_5 : eNorm (eMul ⟨10, 5⟩ ⟨2, 1⟩) = eNorm ⟨10, 5⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_096_mul_10_6 : eNorm (eMul ⟨10, 6⟩ ⟨2, 1⟩) = eNorm ⟨10, 6⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_097_mul_10_7 : eNorm (eMul ⟨10, 7⟩ ⟨2, 1⟩) = eNorm ⟨10, 7⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_098_mul_10_8 : eNorm (eMul ⟨10, 8⟩ ⟨2, 1⟩) = eNorm ⟨10, 8⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_099_mul_10_9 : eNorm (eMul ⟨10, 9⟩ ⟨2, 1⟩) = eNorm ⟨10, 9⟩ * eNorm ⟨2, 1⟩ := by decide
theorem en_100_mul_10_10 : eNorm (eMul ⟨10, 10⟩ ⟨2, 1⟩) = eNorm ⟨10, 10⟩ * eNorm ⟨2, 1⟩ := by decide
end MinedFam45EisensteinNorms
