import DTBRCore
namespace MinedFam44GaussianNorms
open DTBRCore
structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq
def gMul (x y : Gauss) : Gauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gNorm (x : Gauss) : Int := x.re * x.re + x.im * x.im

theorem gn_001_mul_1_1 : gNorm (gMul ⟨1, 1⟩ ⟨2, 2⟩) = gNorm ⟨1, 1⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_002_mul_1_2 : gNorm (gMul ⟨1, 2⟩ ⟨2, 2⟩) = gNorm ⟨1, 2⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_003_mul_1_3 : gNorm (gMul ⟨1, 3⟩ ⟨2, 2⟩) = gNorm ⟨1, 3⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_004_mul_1_4 : gNorm (gMul ⟨1, 4⟩ ⟨2, 2⟩) = gNorm ⟨1, 4⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_005_mul_1_5 : gNorm (gMul ⟨1, 5⟩ ⟨2, 2⟩) = gNorm ⟨1, 5⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_006_mul_1_6 : gNorm (gMul ⟨1, 6⟩ ⟨2, 2⟩) = gNorm ⟨1, 6⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_007_mul_1_7 : gNorm (gMul ⟨1, 7⟩ ⟨2, 2⟩) = gNorm ⟨1, 7⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_008_mul_1_8 : gNorm (gMul ⟨1, 8⟩ ⟨2, 2⟩) = gNorm ⟨1, 8⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_009_mul_1_9 : gNorm (gMul ⟨1, 9⟩ ⟨2, 2⟩) = gNorm ⟨1, 9⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_010_mul_1_10 : gNorm (gMul ⟨1, 10⟩ ⟨2, 2⟩) = gNorm ⟨1, 10⟩ * gNorm ⟨2, 2⟩ := by decide
theorem gn_011_mul_2_1 : gNorm (gMul ⟨2, 1⟩ ⟨3, 2⟩) = gNorm ⟨2, 1⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_012_mul_2_2 : gNorm (gMul ⟨2, 2⟩ ⟨3, 2⟩) = gNorm ⟨2, 2⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_013_mul_2_3 : gNorm (gMul ⟨2, 3⟩ ⟨3, 2⟩) = gNorm ⟨2, 3⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_014_mul_2_4 : gNorm (gMul ⟨2, 4⟩ ⟨3, 2⟩) = gNorm ⟨2, 4⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_015_mul_2_5 : gNorm (gMul ⟨2, 5⟩ ⟨3, 2⟩) = gNorm ⟨2, 5⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_016_mul_2_6 : gNorm (gMul ⟨2, 6⟩ ⟨3, 2⟩) = gNorm ⟨2, 6⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_017_mul_2_7 : gNorm (gMul ⟨2, 7⟩ ⟨3, 2⟩) = gNorm ⟨2, 7⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_018_mul_2_8 : gNorm (gMul ⟨2, 8⟩ ⟨3, 2⟩) = gNorm ⟨2, 8⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_019_mul_2_9 : gNorm (gMul ⟨2, 9⟩ ⟨3, 2⟩) = gNorm ⟨2, 9⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_020_mul_2_10 : gNorm (gMul ⟨2, 10⟩ ⟨3, 2⟩) = gNorm ⟨2, 10⟩ * gNorm ⟨3, 2⟩ := by decide
theorem gn_021_mul_3_1 : gNorm (gMul ⟨3, 1⟩ ⟨4, 2⟩) = gNorm ⟨3, 1⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_022_mul_3_2 : gNorm (gMul ⟨3, 2⟩ ⟨4, 2⟩) = gNorm ⟨3, 2⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_023_mul_3_3 : gNorm (gMul ⟨3, 3⟩ ⟨4, 2⟩) = gNorm ⟨3, 3⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_024_mul_3_4 : gNorm (gMul ⟨3, 4⟩ ⟨4, 2⟩) = gNorm ⟨3, 4⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_025_mul_3_5 : gNorm (gMul ⟨3, 5⟩ ⟨4, 2⟩) = gNorm ⟨3, 5⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_026_mul_3_6 : gNorm (gMul ⟨3, 6⟩ ⟨4, 2⟩) = gNorm ⟨3, 6⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_027_mul_3_7 : gNorm (gMul ⟨3, 7⟩ ⟨4, 2⟩) = gNorm ⟨3, 7⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_028_mul_3_8 : gNorm (gMul ⟨3, 8⟩ ⟨4, 2⟩) = gNorm ⟨3, 8⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_029_mul_3_9 : gNorm (gMul ⟨3, 9⟩ ⟨4, 2⟩) = gNorm ⟨3, 9⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_030_mul_3_10 : gNorm (gMul ⟨3, 10⟩ ⟨4, 2⟩) = gNorm ⟨3, 10⟩ * gNorm ⟨4, 2⟩ := by decide
theorem gn_031_mul_4_1 : gNorm (gMul ⟨4, 1⟩ ⟨5, 2⟩) = gNorm ⟨4, 1⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_032_mul_4_2 : gNorm (gMul ⟨4, 2⟩ ⟨5, 2⟩) = gNorm ⟨4, 2⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_033_mul_4_3 : gNorm (gMul ⟨4, 3⟩ ⟨5, 2⟩) = gNorm ⟨4, 3⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_034_mul_4_4 : gNorm (gMul ⟨4, 4⟩ ⟨5, 2⟩) = gNorm ⟨4, 4⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_035_mul_4_5 : gNorm (gMul ⟨4, 5⟩ ⟨5, 2⟩) = gNorm ⟨4, 5⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_036_mul_4_6 : gNorm (gMul ⟨4, 6⟩ ⟨5, 2⟩) = gNorm ⟨4, 6⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_037_mul_4_7 : gNorm (gMul ⟨4, 7⟩ ⟨5, 2⟩) = gNorm ⟨4, 7⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_038_mul_4_8 : gNorm (gMul ⟨4, 8⟩ ⟨5, 2⟩) = gNorm ⟨4, 8⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_039_mul_4_9 : gNorm (gMul ⟨4, 9⟩ ⟨5, 2⟩) = gNorm ⟨4, 9⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_040_mul_4_10 : gNorm (gMul ⟨4, 10⟩ ⟨5, 2⟩) = gNorm ⟨4, 10⟩ * gNorm ⟨5, 2⟩ := by decide
theorem gn_041_mul_5_1 : gNorm (gMul ⟨5, 1⟩ ⟨6, 2⟩) = gNorm ⟨5, 1⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_042_mul_5_2 : gNorm (gMul ⟨5, 2⟩ ⟨6, 2⟩) = gNorm ⟨5, 2⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_043_mul_5_3 : gNorm (gMul ⟨5, 3⟩ ⟨6, 2⟩) = gNorm ⟨5, 3⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_044_mul_5_4 : gNorm (gMul ⟨5, 4⟩ ⟨6, 2⟩) = gNorm ⟨5, 4⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_045_mul_5_5 : gNorm (gMul ⟨5, 5⟩ ⟨6, 2⟩) = gNorm ⟨5, 5⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_046_mul_5_6 : gNorm (gMul ⟨5, 6⟩ ⟨6, 2⟩) = gNorm ⟨5, 6⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_047_mul_5_7 : gNorm (gMul ⟨5, 7⟩ ⟨6, 2⟩) = gNorm ⟨5, 7⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_048_mul_5_8 : gNorm (gMul ⟨5, 8⟩ ⟨6, 2⟩) = gNorm ⟨5, 8⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_049_mul_5_9 : gNorm (gMul ⟨5, 9⟩ ⟨6, 2⟩) = gNorm ⟨5, 9⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_050_mul_5_10 : gNorm (gMul ⟨5, 10⟩ ⟨6, 2⟩) = gNorm ⟨5, 10⟩ * gNorm ⟨6, 2⟩ := by decide
theorem gn_051_mul_6_1 : gNorm (gMul ⟨6, 1⟩ ⟨7, 2⟩) = gNorm ⟨6, 1⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_052_mul_6_2 : gNorm (gMul ⟨6, 2⟩ ⟨7, 2⟩) = gNorm ⟨6, 2⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_053_mul_6_3 : gNorm (gMul ⟨6, 3⟩ ⟨7, 2⟩) = gNorm ⟨6, 3⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_054_mul_6_4 : gNorm (gMul ⟨6, 4⟩ ⟨7, 2⟩) = gNorm ⟨6, 4⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_055_mul_6_5 : gNorm (gMul ⟨6, 5⟩ ⟨7, 2⟩) = gNorm ⟨6, 5⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_056_mul_6_6 : gNorm (gMul ⟨6, 6⟩ ⟨7, 2⟩) = gNorm ⟨6, 6⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_057_mul_6_7 : gNorm (gMul ⟨6, 7⟩ ⟨7, 2⟩) = gNorm ⟨6, 7⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_058_mul_6_8 : gNorm (gMul ⟨6, 8⟩ ⟨7, 2⟩) = gNorm ⟨6, 8⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_059_mul_6_9 : gNorm (gMul ⟨6, 9⟩ ⟨7, 2⟩) = gNorm ⟨6, 9⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_060_mul_6_10 : gNorm (gMul ⟨6, 10⟩ ⟨7, 2⟩) = gNorm ⟨6, 10⟩ * gNorm ⟨7, 2⟩ := by decide
theorem gn_061_mul_7_1 : gNorm (gMul ⟨7, 1⟩ ⟨8, 2⟩) = gNorm ⟨7, 1⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_062_mul_7_2 : gNorm (gMul ⟨7, 2⟩ ⟨8, 2⟩) = gNorm ⟨7, 2⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_063_mul_7_3 : gNorm (gMul ⟨7, 3⟩ ⟨8, 2⟩) = gNorm ⟨7, 3⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_064_mul_7_4 : gNorm (gMul ⟨7, 4⟩ ⟨8, 2⟩) = gNorm ⟨7, 4⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_065_mul_7_5 : gNorm (gMul ⟨7, 5⟩ ⟨8, 2⟩) = gNorm ⟨7, 5⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_066_mul_7_6 : gNorm (gMul ⟨7, 6⟩ ⟨8, 2⟩) = gNorm ⟨7, 6⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_067_mul_7_7 : gNorm (gMul ⟨7, 7⟩ ⟨8, 2⟩) = gNorm ⟨7, 7⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_068_mul_7_8 : gNorm (gMul ⟨7, 8⟩ ⟨8, 2⟩) = gNorm ⟨7, 8⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_069_mul_7_9 : gNorm (gMul ⟨7, 9⟩ ⟨8, 2⟩) = gNorm ⟨7, 9⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_070_mul_7_10 : gNorm (gMul ⟨7, 10⟩ ⟨8, 2⟩) = gNorm ⟨7, 10⟩ * gNorm ⟨8, 2⟩ := by decide
theorem gn_071_mul_8_1 : gNorm (gMul ⟨8, 1⟩ ⟨9, 2⟩) = gNorm ⟨8, 1⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_072_mul_8_2 : gNorm (gMul ⟨8, 2⟩ ⟨9, 2⟩) = gNorm ⟨8, 2⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_073_mul_8_3 : gNorm (gMul ⟨8, 3⟩ ⟨9, 2⟩) = gNorm ⟨8, 3⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_074_mul_8_4 : gNorm (gMul ⟨8, 4⟩ ⟨9, 2⟩) = gNorm ⟨8, 4⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_075_mul_8_5 : gNorm (gMul ⟨8, 5⟩ ⟨9, 2⟩) = gNorm ⟨8, 5⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_076_mul_8_6 : gNorm (gMul ⟨8, 6⟩ ⟨9, 2⟩) = gNorm ⟨8, 6⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_077_mul_8_7 : gNorm (gMul ⟨8, 7⟩ ⟨9, 2⟩) = gNorm ⟨8, 7⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_078_mul_8_8 : gNorm (gMul ⟨8, 8⟩ ⟨9, 2⟩) = gNorm ⟨8, 8⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_079_mul_8_9 : gNorm (gMul ⟨8, 9⟩ ⟨9, 2⟩) = gNorm ⟨8, 9⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_080_mul_8_10 : gNorm (gMul ⟨8, 10⟩ ⟨9, 2⟩) = gNorm ⟨8, 10⟩ * gNorm ⟨9, 2⟩ := by decide
theorem gn_081_mul_9_1 : gNorm (gMul ⟨9, 1⟩ ⟨10, 2⟩) = gNorm ⟨9, 1⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_082_mul_9_2 : gNorm (gMul ⟨9, 2⟩ ⟨10, 2⟩) = gNorm ⟨9, 2⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_083_mul_9_3 : gNorm (gMul ⟨9, 3⟩ ⟨10, 2⟩) = gNorm ⟨9, 3⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_084_mul_9_4 : gNorm (gMul ⟨9, 4⟩ ⟨10, 2⟩) = gNorm ⟨9, 4⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_085_mul_9_5 : gNorm (gMul ⟨9, 5⟩ ⟨10, 2⟩) = gNorm ⟨9, 5⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_086_mul_9_6 : gNorm (gMul ⟨9, 6⟩ ⟨10, 2⟩) = gNorm ⟨9, 6⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_087_mul_9_7 : gNorm (gMul ⟨9, 7⟩ ⟨10, 2⟩) = gNorm ⟨9, 7⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_088_mul_9_8 : gNorm (gMul ⟨9, 8⟩ ⟨10, 2⟩) = gNorm ⟨9, 8⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_089_mul_9_9 : gNorm (gMul ⟨9, 9⟩ ⟨10, 2⟩) = gNorm ⟨9, 9⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_090_mul_9_10 : gNorm (gMul ⟨9, 10⟩ ⟨10, 2⟩) = gNorm ⟨9, 10⟩ * gNorm ⟨10, 2⟩ := by decide
theorem gn_091_mul_10_1 : gNorm (gMul ⟨10, 1⟩ ⟨11, 2⟩) = gNorm ⟨10, 1⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_092_mul_10_2 : gNorm (gMul ⟨10, 2⟩ ⟨11, 2⟩) = gNorm ⟨10, 2⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_093_mul_10_3 : gNorm (gMul ⟨10, 3⟩ ⟨11, 2⟩) = gNorm ⟨10, 3⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_094_mul_10_4 : gNorm (gMul ⟨10, 4⟩ ⟨11, 2⟩) = gNorm ⟨10, 4⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_095_mul_10_5 : gNorm (gMul ⟨10, 5⟩ ⟨11, 2⟩) = gNorm ⟨10, 5⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_096_mul_10_6 : gNorm (gMul ⟨10, 6⟩ ⟨11, 2⟩) = gNorm ⟨10, 6⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_097_mul_10_7 : gNorm (gMul ⟨10, 7⟩ ⟨11, 2⟩) = gNorm ⟨10, 7⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_098_mul_10_8 : gNorm (gMul ⟨10, 8⟩ ⟨11, 2⟩) = gNorm ⟨10, 8⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_099_mul_10_9 : gNorm (gMul ⟨10, 9⟩ ⟨11, 2⟩) = gNorm ⟨10, 9⟩ * gNorm ⟨11, 2⟩ := by decide
theorem gn_100_mul_10_10 : gNorm (gMul ⟨10, 10⟩ ⟨11, 2⟩) = gNorm ⟨10, 10⟩ * gNorm ⟨11, 2⟩ := by decide
end MinedFam44GaussianNorms
