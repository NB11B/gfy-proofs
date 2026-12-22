import DTBRCore
namespace MinedFam47QuaternionNorms
open DTBRCore
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.w0 * q.w0 - p.w1 * q.w1 - p.w2 * q.w2 - p.w3 * q.w3,
   p.w0 * q.w1 + p.w1 * q.w0 + p.w2 * q.w3 - p.w3 * q.w2,
   p.w0 * q.w2 - p.w1 * q.w3 + p.w2 * q.w0 + p.w3 * q.w1,
   p.w0 * q.w3 + p.w1 * q.w2 - p.w2 * q.w1 + p.w3 * q.w0⟩
def qNorm (p : DTBR4) : Int := p.w0 * p.w0 + p.w1 * p.w1 + p.w2 * p.w2 + p.w3 * p.w3

theorem qn_001_euler4sq_1_1 : qNorm (qMul ⟨1, 1, 1, 2⟩ ⟨2, 1, 1, 1⟩) = qNorm ⟨1, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 1⟩ := by decide
theorem qn_002_euler4sq_1_2 : qNorm (qMul ⟨1, 2, 1, 2⟩ ⟨2, 1, 2, 1⟩) = qNorm ⟨1, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 1⟩ := by decide
theorem qn_003_euler4sq_1_3 : qNorm (qMul ⟨1, 3, 1, 2⟩ ⟨2, 1, 3, 1⟩) = qNorm ⟨1, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 1⟩ := by decide
theorem qn_004_euler4sq_1_4 : qNorm (qMul ⟨1, 4, 1, 2⟩ ⟨2, 1, 4, 1⟩) = qNorm ⟨1, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 1⟩ := by decide
theorem qn_005_euler4sq_1_5 : qNorm (qMul ⟨1, 5, 1, 2⟩ ⟨2, 1, 5, 1⟩) = qNorm ⟨1, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 1⟩ := by decide
theorem qn_006_euler4sq_1_6 : qNorm (qMul ⟨1, 6, 1, 2⟩ ⟨2, 1, 6, 1⟩) = qNorm ⟨1, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 1⟩ := by decide
theorem qn_007_euler4sq_1_7 : qNorm (qMul ⟨1, 7, 1, 2⟩ ⟨2, 1, 7, 1⟩) = qNorm ⟨1, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 1⟩ := by decide
theorem qn_008_euler4sq_1_8 : qNorm (qMul ⟨1, 8, 1, 2⟩ ⟨2, 1, 8, 1⟩) = qNorm ⟨1, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 1⟩ := by decide
theorem qn_009_euler4sq_1_9 : qNorm (qMul ⟨1, 9, 1, 2⟩ ⟨2, 1, 9, 1⟩) = qNorm ⟨1, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 1⟩ := by decide
theorem qn_010_euler4sq_1_10 : qNorm (qMul ⟨1, 10, 1, 2⟩ ⟨2, 1, 10, 1⟩) = qNorm ⟨1, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 1⟩ := by decide
theorem qn_011_euler4sq_2_1 : qNorm (qMul ⟨2, 1, 1, 2⟩ ⟨2, 1, 1, 2⟩) = qNorm ⟨2, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 2⟩ := by decide
theorem qn_012_euler4sq_2_2 : qNorm (qMul ⟨2, 2, 1, 2⟩ ⟨2, 1, 2, 2⟩) = qNorm ⟨2, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 2⟩ := by decide
theorem qn_013_euler4sq_2_3 : qNorm (qMul ⟨2, 3, 1, 2⟩ ⟨2, 1, 3, 2⟩) = qNorm ⟨2, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 2⟩ := by decide
theorem qn_014_euler4sq_2_4 : qNorm (qMul ⟨2, 4, 1, 2⟩ ⟨2, 1, 4, 2⟩) = qNorm ⟨2, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 2⟩ := by decide
theorem qn_015_euler4sq_2_5 : qNorm (qMul ⟨2, 5, 1, 2⟩ ⟨2, 1, 5, 2⟩) = qNorm ⟨2, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 2⟩ := by decide
theorem qn_016_euler4sq_2_6 : qNorm (qMul ⟨2, 6, 1, 2⟩ ⟨2, 1, 6, 2⟩) = qNorm ⟨2, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 2⟩ := by decide
theorem qn_017_euler4sq_2_7 : qNorm (qMul ⟨2, 7, 1, 2⟩ ⟨2, 1, 7, 2⟩) = qNorm ⟨2, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 2⟩ := by decide
theorem qn_018_euler4sq_2_8 : qNorm (qMul ⟨2, 8, 1, 2⟩ ⟨2, 1, 8, 2⟩) = qNorm ⟨2, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 2⟩ := by decide
theorem qn_019_euler4sq_2_9 : qNorm (qMul ⟨2, 9, 1, 2⟩ ⟨2, 1, 9, 2⟩) = qNorm ⟨2, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 2⟩ := by decide
theorem qn_020_euler4sq_2_10 : qNorm (qMul ⟨2, 10, 1, 2⟩ ⟨2, 1, 10, 2⟩) = qNorm ⟨2, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 2⟩ := by decide
theorem qn_021_euler4sq_3_1 : qNorm (qMul ⟨3, 1, 1, 2⟩ ⟨2, 1, 1, 3⟩) = qNorm ⟨3, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 3⟩ := by decide
theorem qn_022_euler4sq_3_2 : qNorm (qMul ⟨3, 2, 1, 2⟩ ⟨2, 1, 2, 3⟩) = qNorm ⟨3, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 3⟩ := by decide
theorem qn_023_euler4sq_3_3 : qNorm (qMul ⟨3, 3, 1, 2⟩ ⟨2, 1, 3, 3⟩) = qNorm ⟨3, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 3⟩ := by decide
theorem qn_024_euler4sq_3_4 : qNorm (qMul ⟨3, 4, 1, 2⟩ ⟨2, 1, 4, 3⟩) = qNorm ⟨3, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 3⟩ := by decide
theorem qn_025_euler4sq_3_5 : qNorm (qMul ⟨3, 5, 1, 2⟩ ⟨2, 1, 5, 3⟩) = qNorm ⟨3, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 3⟩ := by decide
theorem qn_026_euler4sq_3_6 : qNorm (qMul ⟨3, 6, 1, 2⟩ ⟨2, 1, 6, 3⟩) = qNorm ⟨3, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 3⟩ := by decide
theorem qn_027_euler4sq_3_7 : qNorm (qMul ⟨3, 7, 1, 2⟩ ⟨2, 1, 7, 3⟩) = qNorm ⟨3, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 3⟩ := by decide
theorem qn_028_euler4sq_3_8 : qNorm (qMul ⟨3, 8, 1, 2⟩ ⟨2, 1, 8, 3⟩) = qNorm ⟨3, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 3⟩ := by decide
theorem qn_029_euler4sq_3_9 : qNorm (qMul ⟨3, 9, 1, 2⟩ ⟨2, 1, 9, 3⟩) = qNorm ⟨3, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 3⟩ := by decide
theorem qn_030_euler4sq_3_10 : qNorm (qMul ⟨3, 10, 1, 2⟩ ⟨2, 1, 10, 3⟩) = qNorm ⟨3, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 3⟩ := by decide
theorem qn_031_euler4sq_4_1 : qNorm (qMul ⟨4, 1, 1, 2⟩ ⟨2, 1, 1, 4⟩) = qNorm ⟨4, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 4⟩ := by decide
theorem qn_032_euler4sq_4_2 : qNorm (qMul ⟨4, 2, 1, 2⟩ ⟨2, 1, 2, 4⟩) = qNorm ⟨4, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 4⟩ := by decide
theorem qn_033_euler4sq_4_3 : qNorm (qMul ⟨4, 3, 1, 2⟩ ⟨2, 1, 3, 4⟩) = qNorm ⟨4, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 4⟩ := by decide
theorem qn_034_euler4sq_4_4 : qNorm (qMul ⟨4, 4, 1, 2⟩ ⟨2, 1, 4, 4⟩) = qNorm ⟨4, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 4⟩ := by decide
theorem qn_035_euler4sq_4_5 : qNorm (qMul ⟨4, 5, 1, 2⟩ ⟨2, 1, 5, 4⟩) = qNorm ⟨4, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 4⟩ := by decide
theorem qn_036_euler4sq_4_6 : qNorm (qMul ⟨4, 6, 1, 2⟩ ⟨2, 1, 6, 4⟩) = qNorm ⟨4, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 4⟩ := by decide
theorem qn_037_euler4sq_4_7 : qNorm (qMul ⟨4, 7, 1, 2⟩ ⟨2, 1, 7, 4⟩) = qNorm ⟨4, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 4⟩ := by decide
theorem qn_038_euler4sq_4_8 : qNorm (qMul ⟨4, 8, 1, 2⟩ ⟨2, 1, 8, 4⟩) = qNorm ⟨4, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 4⟩ := by decide
theorem qn_039_euler4sq_4_9 : qNorm (qMul ⟨4, 9, 1, 2⟩ ⟨2, 1, 9, 4⟩) = qNorm ⟨4, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 4⟩ := by decide
theorem qn_040_euler4sq_4_10 : qNorm (qMul ⟨4, 10, 1, 2⟩ ⟨2, 1, 10, 4⟩) = qNorm ⟨4, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 4⟩ := by decide
theorem qn_041_euler4sq_5_1 : qNorm (qMul ⟨5, 1, 1, 2⟩ ⟨2, 1, 1, 5⟩) = qNorm ⟨5, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 5⟩ := by decide
theorem qn_042_euler4sq_5_2 : qNorm (qMul ⟨5, 2, 1, 2⟩ ⟨2, 1, 2, 5⟩) = qNorm ⟨5, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 5⟩ := by decide
theorem qn_043_euler4sq_5_3 : qNorm (qMul ⟨5, 3, 1, 2⟩ ⟨2, 1, 3, 5⟩) = qNorm ⟨5, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 5⟩ := by decide
theorem qn_044_euler4sq_5_4 : qNorm (qMul ⟨5, 4, 1, 2⟩ ⟨2, 1, 4, 5⟩) = qNorm ⟨5, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 5⟩ := by decide
theorem qn_045_euler4sq_5_5 : qNorm (qMul ⟨5, 5, 1, 2⟩ ⟨2, 1, 5, 5⟩) = qNorm ⟨5, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 5⟩ := by decide
theorem qn_046_euler4sq_5_6 : qNorm (qMul ⟨5, 6, 1, 2⟩ ⟨2, 1, 6, 5⟩) = qNorm ⟨5, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 5⟩ := by decide
theorem qn_047_euler4sq_5_7 : qNorm (qMul ⟨5, 7, 1, 2⟩ ⟨2, 1, 7, 5⟩) = qNorm ⟨5, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 5⟩ := by decide
theorem qn_048_euler4sq_5_8 : qNorm (qMul ⟨5, 8, 1, 2⟩ ⟨2, 1, 8, 5⟩) = qNorm ⟨5, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 5⟩ := by decide
theorem qn_049_euler4sq_5_9 : qNorm (qMul ⟨5, 9, 1, 2⟩ ⟨2, 1, 9, 5⟩) = qNorm ⟨5, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 5⟩ := by decide
theorem qn_050_euler4sq_5_10 : qNorm (qMul ⟨5, 10, 1, 2⟩ ⟨2, 1, 10, 5⟩) = qNorm ⟨5, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 5⟩ := by decide
theorem qn_051_euler4sq_6_1 : qNorm (qMul ⟨6, 1, 1, 2⟩ ⟨2, 1, 1, 6⟩) = qNorm ⟨6, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 6⟩ := by decide
theorem qn_052_euler4sq_6_2 : qNorm (qMul ⟨6, 2, 1, 2⟩ ⟨2, 1, 2, 6⟩) = qNorm ⟨6, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 6⟩ := by decide
theorem qn_053_euler4sq_6_3 : qNorm (qMul ⟨6, 3, 1, 2⟩ ⟨2, 1, 3, 6⟩) = qNorm ⟨6, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 6⟩ := by decide
theorem qn_054_euler4sq_6_4 : qNorm (qMul ⟨6, 4, 1, 2⟩ ⟨2, 1, 4, 6⟩) = qNorm ⟨6, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 6⟩ := by decide
theorem qn_055_euler4sq_6_5 : qNorm (qMul ⟨6, 5, 1, 2⟩ ⟨2, 1, 5, 6⟩) = qNorm ⟨6, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 6⟩ := by decide
theorem qn_056_euler4sq_6_6 : qNorm (qMul ⟨6, 6, 1, 2⟩ ⟨2, 1, 6, 6⟩) = qNorm ⟨6, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 6⟩ := by decide
theorem qn_057_euler4sq_6_7 : qNorm (qMul ⟨6, 7, 1, 2⟩ ⟨2, 1, 7, 6⟩) = qNorm ⟨6, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 6⟩ := by decide
theorem qn_058_euler4sq_6_8 : qNorm (qMul ⟨6, 8, 1, 2⟩ ⟨2, 1, 8, 6⟩) = qNorm ⟨6, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 6⟩ := by decide
theorem qn_059_euler4sq_6_9 : qNorm (qMul ⟨6, 9, 1, 2⟩ ⟨2, 1, 9, 6⟩) = qNorm ⟨6, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 6⟩ := by decide
theorem qn_060_euler4sq_6_10 : qNorm (qMul ⟨6, 10, 1, 2⟩ ⟨2, 1, 10, 6⟩) = qNorm ⟨6, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 6⟩ := by decide
theorem qn_061_euler4sq_7_1 : qNorm (qMul ⟨7, 1, 1, 2⟩ ⟨2, 1, 1, 7⟩) = qNorm ⟨7, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 7⟩ := by decide
theorem qn_062_euler4sq_7_2 : qNorm (qMul ⟨7, 2, 1, 2⟩ ⟨2, 1, 2, 7⟩) = qNorm ⟨7, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 7⟩ := by decide
theorem qn_063_euler4sq_7_3 : qNorm (qMul ⟨7, 3, 1, 2⟩ ⟨2, 1, 3, 7⟩) = qNorm ⟨7, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 7⟩ := by decide
theorem qn_064_euler4sq_7_4 : qNorm (qMul ⟨7, 4, 1, 2⟩ ⟨2, 1, 4, 7⟩) = qNorm ⟨7, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 7⟩ := by decide
theorem qn_065_euler4sq_7_5 : qNorm (qMul ⟨7, 5, 1, 2⟩ ⟨2, 1, 5, 7⟩) = qNorm ⟨7, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 7⟩ := by decide
theorem qn_066_euler4sq_7_6 : qNorm (qMul ⟨7, 6, 1, 2⟩ ⟨2, 1, 6, 7⟩) = qNorm ⟨7, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 7⟩ := by decide
theorem qn_067_euler4sq_7_7 : qNorm (qMul ⟨7, 7, 1, 2⟩ ⟨2, 1, 7, 7⟩) = qNorm ⟨7, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 7⟩ := by decide
theorem qn_068_euler4sq_7_8 : qNorm (qMul ⟨7, 8, 1, 2⟩ ⟨2, 1, 8, 7⟩) = qNorm ⟨7, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 7⟩ := by decide
theorem qn_069_euler4sq_7_9 : qNorm (qMul ⟨7, 9, 1, 2⟩ ⟨2, 1, 9, 7⟩) = qNorm ⟨7, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 7⟩ := by decide
theorem qn_070_euler4sq_7_10 : qNorm (qMul ⟨7, 10, 1, 2⟩ ⟨2, 1, 10, 7⟩) = qNorm ⟨7, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 7⟩ := by decide
theorem qn_071_euler4sq_8_1 : qNorm (qMul ⟨8, 1, 1, 2⟩ ⟨2, 1, 1, 8⟩) = qNorm ⟨8, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 8⟩ := by decide
theorem qn_072_euler4sq_8_2 : qNorm (qMul ⟨8, 2, 1, 2⟩ ⟨2, 1, 2, 8⟩) = qNorm ⟨8, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 8⟩ := by decide
theorem qn_073_euler4sq_8_3 : qNorm (qMul ⟨8, 3, 1, 2⟩ ⟨2, 1, 3, 8⟩) = qNorm ⟨8, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 8⟩ := by decide
theorem qn_074_euler4sq_8_4 : qNorm (qMul ⟨8, 4, 1, 2⟩ ⟨2, 1, 4, 8⟩) = qNorm ⟨8, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 8⟩ := by decide
theorem qn_075_euler4sq_8_5 : qNorm (qMul ⟨8, 5, 1, 2⟩ ⟨2, 1, 5, 8⟩) = qNorm ⟨8, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 8⟩ := by decide
theorem qn_076_euler4sq_8_6 : qNorm (qMul ⟨8, 6, 1, 2⟩ ⟨2, 1, 6, 8⟩) = qNorm ⟨8, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 8⟩ := by decide
theorem qn_077_euler4sq_8_7 : qNorm (qMul ⟨8, 7, 1, 2⟩ ⟨2, 1, 7, 8⟩) = qNorm ⟨8, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 8⟩ := by decide
theorem qn_078_euler4sq_8_8 : qNorm (qMul ⟨8, 8, 1, 2⟩ ⟨2, 1, 8, 8⟩) = qNorm ⟨8, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 8⟩ := by decide
theorem qn_079_euler4sq_8_9 : qNorm (qMul ⟨8, 9, 1, 2⟩ ⟨2, 1, 9, 8⟩) = qNorm ⟨8, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 8⟩ := by decide
theorem qn_080_euler4sq_8_10 : qNorm (qMul ⟨8, 10, 1, 2⟩ ⟨2, 1, 10, 8⟩) = qNorm ⟨8, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 8⟩ := by decide
theorem qn_081_euler4sq_9_1 : qNorm (qMul ⟨9, 1, 1, 2⟩ ⟨2, 1, 1, 9⟩) = qNorm ⟨9, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 9⟩ := by decide
theorem qn_082_euler4sq_9_2 : qNorm (qMul ⟨9, 2, 1, 2⟩ ⟨2, 1, 2, 9⟩) = qNorm ⟨9, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 9⟩ := by decide
theorem qn_083_euler4sq_9_3 : qNorm (qMul ⟨9, 3, 1, 2⟩ ⟨2, 1, 3, 9⟩) = qNorm ⟨9, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 9⟩ := by decide
theorem qn_084_euler4sq_9_4 : qNorm (qMul ⟨9, 4, 1, 2⟩ ⟨2, 1, 4, 9⟩) = qNorm ⟨9, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 9⟩ := by decide
theorem qn_085_euler4sq_9_5 : qNorm (qMul ⟨9, 5, 1, 2⟩ ⟨2, 1, 5, 9⟩) = qNorm ⟨9, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 9⟩ := by decide
theorem qn_086_euler4sq_9_6 : qNorm (qMul ⟨9, 6, 1, 2⟩ ⟨2, 1, 6, 9⟩) = qNorm ⟨9, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 9⟩ := by decide
theorem qn_087_euler4sq_9_7 : qNorm (qMul ⟨9, 7, 1, 2⟩ ⟨2, 1, 7, 9⟩) = qNorm ⟨9, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 9⟩ := by decide
theorem qn_088_euler4sq_9_8 : qNorm (qMul ⟨9, 8, 1, 2⟩ ⟨2, 1, 8, 9⟩) = qNorm ⟨9, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 9⟩ := by decide
theorem qn_089_euler4sq_9_9 : qNorm (qMul ⟨9, 9, 1, 2⟩ ⟨2, 1, 9, 9⟩) = qNorm ⟨9, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 9⟩ := by decide
theorem qn_090_euler4sq_9_10 : qNorm (qMul ⟨9, 10, 1, 2⟩ ⟨2, 1, 10, 9⟩) = qNorm ⟨9, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 9⟩ := by decide
theorem qn_091_euler4sq_10_1 : qNorm (qMul ⟨10, 1, 1, 2⟩ ⟨2, 1, 1, 10⟩) = qNorm ⟨10, 1, 1, 2⟩ * qNorm ⟨2, 1, 1, 10⟩ := by decide
theorem qn_092_euler4sq_10_2 : qNorm (qMul ⟨10, 2, 1, 2⟩ ⟨2, 1, 2, 10⟩) = qNorm ⟨10, 2, 1, 2⟩ * qNorm ⟨2, 1, 2, 10⟩ := by decide
theorem qn_093_euler4sq_10_3 : qNorm (qMul ⟨10, 3, 1, 2⟩ ⟨2, 1, 3, 10⟩) = qNorm ⟨10, 3, 1, 2⟩ * qNorm ⟨2, 1, 3, 10⟩ := by decide
theorem qn_094_euler4sq_10_4 : qNorm (qMul ⟨10, 4, 1, 2⟩ ⟨2, 1, 4, 10⟩) = qNorm ⟨10, 4, 1, 2⟩ * qNorm ⟨2, 1, 4, 10⟩ := by decide
theorem qn_095_euler4sq_10_5 : qNorm (qMul ⟨10, 5, 1, 2⟩ ⟨2, 1, 5, 10⟩) = qNorm ⟨10, 5, 1, 2⟩ * qNorm ⟨2, 1, 5, 10⟩ := by decide
theorem qn_096_euler4sq_10_6 : qNorm (qMul ⟨10, 6, 1, 2⟩ ⟨2, 1, 6, 10⟩) = qNorm ⟨10, 6, 1, 2⟩ * qNorm ⟨2, 1, 6, 10⟩ := by decide
theorem qn_097_euler4sq_10_7 : qNorm (qMul ⟨10, 7, 1, 2⟩ ⟨2, 1, 7, 10⟩) = qNorm ⟨10, 7, 1, 2⟩ * qNorm ⟨2, 1, 7, 10⟩ := by decide
theorem qn_098_euler4sq_10_8 : qNorm (qMul ⟨10, 8, 1, 2⟩ ⟨2, 1, 8, 10⟩) = qNorm ⟨10, 8, 1, 2⟩ * qNorm ⟨2, 1, 8, 10⟩ := by decide
theorem qn_099_euler4sq_10_9 : qNorm (qMul ⟨10, 9, 1, 2⟩ ⟨2, 1, 9, 10⟩) = qNorm ⟨10, 9, 1, 2⟩ * qNorm ⟨2, 1, 9, 10⟩ := by decide
theorem qn_100_euler4sq_10_10 : qNorm (qMul ⟨10, 10, 1, 2⟩ ⟨2, 1, 10, 10⟩) = qNorm ⟨10, 10, 1, 2⟩ * qNorm ⟨2, 1, 10, 10⟩ := by decide
end MinedFam47QuaternionNorms
