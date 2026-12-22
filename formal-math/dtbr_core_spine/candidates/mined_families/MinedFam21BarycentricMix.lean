import DTBRCore
namespace MinedFam21BarycentricMix
open DTBRCore
def mixMid01Cleared (p : Int) (s : DTBR4) : DTBR4 :=
  ⟨(p - 1) * s.w0 + s.w1, s.w0 + (p - 1) * s.w1, p * s.w2, p * s.w3⟩
def omega4 (s : DTBR4) : Int := s.w0 + s.w1 + s.w2 + s.w3
theorem mixMid01_scales_omega (p : Int) (s : DTBR4) : omega4 (mixMid01Cleared p s) = p * omega4 s := by unfold omega4 mixMid01Cleared; grind
theorem mixMid01_centroid_fixed (p c : Int) : mixMid01Cleared p ⟨c, c, c, c⟩ = ⟨p*c, p*c, p*c, p*c⟩ := by unfold mixMid01Cleared; congr 1 <;> grind

theorem bm_001_omega_scaled_p2 (s : DTBR4) : omega4 (mixMid01Cleared 2 s) = 2 * omega4 s := mixMid01_scales_omega 2 s
theorem bm_002_omega_scaled_p3 (s : DTBR4) : omega4 (mixMid01Cleared 3 s) = 3 * omega4 s := mixMid01_scales_omega 3 s
theorem bm_003_omega_scaled_p4 (s : DTBR4) : omega4 (mixMid01Cleared 4 s) = 4 * omega4 s := mixMid01_scales_omega 4 s
theorem bm_004_omega_scaled_p5 (s : DTBR4) : omega4 (mixMid01Cleared 5 s) = 5 * omega4 s := mixMid01_scales_omega 5 s
theorem bm_005_omega_scaled_p6 (s : DTBR4) : omega4 (mixMid01Cleared 6 s) = 6 * omega4 s := mixMid01_scales_omega 6 s
theorem bm_006_omega_scaled_p7 (s : DTBR4) : omega4 (mixMid01Cleared 7 s) = 7 * omega4 s := mixMid01_scales_omega 7 s
theorem bm_007_omega_scaled_p8 (s : DTBR4) : omega4 (mixMid01Cleared 8 s) = 8 * omega4 s := mixMid01_scales_omega 8 s
theorem bm_008_omega_scaled_p9 (s : DTBR4) : omega4 (mixMid01Cleared 9 s) = 9 * omega4 s := mixMid01_scales_omega 9 s
theorem bm_009_omega_scaled_p10 (s : DTBR4) : omega4 (mixMid01Cleared 10 s) = 10 * omega4 s := mixMid01_scales_omega 10 s
theorem bm_010_omega_scaled_p11 (s : DTBR4) : omega4 (mixMid01Cleared 11 s) = 11 * omega4 s := mixMid01_scales_omega 11 s
theorem bm_011_omega_scaled_p12 (s : DTBR4) : omega4 (mixMid01Cleared 12 s) = 12 * omega4 s := mixMid01_scales_omega 12 s
theorem bm_012_omega_scaled_p13 (s : DTBR4) : omega4 (mixMid01Cleared 13 s) = 13 * omega4 s := mixMid01_scales_omega 13 s
theorem bm_013_omega_scaled_p14 (s : DTBR4) : omega4 (mixMid01Cleared 14 s) = 14 * omega4 s := mixMid01_scales_omega 14 s
theorem bm_014_omega_scaled_p15 (s : DTBR4) : omega4 (mixMid01Cleared 15 s) = 15 * omega4 s := mixMid01_scales_omega 15 s
theorem bm_015_omega_scaled_p16 (s : DTBR4) : omega4 (mixMid01Cleared 16 s) = 16 * omega4 s := mixMid01_scales_omega 16 s
theorem bm_016_omega_scaled_p17 (s : DTBR4) : omega4 (mixMid01Cleared 17 s) = 17 * omega4 s := mixMid01_scales_omega 17 s
theorem bm_017_omega_scaled_p18 (s : DTBR4) : omega4 (mixMid01Cleared 18 s) = 18 * omega4 s := mixMid01_scales_omega 18 s
theorem bm_018_omega_scaled_p19 (s : DTBR4) : omega4 (mixMid01Cleared 19 s) = 19 * omega4 s := mixMid01_scales_omega 19 s
theorem bm_019_omega_scaled_p20 (s : DTBR4) : omega4 (mixMid01Cleared 20 s) = 20 * omega4 s := mixMid01_scales_omega 20 s
theorem bm_020_omega_scaled_p21 (s : DTBR4) : omega4 (mixMid01Cleared 21 s) = 21 * omega4 s := mixMid01_scales_omega 21 s
theorem bm_021_omega_scaled_p22 (s : DTBR4) : omega4 (mixMid01Cleared 22 s) = 22 * omega4 s := mixMid01_scales_omega 22 s
theorem bm_022_omega_scaled_p23 (s : DTBR4) : omega4 (mixMid01Cleared 23 s) = 23 * omega4 s := mixMid01_scales_omega 23 s
theorem bm_023_omega_scaled_p24 (s : DTBR4) : omega4 (mixMid01Cleared 24 s) = 24 * omega4 s := mixMid01_scales_omega 24 s
theorem bm_024_omega_scaled_p25 (s : DTBR4) : omega4 (mixMid01Cleared 25 s) = 25 * omega4 s := mixMid01_scales_omega 25 s
theorem bm_025_omega_scaled_p26 (s : DTBR4) : omega4 (mixMid01Cleared 26 s) = 26 * omega4 s := mixMid01_scales_omega 26 s
theorem bm_026_omega_scaled_p27 (s : DTBR4) : omega4 (mixMid01Cleared 27 s) = 27 * omega4 s := mixMid01_scales_omega 27 s
theorem bm_027_omega_scaled_p28 (s : DTBR4) : omega4 (mixMid01Cleared 28 s) = 28 * omega4 s := mixMid01_scales_omega 28 s
theorem bm_028_omega_scaled_p29 (s : DTBR4) : omega4 (mixMid01Cleared 29 s) = 29 * omega4 s := mixMid01_scales_omega 29 s
theorem bm_029_omega_scaled_p30 (s : DTBR4) : omega4 (mixMid01Cleared 30 s) = 30 * omega4 s := mixMid01_scales_omega 30 s
theorem bm_030_omega_scaled_p31 (s : DTBR4) : omega4 (mixMid01Cleared 31 s) = 31 * omega4 s := mixMid01_scales_omega 31 s
theorem bm_031_omega_scaled_p32 (s : DTBR4) : omega4 (mixMid01Cleared 32 s) = 32 * omega4 s := mixMid01_scales_omega 32 s
theorem bm_032_omega_scaled_p33 (s : DTBR4) : omega4 (mixMid01Cleared 33 s) = 33 * omega4 s := mixMid01_scales_omega 33 s
theorem bm_033_omega_scaled_p34 (s : DTBR4) : omega4 (mixMid01Cleared 34 s) = 34 * omega4 s := mixMid01_scales_omega 34 s
theorem bm_034_omega_scaled_p35 (s : DTBR4) : omega4 (mixMid01Cleared 35 s) = 35 * omega4 s := mixMid01_scales_omega 35 s
theorem bm_035_omega_scaled_p36 (s : DTBR4) : omega4 (mixMid01Cleared 36 s) = 36 * omega4 s := mixMid01_scales_omega 36 s
theorem bm_036_omega_scaled_p37 (s : DTBR4) : omega4 (mixMid01Cleared 37 s) = 37 * omega4 s := mixMid01_scales_omega 37 s
theorem bm_037_omega_scaled_p38 (s : DTBR4) : omega4 (mixMid01Cleared 38 s) = 38 * omega4 s := mixMid01_scales_omega 38 s
theorem bm_038_omega_scaled_p39 (s : DTBR4) : omega4 (mixMid01Cleared 39 s) = 39 * omega4 s := mixMid01_scales_omega 39 s
theorem bm_039_omega_scaled_p40 (s : DTBR4) : omega4 (mixMid01Cleared 40 s) = 40 * omega4 s := mixMid01_scales_omega 40 s
theorem bm_040_omega_scaled_p41 (s : DTBR4) : omega4 (mixMid01Cleared 41 s) = 41 * omega4 s := mixMid01_scales_omega 41 s
theorem bm_041_omega_scaled_p42 (s : DTBR4) : omega4 (mixMid01Cleared 42 s) = 42 * omega4 s := mixMid01_scales_omega 42 s
theorem bm_042_omega_scaled_p43 (s : DTBR4) : omega4 (mixMid01Cleared 43 s) = 43 * omega4 s := mixMid01_scales_omega 43 s
theorem bm_043_omega_scaled_p44 (s : DTBR4) : omega4 (mixMid01Cleared 44 s) = 44 * omega4 s := mixMid01_scales_omega 44 s
theorem bm_044_omega_scaled_p45 (s : DTBR4) : omega4 (mixMid01Cleared 45 s) = 45 * omega4 s := mixMid01_scales_omega 45 s
theorem bm_045_omega_scaled_p46 (s : DTBR4) : omega4 (mixMid01Cleared 46 s) = 46 * omega4 s := mixMid01_scales_omega 46 s
theorem bm_046_omega_scaled_p47 (s : DTBR4) : omega4 (mixMid01Cleared 47 s) = 47 * omega4 s := mixMid01_scales_omega 47 s
theorem bm_047_omega_scaled_p48 (s : DTBR4) : omega4 (mixMid01Cleared 48 s) = 48 * omega4 s := mixMid01_scales_omega 48 s
theorem bm_048_omega_scaled_p49 (s : DTBR4) : omega4 (mixMid01Cleared 49 s) = 49 * omega4 s := mixMid01_scales_omega 49 s
theorem bm_049_omega_scaled_p50 (s : DTBR4) : omega4 (mixMid01Cleared 50 s) = 50 * omega4 s := mixMid01_scales_omega 50 s
theorem bm_050_omega_scaled_p51 (s : DTBR4) : omega4 (mixMid01Cleared 51 s) = 51 * omega4 s := mixMid01_scales_omega 51 s
theorem bm_051_centroid_fixed_p2 (c : Int) : mixMid01Cleared 2 ⟨c,c,c,c⟩ = ⟨2*c,2*c,2*c,2*c⟩ := mixMid01_centroid_fixed 2 c
theorem bm_052_centroid_fixed_p3 (c : Int) : mixMid01Cleared 3 ⟨c,c,c,c⟩ = ⟨3*c,3*c,3*c,3*c⟩ := mixMid01_centroid_fixed 3 c
theorem bm_053_centroid_fixed_p4 (c : Int) : mixMid01Cleared 4 ⟨c,c,c,c⟩ = ⟨4*c,4*c,4*c,4*c⟩ := mixMid01_centroid_fixed 4 c
theorem bm_054_centroid_fixed_p5 (c : Int) : mixMid01Cleared 5 ⟨c,c,c,c⟩ = ⟨5*c,5*c,5*c,5*c⟩ := mixMid01_centroid_fixed 5 c
theorem bm_055_centroid_fixed_p6 (c : Int) : mixMid01Cleared 6 ⟨c,c,c,c⟩ = ⟨6*c,6*c,6*c,6*c⟩ := mixMid01_centroid_fixed 6 c
theorem bm_056_centroid_fixed_p7 (c : Int) : mixMid01Cleared 7 ⟨c,c,c,c⟩ = ⟨7*c,7*c,7*c,7*c⟩ := mixMid01_centroid_fixed 7 c
theorem bm_057_centroid_fixed_p8 (c : Int) : mixMid01Cleared 8 ⟨c,c,c,c⟩ = ⟨8*c,8*c,8*c,8*c⟩ := mixMid01_centroid_fixed 8 c
theorem bm_058_centroid_fixed_p9 (c : Int) : mixMid01Cleared 9 ⟨c,c,c,c⟩ = ⟨9*c,9*c,9*c,9*c⟩ := mixMid01_centroid_fixed 9 c
theorem bm_059_centroid_fixed_p10 (c : Int) : mixMid01Cleared 10 ⟨c,c,c,c⟩ = ⟨10*c,10*c,10*c,10*c⟩ := mixMid01_centroid_fixed 10 c
theorem bm_060_centroid_fixed_p11 (c : Int) : mixMid01Cleared 11 ⟨c,c,c,c⟩ = ⟨11*c,11*c,11*c,11*c⟩ := mixMid01_centroid_fixed 11 c
theorem bm_061_centroid_fixed_p12 (c : Int) : mixMid01Cleared 12 ⟨c,c,c,c⟩ = ⟨12*c,12*c,12*c,12*c⟩ := mixMid01_centroid_fixed 12 c
theorem bm_062_centroid_fixed_p13 (c : Int) : mixMid01Cleared 13 ⟨c,c,c,c⟩ = ⟨13*c,13*c,13*c,13*c⟩ := mixMid01_centroid_fixed 13 c
theorem bm_063_centroid_fixed_p14 (c : Int) : mixMid01Cleared 14 ⟨c,c,c,c⟩ = ⟨14*c,14*c,14*c,14*c⟩ := mixMid01_centroid_fixed 14 c
theorem bm_064_centroid_fixed_p15 (c : Int) : mixMid01Cleared 15 ⟨c,c,c,c⟩ = ⟨15*c,15*c,15*c,15*c⟩ := mixMid01_centroid_fixed 15 c
theorem bm_065_centroid_fixed_p16 (c : Int) : mixMid01Cleared 16 ⟨c,c,c,c⟩ = ⟨16*c,16*c,16*c,16*c⟩ := mixMid01_centroid_fixed 16 c
theorem bm_066_centroid_fixed_p17 (c : Int) : mixMid01Cleared 17 ⟨c,c,c,c⟩ = ⟨17*c,17*c,17*c,17*c⟩ := mixMid01_centroid_fixed 17 c
theorem bm_067_centroid_fixed_p18 (c : Int) : mixMid01Cleared 18 ⟨c,c,c,c⟩ = ⟨18*c,18*c,18*c,18*c⟩ := mixMid01_centroid_fixed 18 c
theorem bm_068_centroid_fixed_p19 (c : Int) : mixMid01Cleared 19 ⟨c,c,c,c⟩ = ⟨19*c,19*c,19*c,19*c⟩ := mixMid01_centroid_fixed 19 c
theorem bm_069_centroid_fixed_p20 (c : Int) : mixMid01Cleared 20 ⟨c,c,c,c⟩ = ⟨20*c,20*c,20*c,20*c⟩ := mixMid01_centroid_fixed 20 c
theorem bm_070_centroid_fixed_p21 (c : Int) : mixMid01Cleared 21 ⟨c,c,c,c⟩ = ⟨21*c,21*c,21*c,21*c⟩ := mixMid01_centroid_fixed 21 c
theorem bm_071_centroid_fixed_p22 (c : Int) : mixMid01Cleared 22 ⟨c,c,c,c⟩ = ⟨22*c,22*c,22*c,22*c⟩ := mixMid01_centroid_fixed 22 c
theorem bm_072_centroid_fixed_p23 (c : Int) : mixMid01Cleared 23 ⟨c,c,c,c⟩ = ⟨23*c,23*c,23*c,23*c⟩ := mixMid01_centroid_fixed 23 c
theorem bm_073_centroid_fixed_p24 (c : Int) : mixMid01Cleared 24 ⟨c,c,c,c⟩ = ⟨24*c,24*c,24*c,24*c⟩ := mixMid01_centroid_fixed 24 c
theorem bm_074_centroid_fixed_p25 (c : Int) : mixMid01Cleared 25 ⟨c,c,c,c⟩ = ⟨25*c,25*c,25*c,25*c⟩ := mixMid01_centroid_fixed 25 c
theorem bm_075_centroid_fixed_p26 (c : Int) : mixMid01Cleared 26 ⟨c,c,c,c⟩ = ⟨26*c,26*c,26*c,26*c⟩ := mixMid01_centroid_fixed 26 c
theorem bm_076_centroid_fixed_p27 (c : Int) : mixMid01Cleared 27 ⟨c,c,c,c⟩ = ⟨27*c,27*c,27*c,27*c⟩ := mixMid01_centroid_fixed 27 c
theorem bm_077_centroid_fixed_p28 (c : Int) : mixMid01Cleared 28 ⟨c,c,c,c⟩ = ⟨28*c,28*c,28*c,28*c⟩ := mixMid01_centroid_fixed 28 c
theorem bm_078_centroid_fixed_p29 (c : Int) : mixMid01Cleared 29 ⟨c,c,c,c⟩ = ⟨29*c,29*c,29*c,29*c⟩ := mixMid01_centroid_fixed 29 c
theorem bm_079_centroid_fixed_p30 (c : Int) : mixMid01Cleared 30 ⟨c,c,c,c⟩ = ⟨30*c,30*c,30*c,30*c⟩ := mixMid01_centroid_fixed 30 c
theorem bm_080_centroid_fixed_p31 (c : Int) : mixMid01Cleared 31 ⟨c,c,c,c⟩ = ⟨31*c,31*c,31*c,31*c⟩ := mixMid01_centroid_fixed 31 c
theorem bm_081_centroid_fixed_p32 (c : Int) : mixMid01Cleared 32 ⟨c,c,c,c⟩ = ⟨32*c,32*c,32*c,32*c⟩ := mixMid01_centroid_fixed 32 c
theorem bm_082_centroid_fixed_p33 (c : Int) : mixMid01Cleared 33 ⟨c,c,c,c⟩ = ⟨33*c,33*c,33*c,33*c⟩ := mixMid01_centroid_fixed 33 c
theorem bm_083_centroid_fixed_p34 (c : Int) : mixMid01Cleared 34 ⟨c,c,c,c⟩ = ⟨34*c,34*c,34*c,34*c⟩ := mixMid01_centroid_fixed 34 c
theorem bm_084_centroid_fixed_p35 (c : Int) : mixMid01Cleared 35 ⟨c,c,c,c⟩ = ⟨35*c,35*c,35*c,35*c⟩ := mixMid01_centroid_fixed 35 c
theorem bm_085_centroid_fixed_p36 (c : Int) : mixMid01Cleared 36 ⟨c,c,c,c⟩ = ⟨36*c,36*c,36*c,36*c⟩ := mixMid01_centroid_fixed 36 c
theorem bm_086_centroid_fixed_p37 (c : Int) : mixMid01Cleared 37 ⟨c,c,c,c⟩ = ⟨37*c,37*c,37*c,37*c⟩ := mixMid01_centroid_fixed 37 c
theorem bm_087_centroid_fixed_p38 (c : Int) : mixMid01Cleared 38 ⟨c,c,c,c⟩ = ⟨38*c,38*c,38*c,38*c⟩ := mixMid01_centroid_fixed 38 c
theorem bm_088_centroid_fixed_p39 (c : Int) : mixMid01Cleared 39 ⟨c,c,c,c⟩ = ⟨39*c,39*c,39*c,39*c⟩ := mixMid01_centroid_fixed 39 c
theorem bm_089_centroid_fixed_p40 (c : Int) : mixMid01Cleared 40 ⟨c,c,c,c⟩ = ⟨40*c,40*c,40*c,40*c⟩ := mixMid01_centroid_fixed 40 c
theorem bm_090_centroid_fixed_p41 (c : Int) : mixMid01Cleared 41 ⟨c,c,c,c⟩ = ⟨41*c,41*c,41*c,41*c⟩ := mixMid01_centroid_fixed 41 c
theorem bm_091_centroid_fixed_p42 (c : Int) : mixMid01Cleared 42 ⟨c,c,c,c⟩ = ⟨42*c,42*c,42*c,42*c⟩ := mixMid01_centroid_fixed 42 c
theorem bm_092_centroid_fixed_p43 (c : Int) : mixMid01Cleared 43 ⟨c,c,c,c⟩ = ⟨43*c,43*c,43*c,43*c⟩ := mixMid01_centroid_fixed 43 c
theorem bm_093_centroid_fixed_p44 (c : Int) : mixMid01Cleared 44 ⟨c,c,c,c⟩ = ⟨44*c,44*c,44*c,44*c⟩ := mixMid01_centroid_fixed 44 c
theorem bm_094_centroid_fixed_p45 (c : Int) : mixMid01Cleared 45 ⟨c,c,c,c⟩ = ⟨45*c,45*c,45*c,45*c⟩ := mixMid01_centroid_fixed 45 c
theorem bm_095_centroid_fixed_p46 (c : Int) : mixMid01Cleared 46 ⟨c,c,c,c⟩ = ⟨46*c,46*c,46*c,46*c⟩ := mixMid01_centroid_fixed 46 c
theorem bm_096_centroid_fixed_p47 (c : Int) : mixMid01Cleared 47 ⟨c,c,c,c⟩ = ⟨47*c,47*c,47*c,47*c⟩ := mixMid01_centroid_fixed 47 c
theorem bm_097_centroid_fixed_p48 (c : Int) : mixMid01Cleared 48 ⟨c,c,c,c⟩ = ⟨48*c,48*c,48*c,48*c⟩ := mixMid01_centroid_fixed 48 c
theorem bm_098_centroid_fixed_p49 (c : Int) : mixMid01Cleared 49 ⟨c,c,c,c⟩ = ⟨49*c,49*c,49*c,49*c⟩ := mixMid01_centroid_fixed 49 c
theorem bm_099_centroid_fixed_p50 (c : Int) : mixMid01Cleared 50 ⟨c,c,c,c⟩ = ⟨50*c,50*c,50*c,50*c⟩ := mixMid01_centroid_fixed 50 c
theorem bm_100_centroid_fixed_p51 (c : Int) : mixMid01Cleared 51 ⟨c,c,c,c⟩ = ⟨51*c,51*c,51*c,51*c⟩ := mixMid01_centroid_fixed 51 c
end MinedFam21BarycentricMix
