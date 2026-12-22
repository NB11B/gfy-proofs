import DTBRCore
namespace MinedFam46DualDerivatives
open DTBRCore
structure Dual where
  v : Int
  d : Int
  deriving DecidableEq
def dMul (x y : Dual) : Dual := ⟨x.v * y.v, x.v * y.d + x.d * y.v⟩
def dPow3 (x : Dual) : Dual := dMul (dMul x x) x
def dPow4 (x : Dual) : Dual := dMul (dPow3 x) x

theorem dd_001_cube_1 : dPow3 ⟨1, 1⟩ = ⟨1, 3⟩ := by decide
theorem dd_002_cube_2 : dPow3 ⟨2, 1⟩ = ⟨8, 12⟩ := by decide
theorem dd_003_cube_3 : dPow3 ⟨3, 1⟩ = ⟨27, 27⟩ := by decide
theorem dd_004_cube_4 : dPow3 ⟨4, 1⟩ = ⟨64, 48⟩ := by decide
theorem dd_005_cube_5 : dPow3 ⟨5, 1⟩ = ⟨125, 75⟩ := by decide
theorem dd_006_cube_6 : dPow3 ⟨6, 1⟩ = ⟨216, 108⟩ := by decide
theorem dd_007_cube_7 : dPow3 ⟨7, 1⟩ = ⟨343, 147⟩ := by decide
theorem dd_008_cube_8 : dPow3 ⟨8, 1⟩ = ⟨512, 192⟩ := by decide
theorem dd_009_cube_9 : dPow3 ⟨9, 1⟩ = ⟨729, 243⟩ := by decide
theorem dd_010_cube_10 : dPow3 ⟨10, 1⟩ = ⟨1000, 300⟩ := by decide
theorem dd_011_cube_11 : dPow3 ⟨11, 1⟩ = ⟨1331, 363⟩ := by decide
theorem dd_012_cube_12 : dPow3 ⟨12, 1⟩ = ⟨1728, 432⟩ := by decide
theorem dd_013_cube_13 : dPow3 ⟨13, 1⟩ = ⟨2197, 507⟩ := by decide
theorem dd_014_cube_14 : dPow3 ⟨14, 1⟩ = ⟨2744, 588⟩ := by decide
theorem dd_015_cube_15 : dPow3 ⟨15, 1⟩ = ⟨3375, 675⟩ := by decide
theorem dd_016_cube_16 : dPow3 ⟨16, 1⟩ = ⟨4096, 768⟩ := by decide
theorem dd_017_cube_17 : dPow3 ⟨17, 1⟩ = ⟨4913, 867⟩ := by decide
theorem dd_018_cube_18 : dPow3 ⟨18, 1⟩ = ⟨5832, 972⟩ := by decide
theorem dd_019_cube_19 : dPow3 ⟨19, 1⟩ = ⟨6859, 1083⟩ := by decide
theorem dd_020_cube_20 : dPow3 ⟨20, 1⟩ = ⟨8000, 1200⟩ := by decide
theorem dd_021_cube_21 : dPow3 ⟨21, 1⟩ = ⟨9261, 1323⟩ := by decide
theorem dd_022_cube_22 : dPow3 ⟨22, 1⟩ = ⟨10648, 1452⟩ := by decide
theorem dd_023_cube_23 : dPow3 ⟨23, 1⟩ = ⟨12167, 1587⟩ := by decide
theorem dd_024_cube_24 : dPow3 ⟨24, 1⟩ = ⟨13824, 1728⟩ := by decide
theorem dd_025_cube_25 : dPow3 ⟨25, 1⟩ = ⟨15625, 1875⟩ := by decide
theorem dd_026_cube_26 : dPow3 ⟨26, 1⟩ = ⟨17576, 2028⟩ := by decide
theorem dd_027_cube_27 : dPow3 ⟨27, 1⟩ = ⟨19683, 2187⟩ := by decide
theorem dd_028_cube_28 : dPow3 ⟨28, 1⟩ = ⟨21952, 2352⟩ := by decide
theorem dd_029_cube_29 : dPow3 ⟨29, 1⟩ = ⟨24389, 2523⟩ := by decide
theorem dd_030_cube_30 : dPow3 ⟨30, 1⟩ = ⟨27000, 2700⟩ := by decide
theorem dd_031_cube_31 : dPow3 ⟨31, 1⟩ = ⟨29791, 2883⟩ := by decide
theorem dd_032_cube_32 : dPow3 ⟨32, 1⟩ = ⟨32768, 3072⟩ := by decide
theorem dd_033_cube_33 : dPow3 ⟨33, 1⟩ = ⟨35937, 3267⟩ := by decide
theorem dd_034_cube_34 : dPow3 ⟨34, 1⟩ = ⟨39304, 3468⟩ := by decide
theorem dd_035_cube_35 : dPow3 ⟨35, 1⟩ = ⟨42875, 3675⟩ := by decide
theorem dd_036_cube_36 : dPow3 ⟨36, 1⟩ = ⟨46656, 3888⟩ := by decide
theorem dd_037_cube_37 : dPow3 ⟨37, 1⟩ = ⟨50653, 4107⟩ := by decide
theorem dd_038_cube_38 : dPow3 ⟨38, 1⟩ = ⟨54872, 4332⟩ := by decide
theorem dd_039_cube_39 : dPow3 ⟨39, 1⟩ = ⟨59319, 4563⟩ := by decide
theorem dd_040_cube_40 : dPow3 ⟨40, 1⟩ = ⟨64000, 4800⟩ := by decide
theorem dd_041_cube_41 : dPow3 ⟨41, 1⟩ = ⟨68921, 5043⟩ := by decide
theorem dd_042_cube_42 : dPow3 ⟨42, 1⟩ = ⟨74088, 5292⟩ := by decide
theorem dd_043_cube_43 : dPow3 ⟨43, 1⟩ = ⟨79507, 5547⟩ := by decide
theorem dd_044_cube_44 : dPow3 ⟨44, 1⟩ = ⟨85184, 5808⟩ := by decide
theorem dd_045_cube_45 : dPow3 ⟨45, 1⟩ = ⟨91125, 6075⟩ := by decide
theorem dd_046_cube_46 : dPow3 ⟨46, 1⟩ = ⟨97336, 6348⟩ := by decide
theorem dd_047_cube_47 : dPow3 ⟨47, 1⟩ = ⟨103823, 6627⟩ := by decide
theorem dd_048_cube_48 : dPow3 ⟨48, 1⟩ = ⟨110592, 6912⟩ := by decide
theorem dd_049_cube_49 : dPow3 ⟨49, 1⟩ = ⟨117649, 7203⟩ := by decide
theorem dd_050_cube_50 : dPow3 ⟨50, 1⟩ = ⟨125000, 7500⟩ := by decide
theorem dd_051_quart_1 : dPow4 ⟨1, 1⟩ = ⟨1, 4⟩ := by decide
theorem dd_052_quart_2 : dPow4 ⟨2, 1⟩ = ⟨16, 32⟩ := by decide
theorem dd_053_quart_3 : dPow4 ⟨3, 1⟩ = ⟨81, 108⟩ := by decide
theorem dd_054_quart_4 : dPow4 ⟨4, 1⟩ = ⟨256, 256⟩ := by decide
theorem dd_055_quart_5 : dPow4 ⟨5, 1⟩ = ⟨625, 500⟩ := by decide
theorem dd_056_quart_6 : dPow4 ⟨6, 1⟩ = ⟨1296, 864⟩ := by decide
theorem dd_057_quart_7 : dPow4 ⟨7, 1⟩ = ⟨2401, 1372⟩ := by decide
theorem dd_058_quart_8 : dPow4 ⟨8, 1⟩ = ⟨4096, 2048⟩ := by decide
theorem dd_059_quart_9 : dPow4 ⟨9, 1⟩ = ⟨6561, 2916⟩ := by decide
theorem dd_060_quart_10 : dPow4 ⟨10, 1⟩ = ⟨10000, 4000⟩ := by decide
theorem dd_061_quart_11 : dPow4 ⟨11, 1⟩ = ⟨14641, 5324⟩ := by decide
theorem dd_062_quart_12 : dPow4 ⟨12, 1⟩ = ⟨20736, 6912⟩ := by decide
theorem dd_063_quart_13 : dPow4 ⟨13, 1⟩ = ⟨28561, 8788⟩ := by decide
theorem dd_064_quart_14 : dPow4 ⟨14, 1⟩ = ⟨38416, 10976⟩ := by decide
theorem dd_065_quart_15 : dPow4 ⟨15, 1⟩ = ⟨50625, 13500⟩ := by decide
theorem dd_066_quart_16 : dPow4 ⟨16, 1⟩ = ⟨65536, 16384⟩ := by decide
theorem dd_067_quart_17 : dPow4 ⟨17, 1⟩ = ⟨83521, 19652⟩ := by decide
theorem dd_068_quart_18 : dPow4 ⟨18, 1⟩ = ⟨104976, 23328⟩ := by decide
theorem dd_069_quart_19 : dPow4 ⟨19, 1⟩ = ⟨130321, 27436⟩ := by decide
theorem dd_070_quart_20 : dPow4 ⟨20, 1⟩ = ⟨160000, 32000⟩ := by decide
theorem dd_071_quart_21 : dPow4 ⟨21, 1⟩ = ⟨194481, 37044⟩ := by decide
theorem dd_072_quart_22 : dPow4 ⟨22, 1⟩ = ⟨234256, 42592⟩ := by decide
theorem dd_073_quart_23 : dPow4 ⟨23, 1⟩ = ⟨279841, 48668⟩ := by decide
theorem dd_074_quart_24 : dPow4 ⟨24, 1⟩ = ⟨331776, 55296⟩ := by decide
theorem dd_075_quart_25 : dPow4 ⟨25, 1⟩ = ⟨390625, 62500⟩ := by decide
theorem dd_076_quart_26 : dPow4 ⟨26, 1⟩ = ⟨456976, 70304⟩ := by decide
theorem dd_077_quart_27 : dPow4 ⟨27, 1⟩ = ⟨531441, 78732⟩ := by decide
theorem dd_078_quart_28 : dPow4 ⟨28, 1⟩ = ⟨614656, 87808⟩ := by decide
theorem dd_079_quart_29 : dPow4 ⟨29, 1⟩ = ⟨707281, 97556⟩ := by decide
theorem dd_080_quart_30 : dPow4 ⟨30, 1⟩ = ⟨810000, 108000⟩ := by decide
theorem dd_081_quart_31 : dPow4 ⟨31, 1⟩ = ⟨923521, 119164⟩ := by decide
theorem dd_082_quart_32 : dPow4 ⟨32, 1⟩ = ⟨1048576, 131072⟩ := by decide
theorem dd_083_quart_33 : dPow4 ⟨33, 1⟩ = ⟨1185921, 143748⟩ := by decide
theorem dd_084_quart_34 : dPow4 ⟨34, 1⟩ = ⟨1336336, 157216⟩ := by decide
theorem dd_085_quart_35 : dPow4 ⟨35, 1⟩ = ⟨1500625, 171500⟩ := by decide
theorem dd_086_quart_36 : dPow4 ⟨36, 1⟩ = ⟨1679616, 186624⟩ := by decide
theorem dd_087_quart_37 : dPow4 ⟨37, 1⟩ = ⟨1874161, 202612⟩ := by decide
theorem dd_088_quart_38 : dPow4 ⟨38, 1⟩ = ⟨2085136, 219488⟩ := by decide
theorem dd_089_quart_39 : dPow4 ⟨39, 1⟩ = ⟨2313441, 237276⟩ := by decide
theorem dd_090_quart_40 : dPow4 ⟨40, 1⟩ = ⟨2560000, 256000⟩ := by decide
theorem dd_091_quart_41 : dPow4 ⟨41, 1⟩ = ⟨2825761, 275684⟩ := by decide
theorem dd_092_quart_42 : dPow4 ⟨42, 1⟩ = ⟨3111696, 296352⟩ := by decide
theorem dd_093_quart_43 : dPow4 ⟨43, 1⟩ = ⟨3418801, 318028⟩ := by decide
theorem dd_094_quart_44 : dPow4 ⟨44, 1⟩ = ⟨3748096, 340736⟩ := by decide
theorem dd_095_quart_45 : dPow4 ⟨45, 1⟩ = ⟨4100625, 364500⟩ := by decide
theorem dd_096_quart_46 : dPow4 ⟨46, 1⟩ = ⟨4477456, 389344⟩ := by decide
theorem dd_097_quart_47 : dPow4 ⟨47, 1⟩ = ⟨4879681, 415292⟩ := by decide
theorem dd_098_quart_48 : dPow4 ⟨48, 1⟩ = ⟨5308416, 442368⟩ := by decide
theorem dd_099_quart_49 : dPow4 ⟨49, 1⟩ = ⟨5764801, 470596⟩ := by decide
theorem dd_100_quart_50 : dPow4 ⟨50, 1⟩ = ⟨6250000, 500000⟩ := by decide
end MinedFam46DualDerivatives
