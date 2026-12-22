import DTBRCore
namespace MinedFam20FibonacciLucas
open DTBRCore
def fibPair : Nat → Int × Int
  | 0 => (0, 1)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)
def fib (n : Nat) : Int := (fibPair n).1
def luc (n : Nat) : Int := match n with | 0 => 2 | n' + 1 => fib n' + fib (n' + 2)

theorem fl_001_luc_eq_fib_sum (n : Nat) : luc (n + 1) = fib n + fib (n + 2) := rfl
theorem fl_002_cassini_n1 : fib 2 * fib 0 - fib 1 * fib 1 = -1 := by decide
theorem fl_003_cassini_n2 : fib 3 * fib 1 - fib 2 * fib 2 = 1 := by decide
theorem fl_004_cassini_n3 : fib 4 * fib 2 - fib 3 * fib 3 = -1 := by decide
theorem fl_005_cassini_n4 : fib 5 * fib 3 - fib 4 * fib 4 = 1 := by decide
theorem fl_006_cassini_n5 : fib 6 * fib 4 - fib 5 * fib 5 = -1 := by decide
theorem fl_007_cassini_n6 : fib 7 * fib 5 - fib 6 * fib 6 = 1 := by decide
theorem fl_008_cassini_n7 : fib 8 * fib 6 - fib 7 * fib 7 = -1 := by decide
theorem fl_009_cassini_n8 : fib 9 * fib 7 - fib 8 * fib 8 = 1 := by decide
theorem fl_010_cassini_n9 : fib 10 * fib 8 - fib 9 * fib 9 = -1 := by decide
theorem fl_011_cassini_n10 : fib 11 * fib 9 - fib 10 * fib 10 = 1 := by decide
theorem fl_012_cassini_n11 : fib 12 * fib 10 - fib 11 * fib 11 = -1 := by decide
theorem fl_013_cassini_n12 : fib 13 * fib 11 - fib 12 * fib 12 = 1 := by decide
theorem fl_014_cassini_n13 : fib 14 * fib 12 - fib 13 * fib 13 = -1 := by decide
theorem fl_015_cassini_n14 : fib 15 * fib 13 - fib 14 * fib 14 = 1 := by decide
theorem fl_016_cassini_n15 : fib 16 * fib 14 - fib 15 * fib 15 = -1 := by decide
theorem fl_017_cassini_n16 : fib 17 * fib 15 - fib 16 * fib 16 = 1 := by decide
theorem fl_018_cassini_n17 : fib 18 * fib 16 - fib 17 * fib 17 = -1 := by decide
theorem fl_019_cassini_n18 : fib 19 * fib 17 - fib 18 * fib 18 = 1 := by decide
theorem fl_020_cassini_n19 : fib 20 * fib 18 - fib 19 * fib 19 = -1 := by decide
theorem fl_021_cassini_n20 : fib 21 * fib 19 - fib 20 * fib 20 = 1 := by decide
theorem fl_022_cassini_n21 : fib 22 * fib 20 - fib 21 * fib 21 = -1 := by decide
theorem fl_023_cassini_n22 : fib 23 * fib 21 - fib 22 * fib 22 = 1 := by decide
theorem fl_024_cassini_n23 : fib 24 * fib 22 - fib 23 * fib 23 = -1 := by decide
theorem fl_025_cassini_n24 : fib 25 * fib 23 - fib 24 * fib 24 = 1 := by decide
theorem fl_026_cassini_n25 : fib 26 * fib 24 - fib 25 * fib 25 = -1 := by decide
theorem fl_027_cassini_n26 : fib 27 * fib 25 - fib 26 * fib 26 = 1 := by decide
theorem fl_028_cassini_n27 : fib 28 * fib 26 - fib 27 * fib 27 = -1 := by decide
theorem fl_029_cassini_n28 : fib 29 * fib 27 - fib 28 * fib 28 = 1 := by decide
theorem fl_030_cassini_n29 : fib 30 * fib 28 - fib 29 * fib 29 = -1 := by decide
theorem fl_031_cassini_n30 : fib 31 * fib 29 - fib 30 * fib 30 = 1 := by decide
theorem fl_032_cassini_n31 : fib 32 * fib 30 - fib 31 * fib 31 = -1 := by decide
theorem fl_033_cassini_n32 : fib 33 * fib 31 - fib 32 * fib 32 = 1 := by decide
theorem fl_034_cassini_n33 : fib 34 * fib 32 - fib 33 * fib 33 = -1 := by decide
theorem fl_035_cassini_n34 : fib 35 * fib 33 - fib 34 * fib 34 = 1 := by decide
theorem fl_036_cassini_n35 : fib 36 * fib 34 - fib 35 * fib 35 = -1 := by decide
theorem fl_037_cassini_n36 : fib 37 * fib 35 - fib 36 * fib 36 = 1 := by decide
theorem fl_038_cassini_n37 : fib 38 * fib 36 - fib 37 * fib 37 = -1 := by decide
theorem fl_039_cassini_n38 : fib 39 * fib 37 - fib 38 * fib 38 = 1 := by decide
theorem fl_040_cassini_n39 : fib 40 * fib 38 - fib 39 * fib 39 = -1 := by decide
theorem fl_041_cassini_n40 : fib 41 * fib 39 - fib 40 * fib 40 = 1 := by decide
theorem fl_042_cassini_n41 : fib 42 * fib 40 - fib 41 * fib 41 = -1 := by decide
theorem fl_043_cassini_n42 : fib 43 * fib 41 - fib 42 * fib 42 = 1 := by decide
theorem fl_044_cassini_n43 : fib 44 * fib 42 - fib 43 * fib 43 = -1 := by decide
theorem fl_045_cassini_n44 : fib 45 * fib 43 - fib 44 * fib 44 = 1 := by decide
theorem fl_046_cassini_n45 : fib 46 * fib 44 - fib 45 * fib 45 = -1 := by decide
theorem fl_047_cassini_n46 : fib 47 * fib 45 - fib 46 * fib 46 = 1 := by decide
theorem fl_048_cassini_n47 : fib 48 * fib 46 - fib 47 * fib 47 = -1 := by decide
theorem fl_049_cassini_n48 : fib 49 * fib 47 - fib 48 * fib 48 = 1 := by decide
theorem fl_050_cassini_n49 : fib 50 * fib 48 - fib 49 * fib 49 = -1 := by decide
theorem fl_051_cassini_n50 : fib 51 * fib 49 - fib 50 * fib 50 = 1 := by decide
theorem fl_052_lucas_fib_norm_n1 : luc 1 * luc 1 - 5 * fib 1 * fib 1 = -4 := by decide
theorem fl_053_lucas_fib_norm_n2 : luc 2 * luc 2 - 5 * fib 2 * fib 2 = 4 := by decide
theorem fl_054_lucas_fib_norm_n3 : luc 3 * luc 3 - 5 * fib 3 * fib 3 = -4 := by decide
theorem fl_055_lucas_fib_norm_n4 : luc 4 * luc 4 - 5 * fib 4 * fib 4 = 4 := by decide
theorem fl_056_lucas_fib_norm_n5 : luc 5 * luc 5 - 5 * fib 5 * fib 5 = -4 := by decide
theorem fl_057_lucas_fib_norm_n6 : luc 6 * luc 6 - 5 * fib 6 * fib 6 = 4 := by decide
theorem fl_058_lucas_fib_norm_n7 : luc 7 * luc 7 - 5 * fib 7 * fib 7 = -4 := by decide
theorem fl_059_lucas_fib_norm_n8 : luc 8 * luc 8 - 5 * fib 8 * fib 8 = 4 := by decide
theorem fl_060_lucas_fib_norm_n9 : luc 9 * luc 9 - 5 * fib 9 * fib 9 = -4 := by decide
theorem fl_061_lucas_fib_norm_n10 : luc 10 * luc 10 - 5 * fib 10 * fib 10 = 4 := by decide
theorem fl_062_lucas_fib_norm_n11 : luc 11 * luc 11 - 5 * fib 11 * fib 11 = -4 := by decide
theorem fl_063_lucas_fib_norm_n12 : luc 12 * luc 12 - 5 * fib 12 * fib 12 = 4 := by decide
theorem fl_064_lucas_fib_norm_n13 : luc 13 * luc 13 - 5 * fib 13 * fib 13 = -4 := by decide
theorem fl_065_lucas_fib_norm_n14 : luc 14 * luc 14 - 5 * fib 14 * fib 14 = 4 := by decide
theorem fl_066_lucas_fib_norm_n15 : luc 15 * luc 15 - 5 * fib 15 * fib 15 = -4 := by decide
theorem fl_067_lucas_fib_norm_n16 : luc 16 * luc 16 - 5 * fib 16 * fib 16 = 4 := by decide
theorem fl_068_lucas_fib_norm_n17 : luc 17 * luc 17 - 5 * fib 17 * fib 17 = -4 := by decide
theorem fl_069_lucas_fib_norm_n18 : luc 18 * luc 18 - 5 * fib 18 * fib 18 = 4 := by decide
theorem fl_070_lucas_fib_norm_n19 : luc 19 * luc 19 - 5 * fib 19 * fib 19 = -4 := by decide
theorem fl_071_lucas_fib_norm_n20 : luc 20 * luc 20 - 5 * fib 20 * fib 20 = 4 := by decide
theorem fl_072_lucas_fib_norm_n21 : luc 21 * luc 21 - 5 * fib 21 * fib 21 = -4 := by decide
theorem fl_073_lucas_fib_norm_n22 : luc 22 * luc 22 - 5 * fib 22 * fib 22 = 4 := by decide
theorem fl_074_lucas_fib_norm_n23 : luc 23 * luc 23 - 5 * fib 23 * fib 23 = -4 := by decide
theorem fl_075_lucas_fib_norm_n24 : luc 24 * luc 24 - 5 * fib 24 * fib 24 = 4 := by decide
theorem fl_076_lucas_fib_norm_n25 : luc 25 * luc 25 - 5 * fib 25 * fib 25 = -4 := by decide
theorem fl_077_lucas_fib_norm_n26 : luc 26 * luc 26 - 5 * fib 26 * fib 26 = 4 := by decide
theorem fl_078_lucas_fib_norm_n27 : luc 27 * luc 27 - 5 * fib 27 * fib 27 = -4 := by decide
theorem fl_079_lucas_fib_norm_n28 : luc 28 * luc 28 - 5 * fib 28 * fib 28 = 4 := by decide
theorem fl_080_lucas_fib_norm_n29 : luc 29 * luc 29 - 5 * fib 29 * fib 29 = -4 := by decide
theorem fl_081_lucas_fib_norm_n30 : luc 30 * luc 30 - 5 * fib 30 * fib 30 = 4 := by decide
theorem fl_082_lucas_fib_norm_n31 : luc 31 * luc 31 - 5 * fib 31 * fib 31 = -4 := by decide
theorem fl_083_lucas_fib_norm_n32 : luc 32 * luc 32 - 5 * fib 32 * fib 32 = 4 := by decide
theorem fl_084_lucas_fib_norm_n33 : luc 33 * luc 33 - 5 * fib 33 * fib 33 = -4 := by decide
theorem fl_085_lucas_fib_norm_n34 : luc 34 * luc 34 - 5 * fib 34 * fib 34 = 4 := by decide
theorem fl_086_lucas_fib_norm_n35 : luc 35 * luc 35 - 5 * fib 35 * fib 35 = -4 := by decide
theorem fl_087_lucas_fib_norm_n36 : luc 36 * luc 36 - 5 * fib 36 * fib 36 = 4 := by decide
theorem fl_088_lucas_fib_norm_n37 : luc 37 * luc 37 - 5 * fib 37 * fib 37 = -4 := by decide
theorem fl_089_lucas_fib_norm_n38 : luc 38 * luc 38 - 5 * fib 38 * fib 38 = 4 := by decide
theorem fl_090_lucas_fib_norm_n39 : luc 39 * luc 39 - 5 * fib 39 * fib 39 = -4 := by decide
theorem fl_091_lucas_fib_norm_n40 : luc 40 * luc 40 - 5 * fib 40 * fib 40 = 4 := by decide
theorem fl_092_lucas_fib_norm_n41 : luc 41 * luc 41 - 5 * fib 41 * fib 41 = -4 := by decide
theorem fl_093_lucas_fib_norm_n42 : luc 42 * luc 42 - 5 * fib 42 * fib 42 = 4 := by decide
theorem fl_094_lucas_fib_norm_n43 : luc 43 * luc 43 - 5 * fib 43 * fib 43 = -4 := by decide
theorem fl_095_lucas_fib_norm_n44 : luc 44 * luc 44 - 5 * fib 44 * fib 44 = 4 := by decide
theorem fl_096_lucas_fib_norm_n45 : luc 45 * luc 45 - 5 * fib 45 * fib 45 = -4 := by decide
theorem fl_097_lucas_fib_norm_n46 : luc 46 * luc 46 - 5 * fib 46 * fib 46 = 4 := by decide
theorem fl_098_lucas_fib_norm_n47 : luc 47 * luc 47 - 5 * fib 47 * fib 47 = -4 := by decide
theorem fl_099_lucas_fib_norm_n48 : luc 48 * luc 48 - 5 * fib 48 * fib 48 = 4 := by decide
theorem fl_100_lucas_fib_norm_n49 : luc 49 * luc 49 - 5 * fib 49 * fib 49 = -4 := by decide
end MinedFam20FibonacciLucas
