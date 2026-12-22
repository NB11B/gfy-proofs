import DTBRCore
namespace MinedFam24CayleyDickson
open DTBRCore
structure Oct where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
deriving DecidableEq
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.w0*q.w0 - p.w1*q.w1 - p.w2*q.w2 - p.w3*q.w3,
   p.w0*q.w1 + p.w1*q.w0 + p.w2*q.w3 - p.w3*q.w2,
   p.w0*q.w2 - p.w1*q.w3 + p.w2*q.w0 + p.w3*q.w1,
   p.w0*q.w3 + p.w1*q.w2 - p.w2*q.w1 + p.w3*q.w0⟩
def qConj (q : DTBR4) : DTBR4 := ⟨q.w0, -q.w1, -q.w2, -q.w3⟩
def qSub (p q : DTBR4) : DTBR4 := ⟨p.w0-q.w0, p.w1-q.w1, p.w2-q.w2, p.w3-q.w3⟩
def qAdd (p q : DTBR4) : DTBR4 := ⟨p.w0+q.w0, p.w1+q.w1, p.w2+q.w2, p.w3+q.w3⟩
def oMul (x y : Oct) : Oct :=
  let a : DTBR4 := ⟨x.a0, x.a1, x.a2, x.a3⟩
  let b : DTBR4 := ⟨x.b0, x.b1, x.b2, x.b3⟩
  let c : DTBR4 := ⟨y.a0, y.a1, y.a2, y.a3⟩
  let d : DTBR4 := ⟨y.b0, y.b1, y.b2, y.b3⟩
  let lo := qSub (qMul a c) (qMul (qConj d) b)
  let hi := qAdd (qMul d a) (qMul b (qConj c))
  ⟨lo.w0, lo.w1, lo.w2, lo.w3, hi.w0, hi.w1, hi.w2, hi.w3⟩
def oScale (k : Int) (x : Oct) : Oct :=
  ⟨k*x.a0, k*x.a1, k*x.a2, k*x.a3, k*x.b0, k*x.b1, k*x.b2, k*x.b3⟩
def oNorm (x : Oct) : Int :=
  x.a0*x.a0 + x.a1*x.a1 + x.a2*x.a2 + x.a3*x.a3 + x.b0*x.b0 + x.b1*x.b1 + x.b2*x.b2 + x.b3*x.b3
def e1 : Oct := ⟨0,1,0,0,0,0,0,0⟩
def e2 : Oct := ⟨0,0,1,0,0,0,0,0⟩
def e4 : Oct := ⟨0,0,0,0,1,0,0,0⟩

theorem cd_001_oct_nonassoc_k1 : oMul (oMul (oScale 1 e1) e2) e4 ≠ oMul (oScale 1 e1) (oMul e2 e4) := by decide
theorem cd_002_oct_nonassoc_k2 : oMul (oMul (oScale 2 e1) e2) e4 ≠ oMul (oScale 2 e1) (oMul e2 e4) := by decide
theorem cd_003_oct_nonassoc_k3 : oMul (oMul (oScale 3 e1) e2) e4 ≠ oMul (oScale 3 e1) (oMul e2 e4) := by decide
theorem cd_004_oct_nonassoc_k4 : oMul (oMul (oScale 4 e1) e2) e4 ≠ oMul (oScale 4 e1) (oMul e2 e4) := by decide
theorem cd_005_oct_nonassoc_k5 : oMul (oMul (oScale 5 e1) e2) e4 ≠ oMul (oScale 5 e1) (oMul e2 e4) := by decide
theorem cd_006_oct_nonassoc_k6 : oMul (oMul (oScale 6 e1) e2) e4 ≠ oMul (oScale 6 e1) (oMul e2 e4) := by decide
theorem cd_007_oct_nonassoc_k7 : oMul (oMul (oScale 7 e1) e2) e4 ≠ oMul (oScale 7 e1) (oMul e2 e4) := by decide
theorem cd_008_oct_nonassoc_k8 : oMul (oMul (oScale 8 e1) e2) e4 ≠ oMul (oScale 8 e1) (oMul e2 e4) := by decide
theorem cd_009_oct_nonassoc_k9 : oMul (oMul (oScale 9 e1) e2) e4 ≠ oMul (oScale 9 e1) (oMul e2 e4) := by decide
theorem cd_010_oct_nonassoc_k10 : oMul (oMul (oScale 10 e1) e2) e4 ≠ oMul (oScale 10 e1) (oMul e2 e4) := by decide
theorem cd_011_oct_nonassoc_k11 : oMul (oMul (oScale 11 e1) e2) e4 ≠ oMul (oScale 11 e1) (oMul e2 e4) := by decide
theorem cd_012_oct_nonassoc_k12 : oMul (oMul (oScale 12 e1) e2) e4 ≠ oMul (oScale 12 e1) (oMul e2 e4) := by decide
theorem cd_013_oct_nonassoc_k13 : oMul (oMul (oScale 13 e1) e2) e4 ≠ oMul (oScale 13 e1) (oMul e2 e4) := by decide
theorem cd_014_oct_nonassoc_k14 : oMul (oMul (oScale 14 e1) e2) e4 ≠ oMul (oScale 14 e1) (oMul e2 e4) := by decide
theorem cd_015_oct_nonassoc_k15 : oMul (oMul (oScale 15 e1) e2) e4 ≠ oMul (oScale 15 e1) (oMul e2 e4) := by decide
theorem cd_016_oct_nonassoc_k16 : oMul (oMul (oScale 16 e1) e2) e4 ≠ oMul (oScale 16 e1) (oMul e2 e4) := by decide
theorem cd_017_oct_nonassoc_k17 : oMul (oMul (oScale 17 e1) e2) e4 ≠ oMul (oScale 17 e1) (oMul e2 e4) := by decide
theorem cd_018_oct_nonassoc_k18 : oMul (oMul (oScale 18 e1) e2) e4 ≠ oMul (oScale 18 e1) (oMul e2 e4) := by decide
theorem cd_019_oct_nonassoc_k19 : oMul (oMul (oScale 19 e1) e2) e4 ≠ oMul (oScale 19 e1) (oMul e2 e4) := by decide
theorem cd_020_oct_nonassoc_k20 : oMul (oMul (oScale 20 e1) e2) e4 ≠ oMul (oScale 20 e1) (oMul e2 e4) := by decide
theorem cd_021_oct_nonassoc_k21 : oMul (oMul (oScale 21 e1) e2) e4 ≠ oMul (oScale 21 e1) (oMul e2 e4) := by decide
theorem cd_022_oct_nonassoc_k22 : oMul (oMul (oScale 22 e1) e2) e4 ≠ oMul (oScale 22 e1) (oMul e2 e4) := by decide
theorem cd_023_oct_nonassoc_k23 : oMul (oMul (oScale 23 e1) e2) e4 ≠ oMul (oScale 23 e1) (oMul e2 e4) := by decide
theorem cd_024_oct_nonassoc_k24 : oMul (oMul (oScale 24 e1) e2) e4 ≠ oMul (oScale 24 e1) (oMul e2 e4) := by decide
theorem cd_025_oct_nonassoc_k25 : oMul (oMul (oScale 25 e1) e2) e4 ≠ oMul (oScale 25 e1) (oMul e2 e4) := by decide
theorem cd_026_oct_nonassoc_k26 : oMul (oMul (oScale 26 e1) e2) e4 ≠ oMul (oScale 26 e1) (oMul e2 e4) := by decide
theorem cd_027_oct_nonassoc_k27 : oMul (oMul (oScale 27 e1) e2) e4 ≠ oMul (oScale 27 e1) (oMul e2 e4) := by decide
theorem cd_028_oct_nonassoc_k28 : oMul (oMul (oScale 28 e1) e2) e4 ≠ oMul (oScale 28 e1) (oMul e2 e4) := by decide
theorem cd_029_oct_nonassoc_k29 : oMul (oMul (oScale 29 e1) e2) e4 ≠ oMul (oScale 29 e1) (oMul e2 e4) := by decide
theorem cd_030_oct_nonassoc_k30 : oMul (oMul (oScale 30 e1) e2) e4 ≠ oMul (oScale 30 e1) (oMul e2 e4) := by decide
theorem cd_031_oct_nonassoc_k31 : oMul (oMul (oScale 31 e1) e2) e4 ≠ oMul (oScale 31 e1) (oMul e2 e4) := by decide
theorem cd_032_oct_nonassoc_k32 : oMul (oMul (oScale 32 e1) e2) e4 ≠ oMul (oScale 32 e1) (oMul e2 e4) := by decide
theorem cd_033_oct_nonassoc_k33 : oMul (oMul (oScale 33 e1) e2) e4 ≠ oMul (oScale 33 e1) (oMul e2 e4) := by decide
theorem cd_034_oct_nonassoc_k34 : oMul (oMul (oScale 34 e1) e2) e4 ≠ oMul (oScale 34 e1) (oMul e2 e4) := by decide
theorem cd_035_oct_nonassoc_k35 : oMul (oMul (oScale 35 e1) e2) e4 ≠ oMul (oScale 35 e1) (oMul e2 e4) := by decide
theorem cd_036_oct_nonassoc_k36 : oMul (oMul (oScale 36 e1) e2) e4 ≠ oMul (oScale 36 e1) (oMul e2 e4) := by decide
theorem cd_037_oct_nonassoc_k37 : oMul (oMul (oScale 37 e1) e2) e4 ≠ oMul (oScale 37 e1) (oMul e2 e4) := by decide
theorem cd_038_oct_nonassoc_k38 : oMul (oMul (oScale 38 e1) e2) e4 ≠ oMul (oScale 38 e1) (oMul e2 e4) := by decide
theorem cd_039_oct_nonassoc_k39 : oMul (oMul (oScale 39 e1) e2) e4 ≠ oMul (oScale 39 e1) (oMul e2 e4) := by decide
theorem cd_040_oct_nonassoc_k40 : oMul (oMul (oScale 40 e1) e2) e4 ≠ oMul (oScale 40 e1) (oMul e2 e4) := by decide
theorem cd_041_oct_nonassoc_k41 : oMul (oMul (oScale 41 e1) e2) e4 ≠ oMul (oScale 41 e1) (oMul e2 e4) := by decide
theorem cd_042_oct_nonassoc_k42 : oMul (oMul (oScale 42 e1) e2) e4 ≠ oMul (oScale 42 e1) (oMul e2 e4) := by decide
theorem cd_043_oct_nonassoc_k43 : oMul (oMul (oScale 43 e1) e2) e4 ≠ oMul (oScale 43 e1) (oMul e2 e4) := by decide
theorem cd_044_oct_nonassoc_k44 : oMul (oMul (oScale 44 e1) e2) e4 ≠ oMul (oScale 44 e1) (oMul e2 e4) := by decide
theorem cd_045_oct_nonassoc_k45 : oMul (oMul (oScale 45 e1) e2) e4 ≠ oMul (oScale 45 e1) (oMul e2 e4) := by decide
theorem cd_046_oct_nonassoc_k46 : oMul (oMul (oScale 46 e1) e2) e4 ≠ oMul (oScale 46 e1) (oMul e2 e4) := by decide
theorem cd_047_oct_nonassoc_k47 : oMul (oMul (oScale 47 e1) e2) e4 ≠ oMul (oScale 47 e1) (oMul e2 e4) := by decide
theorem cd_048_oct_nonassoc_k48 : oMul (oMul (oScale 48 e1) e2) e4 ≠ oMul (oScale 48 e1) (oMul e2 e4) := by decide
theorem cd_049_oct_nonassoc_k49 : oMul (oMul (oScale 49 e1) e2) e4 ≠ oMul (oScale 49 e1) (oMul e2 e4) := by decide
theorem cd_050_oct_nonassoc_k50 : oMul (oMul (oScale 50 e1) e2) e4 ≠ oMul (oScale 50 e1) (oMul e2 e4) := by decide
theorem cd_051_oct_norm_scale_k1 : oNorm (oScale 1 e1) = 1 := by decide
theorem cd_052_oct_norm_scale_k2 : oNorm (oScale 2 e1) = 4 := by decide
theorem cd_053_oct_norm_scale_k3 : oNorm (oScale 3 e1) = 9 := by decide
theorem cd_054_oct_norm_scale_k4 : oNorm (oScale 4 e1) = 16 := by decide
theorem cd_055_oct_norm_scale_k5 : oNorm (oScale 5 e1) = 25 := by decide
theorem cd_056_oct_norm_scale_k6 : oNorm (oScale 6 e1) = 36 := by decide
theorem cd_057_oct_norm_scale_k7 : oNorm (oScale 7 e1) = 49 := by decide
theorem cd_058_oct_norm_scale_k8 : oNorm (oScale 8 e1) = 64 := by decide
theorem cd_059_oct_norm_scale_k9 : oNorm (oScale 9 e1) = 81 := by decide
theorem cd_060_oct_norm_scale_k10 : oNorm (oScale 10 e1) = 100 := by decide
theorem cd_061_oct_norm_scale_k11 : oNorm (oScale 11 e1) = 121 := by decide
theorem cd_062_oct_norm_scale_k12 : oNorm (oScale 12 e1) = 144 := by decide
theorem cd_063_oct_norm_scale_k13 : oNorm (oScale 13 e1) = 169 := by decide
theorem cd_064_oct_norm_scale_k14 : oNorm (oScale 14 e1) = 196 := by decide
theorem cd_065_oct_norm_scale_k15 : oNorm (oScale 15 e1) = 225 := by decide
theorem cd_066_oct_norm_scale_k16 : oNorm (oScale 16 e1) = 256 := by decide
theorem cd_067_oct_norm_scale_k17 : oNorm (oScale 17 e1) = 289 := by decide
theorem cd_068_oct_norm_scale_k18 : oNorm (oScale 18 e1) = 324 := by decide
theorem cd_069_oct_norm_scale_k19 : oNorm (oScale 19 e1) = 361 := by decide
theorem cd_070_oct_norm_scale_k20 : oNorm (oScale 20 e1) = 400 := by decide
theorem cd_071_oct_norm_scale_k21 : oNorm (oScale 21 e1) = 441 := by decide
theorem cd_072_oct_norm_scale_k22 : oNorm (oScale 22 e1) = 484 := by decide
theorem cd_073_oct_norm_scale_k23 : oNorm (oScale 23 e1) = 529 := by decide
theorem cd_074_oct_norm_scale_k24 : oNorm (oScale 24 e1) = 576 := by decide
theorem cd_075_oct_norm_scale_k25 : oNorm (oScale 25 e1) = 625 := by decide
theorem cd_076_oct_norm_scale_k26 : oNorm (oScale 26 e1) = 676 := by decide
theorem cd_077_oct_norm_scale_k27 : oNorm (oScale 27 e1) = 729 := by decide
theorem cd_078_oct_norm_scale_k28 : oNorm (oScale 28 e1) = 784 := by decide
theorem cd_079_oct_norm_scale_k29 : oNorm (oScale 29 e1) = 841 := by decide
theorem cd_080_oct_norm_scale_k30 : oNorm (oScale 30 e1) = 900 := by decide
theorem cd_081_oct_norm_scale_k31 : oNorm (oScale 31 e1) = 961 := by decide
theorem cd_082_oct_norm_scale_k32 : oNorm (oScale 32 e1) = 1024 := by decide
theorem cd_083_oct_norm_scale_k33 : oNorm (oScale 33 e1) = 1089 := by decide
theorem cd_084_oct_norm_scale_k34 : oNorm (oScale 34 e1) = 1156 := by decide
theorem cd_085_oct_norm_scale_k35 : oNorm (oScale 35 e1) = 1225 := by decide
theorem cd_086_oct_norm_scale_k36 : oNorm (oScale 36 e1) = 1296 := by decide
theorem cd_087_oct_norm_scale_k37 : oNorm (oScale 37 e1) = 1369 := by decide
theorem cd_088_oct_norm_scale_k38 : oNorm (oScale 38 e1) = 1444 := by decide
theorem cd_089_oct_norm_scale_k39 : oNorm (oScale 39 e1) = 1521 := by decide
theorem cd_090_oct_norm_scale_k40 : oNorm (oScale 40 e1) = 1600 := by decide
theorem cd_091_oct_norm_scale_k41 : oNorm (oScale 41 e1) = 1681 := by decide
theorem cd_092_oct_norm_scale_k42 : oNorm (oScale 42 e1) = 1764 := by decide
theorem cd_093_oct_norm_scale_k43 : oNorm (oScale 43 e1) = 1849 := by decide
theorem cd_094_oct_norm_scale_k44 : oNorm (oScale 44 e1) = 1936 := by decide
theorem cd_095_oct_norm_scale_k45 : oNorm (oScale 45 e1) = 2025 := by decide
theorem cd_096_oct_norm_scale_k46 : oNorm (oScale 46 e1) = 2116 := by decide
theorem cd_097_oct_norm_scale_k47 : oNorm (oScale 47 e1) = 2209 := by decide
theorem cd_098_oct_norm_scale_k48 : oNorm (oScale 48 e1) = 2304 := by decide
theorem cd_099_oct_norm_scale_k49 : oNorm (oScale 49 e1) = 2401 := by decide
theorem cd_100_oct_norm_scale_k50 : oNorm (oScale 50 e1) = 2500 := by decide
end MinedFam24CayleyDickson
