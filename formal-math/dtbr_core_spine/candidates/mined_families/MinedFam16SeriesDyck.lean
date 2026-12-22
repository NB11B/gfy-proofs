import DTBRCore
namespace MinedFam16SeriesDyck
open DTBRCore
def gaussSum : Nat → Nat
  | 0 => 0
  | n + 1 => gaussSum n + (n + 1)
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)
def dyckOk (s : List Bool) : Bool :=
  let rec go : Int → List Bool → Bool
    | d, [] => d == 0
    | d, true :: rest => go (d + 1) rest
    | d, false :: rest => if d > 0 then go (d - 1) rest else false
  go 0 s

theorem sd_01_gauss_universal (n : Nat) : 2 * gaussSum n = n * (n + 1) := by induction n with | zero => rfl | succ n ih => simp only [gaussSum]; grind
theorem sd_02_sumsq_universal (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by induction n with | zero => rfl | succ n ih => simp only [sumSq]; grind
theorem sd_03_gauss_1 : gaussSum 1 = 1 := by decide
theorem sd_04_gauss_2 : gaussSum 2 = 3 := by decide
theorem sd_05_gauss_3 : gaussSum 3 = 6 := by decide
theorem sd_06_gauss_4 : gaussSum 4 = 10 := by decide
theorem sd_07_gauss_5 : gaussSum 5 = 15 := by decide
theorem sd_08_gauss_6 : gaussSum 6 = 21 := by decide
theorem sd_09_gauss_7 : gaussSum 7 = 28 := by decide
theorem sd_10_gauss_8 : gaussSum 8 = 36 := by decide
theorem sd_11_gauss_9 : gaussSum 9 = 45 := by decide
theorem sd_12_gauss_10 : gaussSum 10 = 55 := by decide
theorem sd_13_sumsq_1 : sumSq 1 = 1 := by decide
theorem sd_14_sumsq_2 : sumSq 2 = 5 := by decide
theorem sd_15_sumsq_3 : sumSq 3 = 14 := by decide
theorem sd_16_sumsq_4 : sumSq 4 = 30 := by decide
theorem sd_17_sumsq_5 : sumSq 5 = 55 := by decide
theorem sd_18_sumsq_6 : sumSq 6 = 91 := by decide
theorem sd_19_sumsq_7 : sumSq 7 = 140 := by decide
theorem sd_20_sumsq_8 : sumSq 8 = 204 := by decide
theorem sd_21_dyck_empty : dyckOk [] = true := by decide
theorem sd_22_dyck_pair : dyckOk [true, false] = true := by decide
theorem sd_23_dyck_nested : dyckOk [true, true, false, false] = true := by decide
theorem sd_24_dyck_unmatched_close : dyckOk [false] = false := by decide
theorem sd_25_dyck_unmatched_open : dyckOk [true, true, false] = false := by decide
end MinedFam16SeriesDyck
