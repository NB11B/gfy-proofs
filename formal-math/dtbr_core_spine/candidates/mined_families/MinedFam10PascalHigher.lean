import DTBRCore
namespace MinedFam10PascalHigher
open DTBRCore
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem pas_01_choose_1_1_eq_1 : binom 1 1 = 1 := by decide
theorem pas_02_choose_2_1_eq_2 : binom 2 1 = 2 := by decide
theorem pas_03_choose_3_1_eq_3 : binom 3 1 = 3 := by decide
theorem pas_04_choose_4_1_eq_4 : binom 4 1 = 4 := by decide
theorem pas_05_choose_5_1_eq_5 : binom 5 1 = 5 := by decide
theorem pas_06_choose_6_1_eq_6 : binom 6 1 = 6 := by decide
theorem pas_07_choose_7_1_eq_7 : binom 7 1 = 7 := by decide
theorem pas_08_choose_8_1_eq_8 : binom 8 1 = 8 := by decide
theorem pas_09_choose_9_1_eq_9 : binom 9 1 = 9 := by decide
theorem pas_10_choose_10_1_eq_10 : binom 10 1 = 10 := by decide
theorem pas_11_choose_2_2_eq_1 : binom 2 2 = 1 := by decide
theorem pas_12_choose_3_2_eq_3 : binom 3 2 = 3 := by decide
theorem pas_13_choose_4_2_eq_6 : binom 4 2 = 6 := by decide
theorem pas_14_choose_5_2_eq_10 : binom 5 2 = 10 := by decide
theorem pas_15_choose_6_2_eq_15 : binom 6 2 = 15 := by decide
theorem pas_16_choose_7_2_eq_21 : binom 7 2 = 21 := by decide
theorem pas_17_choose_8_2_eq_28 : binom 8 2 = 28 := by decide
theorem pas_18_choose_9_2_eq_36 : binom 9 2 = 36 := by decide
theorem pas_19_choose_10_2_eq_45 : binom 10 2 = 45 := by decide
theorem pas_20_choose_11_2_eq_55 : binom 11 2 = 55 := by decide
theorem pas_21_sym_6_2 : binom 6 2 = binom 6 (6 - 2) := by decide
theorem pas_22_sym_7_3 : binom 7 3 = binom 7 (7 - 3) := by decide
theorem pas_23_sym_8_3 : binom 8 3 = binom 8 (8 - 3) := by decide
theorem pas_24_sym_9_4 : binom 9 4 = binom 9 (9 - 4) := by decide
theorem pas_25_sym_10_4 : binom 10 4 = binom 10 (10 - 4) := by decide
end MinedFam10PascalHigher
