import DTBRCore
import AdapterRNS
import AdapterWeightedDAG
import AdapterCategoryDFA
namespace MinedFam6LogicRNS
open DTBRCore AdapterRNS AdapterWeightedDAG AdapterCategoryDFA

theorem log_01_width_drop_n4_w1 : 4 * 2 ^ 1 + 1 < 4 * 2 ^ 2 + 1 := strict_width_drop 4 1 2 (by decide) (by decide)
theorem log_02_width_drop_n8_w1 : 8 * 2 ^ 1 + 1 < 8 * 2 ^ 2 + 1 := strict_width_drop 8 1 2 (by decide) (by decide)
theorem log_03_width_drop_n16_w2 : 16 * 2 ^ 2 + 1 < 16 * 2 ^ 3 + 1 := strict_width_drop 16 2 3 (by decide) (by decide)
theorem log_04_width_drop_n32_w2 : 32 * 2 ^ 2 + 1 < 32 * 2 ^ 3 + 1 := strict_width_drop 32 2 3 (by decide) (by decide)
theorem log_05_width_drop_n64_w3 : 64 * 2 ^ 3 + 1 < 64 * 2 ^ 4 + 1 := strict_width_drop 64 3 4 (by decide) (by decide)
theorem log_06_width_drop_n128_w3 : 128 * 2 ^ 3 + 1 < 128 * 2 ^ 4 + 1 := strict_width_drop 128 3 4 (by decide) (by decide)
theorem log_07_width_drop_n16_w4 : 16 * 2 ^ 4 + 1 < 16 * 2 ^ 5 + 1 := strict_width_drop 16 4 5 (by decide) (by decide)
theorem log_08_width_drop_n32_w4 : 32 * 2 ^ 4 + 1 < 32 * 2 ^ 5 + 1 := strict_width_drop 32 4 5 (by decide) (by decide)
theorem log_09_width_drop_n64_w5 : 64 * 2 ^ 5 + 1 < 64 * 2 ^ 6 + 1 := strict_width_drop 64 5 6 (by decide) (by decide)
theorem log_10_width_drop_n128_w6 : 128 * 2 ^ 6 + 1 < 128 * 2 ^ 7 + 1 := strict_width_drop 128 6 7 (by decide) (by decide)
theorem log_11_crt_unique_3_5 (a b : Nat) (ha : a < 15) (hb : b < 15) (h1 : a % 3 = b % 3) (h2 : a % 5 = b % 5) : a = b :=
  crt_unique_mod_prod a b 3 5 (by decide) ha hb h1 h2
theorem log_12_crt_unique_3_7 (a b : Nat) (ha : a < 21) (hb : b < 21) (h1 : a % 3 = b % 3) (h2 : a % 7 = b % 7) : a = b :=
  crt_unique_mod_prod a b 3 7 (by decide) ha hb h1 h2
theorem log_13_crt_unique_5_7 (a b : Nat) (ha : a < 35) (hb : b < 35) (h1 : a % 5 = b % 5) (h2 : a % 7 = b % 7) : a = b :=
  crt_unique_mod_prod a b 5 7 (by decide) ha hb h1 h2
theorem log_14_crt_unique_5_11 (a b : Nat) (ha : a < 55) (hb : b < 55) (h1 : a % 5 = b % 5) (h2 : a % 11 = b % 11) : a = b :=
  crt_unique_mod_prod a b 5 11 (by decide) ha hb h1 h2
theorem log_15_crt_unique_7_11 (a b : Nat) (ha : a < 77) (hb : b < 77) (h1 : a % 7 = b % 7) (h2 : a % 11 = b % 11) : a = b :=
  crt_unique_mod_prod a b 7 11 (by decide) ha hb h1 h2
theorem log_16_crt_unique_7_13 (a b : Nat) (ha : a < 91) (hb : b < 91) (h1 : a % 7 = b % 7) (h2 : a % 13 = b % 13) : a = b :=
  crt_unique_mod_prod a b 7 13 (by decide) ha hb h1 h2
theorem log_17_crt_unique_11_13 (a b : Nat) (ha : a < 143) (hb : b < 143) (h1 : a % 11 = b % 11) (h2 : a % 13 = b % 13) : a = b :=
  crt_unique_mod_prod a b 11 13 (by decide) ha hb h1 h2
theorem log_18_crt_unique_2_3 (a b : Nat) (ha : a < 6) (hb : b < 6) (h1 : a % 2 = b % 2) (h2 : a % 3 = b % 3) : a = b :=
  crt_unique_mod_prod a b 2 3 (by decide) ha hb h1 h2
theorem log_19_crt_unique_2_5 (a b : Nat) (ha : a < 10) (hb : b < 10) (h1 : a % 2 = b % 2) (h2 : a % 5 = b % 5) : a = b :=
  crt_unique_mod_prod a b 2 5 (by decide) ha hb h1 h2
theorem log_20_crt_unique_2_7 (a b : Nat) (ha : a < 14) (hb : b < 14) (h1 : a % 2 = b % 2) (h2 : a % 7 = b % 7) : a = b :=
  crt_unique_mod_prod a b 2 7 (by decide) ha hb h1 h2
theorem log_21_zero_skip_mod_7 : ∀ xs : List Nat, (xs ++ [0]).foldl (fun a b => (a + b) % 7) 0 = xs.foldl (fun a b => (a + b) % 7) 0 % 7 := fun xs => fold_zero_skip_mod xs 7
theorem log_22_zero_skip_mod_11 : ∀ xs : List Nat, (xs ++ [0]).foldl (fun a b => (a + b) % 11) 0 = xs.foldl (fun a b => (a + b) % 11) 0 % 11 := fun xs => fold_zero_skip_mod xs 11
theorem log_23_dfa_even_4 : dfaAccepts [true, true, true, true] = true := by decide
theorem log_24_dfa_odd_3 : dfaAccepts [true, true, true] = false := by decide
theorem log_25_dfa_even_6 : dfaAccepts [true, true, true, true, true, true] = true := by decide
end MinedFam6LogicRNS
