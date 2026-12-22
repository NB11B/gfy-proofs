import DTBRCore
import AdapterCombinatorics
namespace MinedFam3Combinatorics
open DTBRCore AdapterCombinatorics

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSum (n : Nat) : Nat := (List.range (n + 1)).foldl (fun acc k => acc + binom n k) 0

theorem comb_01_pascal_rowsum_0 : rowSum 0 = 1 := by decide
theorem comb_02_pascal_rowsum_1 : rowSum 1 = 2 := by decide
theorem comb_03_pascal_rowsum_2 : rowSum 2 = 4 := by decide
theorem comb_04_pascal_rowsum_3 : rowSum 3 = 8 := by decide
theorem comb_05_pascal_rowsum_4 : rowSum 4 = 16 := by decide
theorem comb_06_pascal_rowsum_5 : rowSum 5 = 32 := by decide
theorem comb_07_pascal_rowsum_6 : rowSum 6 = 64 := by decide
theorem comb_08_pascal_rowsum_7 : rowSum 7 = 128 := by decide
theorem comb_09_pascal_rowsum_8 : rowSum 8 = 256 := by decide
theorem comb_10_pascal_rowsum_9 : rowSum 9 = 512 := by decide
theorem comb_11_pascal_rowsum_10 : rowSum 10 = 1024 := by decide
theorem comb_12_binom_sym_3_1 : binom 3 1 = binom 3 (3 - 1) := by decide
theorem comb_13_binom_sym_4_1 : binom 4 1 = binom 4 (4 - 1) := by decide
theorem comb_14_binom_sym_5_1 : binom 5 1 = binom 5 (5 - 1) := by decide
theorem comb_15_binom_sym_5_2 : binom 5 2 = binom 5 (5 - 2) := by decide
theorem comb_16_binom_sym_6_1 : binom 6 1 = binom 6 (6 - 1) := by decide
theorem comb_17_binom_sym_6_2 : binom 6 2 = binom 6 (6 - 2) := by decide
theorem comb_18_binom_sym_7_2 : binom 7 2 = binom 7 (7 - 2) := by decide
theorem comb_19_binom_sym_7_3 : binom 7 3 = binom 7 (7 - 3) := by decide
theorem comb_20_binom_sym_8_3 : binom 8 3 = binom 8 (8 - 3) := by decide
theorem comb_21_pascal_rule_4_2 : binom 4 2 = binom 3 1 + binom 3 2 := by decide
theorem comb_22_pascal_rule_6_3 : binom 6 3 = binom 5 2 + binom 5 3 := by decide
theorem comb_23_pascal_rule_8_4 : binom 8 4 = binom 7 3 + binom 7 4 := by decide
theorem comb_24_incl_excl_2_law : ∀ a b : Bool, (if a || b then (1:Int) else 0) = (if a then 1 else 0) + (if b then 1 else 0) - (if a && b then 1 else 0) := incl_excl_2
theorem comb_25_incl_excl_3_law : ∀ a b c : Bool, (if a || b || c then (1:Int) else 0) = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) - (if a && b then 1 else 0) - (if a && c then 1 else 0) - (if b && c then 1 else 0) + (if a && b && c then 1 else 0) := incl_excl_3
end MinedFam3Combinatorics
