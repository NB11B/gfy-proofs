import DTBRCore
import AdapterLogicCodes
namespace MinedFam8CodingTheory
open DTBRCore AdapterLogicCodes
def xorBit (a b : Nat) : Nat := (a + b) % 2
def parityCheck (xs : List Nat) : Nat := xs.foldl xorBit 0

theorem cod_01_even_parity_len_2 : parityCheck [1, 1] = 0 := by decide
theorem cod_02_even_parity_len_4 : parityCheck [1, 1, 1, 1] = 0 := by decide
theorem cod_03_even_parity_len_6 : parityCheck [1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_04_even_parity_len_8 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_05_even_parity_len_10 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_06_even_parity_len_12 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_07_even_parity_len_14 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_08_even_parity_len_16 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_09_even_parity_len_18 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_10_even_parity_len_20 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 0 := by decide
theorem cod_11_odd_error_detected_1 : parityCheck [1] = 1 := by decide
theorem cod_12_odd_error_detected_3 : parityCheck [1, 1, 1] = 1 := by decide
theorem cod_13_odd_error_detected_5 : parityCheck [1, 1, 1, 1, 1] = 1 := by decide
theorem cod_14_odd_error_detected_7 : parityCheck [1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_15_odd_error_detected_9 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_16_odd_error_detected_11 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_17_odd_error_detected_13 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_18_odd_error_detected_15 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_19_odd_error_detected_17 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_20_odd_error_detected_19 : parityCheck [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 1 := by decide
theorem cod_21_xor_self : ∀ a : Nat, xorBit (a % 2) (a % 2) = 0 := by intro a; unfold xorBit; omega
theorem cod_22_xor_zero_right : ∀ a : Nat, xorBit (a % 2) 0 = a % 2 := by intro a; unfold xorBit; omega
theorem cod_23_xor_comm : ∀ a b : Nat, xorBit a b = xorBit b a := by intro a b; unfold xorBit; omega
theorem cod_24_resolution_sound_law : ∀ a b c : Bool, (a || b) = true → (!b || c) = true → (a || c) = true := by intro a b c; cases a <;> cases b <;> cases c <;> decide
theorem cod_25_parity_append_zero : ∀ xs : List Nat, (xs ++ [0]).foldl (fun a b => (a + b) % 2) 0 = xs.foldl (fun a b => (a + b) % 2) 0 % 2 := fun xs => fold_zero_skip_mod xs 2
end MinedFam8CodingTheory
