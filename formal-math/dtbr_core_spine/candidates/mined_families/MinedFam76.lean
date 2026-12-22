import DTBRCore
import MinedFam57BinomialIdentities
namespace MinedFam76
open DTBRCore MinedFam57BinomialIdentities

def sumBinomCol (k : Nat) : Nat → Nat
  | 0 => binom 0 k
  | n + 1 => sumBinomCol k n + binom (n + 1) k

theorem col_sum_pascal_step (n k : Nat) :
    sumBinomCol (k + 1) (n + 1) = binom (n + 2) (k + 2) := by
  induction n with
  | zero =>
    unfold sumBinomCol
    change binom 0 (k + 1) + binom 1 (k + 1) = binom 1 (k + 1) + binom 1 (k + 2)
    rw [binom_above_zero 0 (k + 1) (by omega), binom_above_zero 1 (k + 2) (by omega)]; omega
  | succ m ih =>
    change sumBinomCol (k + 1) (m + 1) + binom (m + 2) (k + 1) = binom (m + 2) (k + 1) + binom (m + 2) (k + 2)
    rw [ih]; omega

theorem hockey_stick_zero (n : Nat) : sumBinomCol 0 n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change sumBinomCol 0 m + binom (m + 1) 0 = m + 1 + 1
    rw [ih, binom_zero_right]

theorem binom_two_zero : binom 2 0 = 1 := rfl
theorem binom_five_two : binom 5 2 = 10 := by decide
theorem binom_six_three : binom 6 3 = 20 := by decide
theorem binom_seven_three : binom 7 3 = 35 := by decide
theorem binom_eight_four : binom 8 4 = 70 := by decide

theorem vandermonde_2_2_2 :
    binom 2 0 * binom 2 2 + binom 2 1 * binom 2 1 + binom 2 2 * binom 2 0 = binom 4 2 := by decide

theorem binom_pascal_row_mono (n : Nat) : binomRowSum n n ≤ binomRowSum (n + 1) (n + 1) := by
  rw [binom_row_sum_eq_pow2, binom_row_sum_eq_pow2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def binomRowStratum : VerifiedStratum where
  name := "BinomialRowPos"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 0 < binom n 2
  preserves := fun n hn => by
    have h2 : 2 ≤ n := by
      by_cases h : n < 2
      · have := binom_above_zero n 2 h; omega
      · omega
    exact binom_pos_of_le (n + 1) 2 (by omega)
  negWitness := 1
  negBreaks := by decide

end MinedFam76
