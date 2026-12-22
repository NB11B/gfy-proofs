import DTBRCore
namespace MinedFam57BinomialIdentities
open DTBRCore

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSum : Nat → Nat
  | 0 => binom 0 0
  | n + 1 =>
    let rec go (k : Nat) : Nat :=
      match k with
      | 0 => binom (n + 1) 0
      | j + 1 => go j + binom (n + 1) (j + 1)
    go (n + 1)

def binomRowSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => binomRowSum n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_above_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      unfold binom
      rw [ih j (by omega), ih (j + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [ih, binom_above_zero m (m + 1) (by omega)]

theorem binom_pascal (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [binom_zero_right m, ih]
    omega

theorem binom_symm (n k : Nat) (h : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero_right, binom_self]
    | succ j =>
      by_cases hj : j = m
      · subst hj
        simp only [Nat.sub_self, binom_self, binom_zero_right]
      · have hjm : j < m := by omega
        have heq : m + 1 - (j + 1) = (m - j - 1) + 1 := by omega
        rw [heq]
        unfold binom
        have h1 : binom m j = binom m (m - j) := ih j (by omega)
        have h2 : binom m (j + 1) = binom m (m - (j + 1)) := ih (j + 1) (by omega)
        have h3 : m - (j + 1) = m - j - 1 := by omega
        have h4 : (m - j - 1) + 1 = m - j := by omega
        rw [h1, h2, h3, h4]
        omega

private theorem binomRowSum_step (n k : Nat) :
    binomRowSum (n + 1) (k + 1) = binomRowSum n k + binomRowSum n (k + 1) := by
  induction k with
  | zero =>
    change binom (n + 1) 0 + binom (n + 1) 1 = binom n 0 + (binom n 0 + binom n 1)
    rw [binom_zero_right, binom_zero_right, binom_one_right, binom_one_right]
    omega
  | succ j ih =>
    calc
      binomRowSum (n + 1) (j + 2)
          = binomRowSum (n + 1) (j + 1) + binom (n + 1) (j + 2) := rfl
      _ = (binomRowSum n j + binomRowSum n (j + 1)) + (binom n (j + 1) + binom n (j + 2)) := by
            rw [ih]; rfl
      _ = (binomRowSum n j + binom n (j + 1)) + (binomRowSum n (j + 1) + binom n (j + 2)) := by
            omega
      _ = binomRowSum n (j + 1) + binomRowSum n (j + 2) := rfl

theorem binom_row_sum_eq_pow2 (n : Nat) : binomRowSum n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [binomRowSum_step m m]
    have h_ext : binomRowSum m (m + 1) = binomRowSum m m := by
      change binomRowSum m m + binom m (m + 1) = binomRowSum m m
      rw [binom_above_zero m (m + 1) (by omega)]
      omega
    rw [h_ext, ih]
    simp [Nat.pow_succ]
    omega

theorem binom_choose_two_twice (n : Nat) : 2 * binom n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [binom_one_right m]
    cases m with
    | zero => decide
    | succ k => grind

theorem binom_pos_of_le (n k : Nat) (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases k with
    | zero => rw [binom_zero_right]; decide
    | succ j =>
      unfold binom
      have h1 : 0 < binom m j := ih j (by omega)
      omega

theorem binom_hockey_stick_2 (n : Nat) :
    (List.range n).foldl (fun acc k => acc + binom (k + 1) 1) 0 = binom (n + 1) 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    change binom (m + 1) 2 + binom (m + 1) 1 = binom (m + 1) 1 + binom (m + 1) 2
    omega

end MinedFam57BinomialIdentities
