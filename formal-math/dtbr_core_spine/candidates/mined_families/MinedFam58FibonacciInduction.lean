import DTBRCore
namespace MinedFam58FibonacciInduction
open DTBRCore

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fibSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibSum n + fib (n + 1)

def fibSqSum : Nat → Nat
  | 0 => fib 0 * fib 0
  | n + 1 => fibSqSum n + fib (n + 1) * fib (n + 1)

def fibOddSum : Nat → Nat
  | 0 => 0
  | n + 1 => fibOddSum n + fib (2 * n + 1)

def fibEvenSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibEvenSum n + fib (2 * n + 2)

theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

theorem fib_sum_closed (n : Nat) : fibSum n + 1 = fib (n + 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change fibSum k + fib (k + 1) + 1 = fib (k + 1) + fib (k + 2)
    omega

theorem fib_sq_sum_closed (n : Nat) : fibSqSum n = fib n * fib (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibSqSum
    rw [ih]
    have : fib (k + 2) = fib k + fib (k + 1) := rfl
    grind

theorem fib_odd_sum_closed (n : Nat) : fibOddSum n = fib (2 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibOddSum
    rw [ih]
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h]; rfl

theorem fib_even_sum_closed (n : Nat) : fibEvenSum n + 1 = fib (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibEvenSum
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h]
    have hr : fib ((2 * k + 1) + 2) = fib (2 * k + 1) + fib (2 * k + 2) := rfl
    omega

theorem fib_add_formula (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction m generalizing n with
  | zero =>
    simp [fib]
  | succ k ih =>
    have hl : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [hl, ih (n + 1)]
    have h1 : fib (k + 2) = fib k + fib (k + 1) := rfl
    have h2 : fib (n + 2) = fib n + fib (n + 1) := rfl
    rw [h1, h2]
    grind

theorem fib_cassini (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = (-1 : Int) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : fib (k + 3) = fib (k + 1) + fib (k + 2) := rfl
    have h2 : fib (k + 2) = fib k + fib (k + 1) := rfl
    have hp : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
      rw [Int.pow_succ]; grind
    rw [h1, h2, hp]
    grind

theorem fib_double_even (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := fib_add_formula n n
  have heq : 2 * n + 1 = n + n + 1 := by omega
  rw [heq]; exact h

theorem fib_mono_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change fib (k + 1) ≤ fib k + fib (k + 1)
    omega

theorem fib_pos_of_pos (n : Nat) (h : 0 < n) : 0 < fib n := by
  cases n with
  | zero => omega
  | succ k =>
    have hm := fib_mono_succ k
    induction k with
    | zero => decide
    | succ j ih =>
      have : fib (j + 2) = fib j + fib (j + 1) := rfl
      have h1 := ih (by omega) (fib_mono_succ j)
      omega

end MinedFam58FibonacciInduction
