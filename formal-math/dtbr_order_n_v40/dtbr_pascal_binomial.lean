/-!
# SHADOWS-SPACE-001 (WP 6.80) — Binomial Coefficients / Pascal's Triangle (`dtbr_order_n_v40`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `binom_out_of_range_zero`: `n < k → binom n k = 0`.
  2. `binom_self`: `binom n n = 1`.
  3. `binom_symm`: `k ≤ n → binom n k = binom n (n - k)` (Pascal mirror symmetry!).
  4. `rowSum_eq_pow2`: `rowSum n = 2 ^ n` (exact row-sum identity!).
  5. `pascal_off_by_one_fails`: negative control refuting `rowSum 4 = 2 ^ 3`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV40Pascal

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSumAux (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => rowSumAux n k + binom n (k + 1)

def rowSum (n : Nat) : Nat :=
  rowSumAux n n

theorem binom_out_of_range_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom, ih, binom_out_of_range_zero n' (n' + 1) (by omega)]

theorem binom_symm (n k : Nat) (h : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n' ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom, binom_self]
    | succ k' =>
      by_cases hlast : k' = n'
      · subst hlast
        simp only [Nat.sub_self, binom, binom_self, binom_out_of_range_zero k' (k' + 1) (by omega)]
      · have hkn : k' + 1 ≤ n' := by omega
        have hsub : n' + 1 - (k' + 1) = (n' - (k' + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : binom n' k' = binom n' (n' - k') := ih k' (by omega)
        have h2 : binom n' (k' + 1) = binom n' (n' - (k' + 1)) := ih (k' + 1) hkn
        have heq : n' - k' = (n' - (k' + 1)) + 1 := by omega
        rw [heq] at h1
        rw [h1, h2]
        omega

theorem rowSumAux_succ (n k : Nat) :
    rowSumAux (n + 1) (k + 1) = rowSumAux n k + rowSumAux n (k + 1) := by
  induction k with
  | zero =>
    simp only [rowSumAux, binom]
  | succ k' ih =>
    simp only [rowSumAux, binom] at ih ⊢
    omega

theorem rowSum_eq_pow2 (n : Nat) : rowSum n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    have hsplit : rowSum (n' + 1) = rowSumAux n' n' + rowSumAux n' (n' + 1) := by
      exact rowSumAux_succ n' n'
    have hextra : rowSumAux n' (n' + 1) = rowSumAux n' n' := by
      simp only [rowSumAux, binom_out_of_range_zero n' (n' + 1) (by omega), Nat.add_zero]
    rw [hsplit, hextra]
    change rowSum n' + rowSum n' = 2 ^ (n' + 1)
    rw [ih, Nat.pow_succ]
    omega

theorem pascal_off_by_one_fails : rowSum 4 ≠ 2 ^ 3 := by
  decide

end DTBROrderNV40Pascal
