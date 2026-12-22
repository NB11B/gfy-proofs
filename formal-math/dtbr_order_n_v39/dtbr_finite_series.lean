/-!
# SHADOWS-SPACE-001 (WP 6.75) — Finite Series: Gauss Sum, Squares & Cubes (`dtbr_order_n_v39`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `gauss_sum`: `2 * sumNat n = n * (n + 1)`
  2. `sum_squares`: `6 * sumSq n = n * (n + 1) * (2 * n + 1)`
  3. `sum_cubes_eq_gauss_sq`: `4 * sumCube n = (n * (n + 1)) * (n * (n + 1))`
  4. `gauss_sum_off_by_one_fails`: negative control refuting `2 * sumNat n = n * n` at `n = 4`.
  5. `sum_squares_off_by_one_fails`: negative control refuting `6 * sumSq n = n * (n + 1) * (2 * n)` at `n = 3`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV39Series

def sumNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat n + (n + 1)

def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

def sumCube : Nat → Nat
  | 0 => 0
  | n + 1 => sumCube n + (n + 1) * (n + 1) * (n + 1)

theorem gauss_sum (n : Nat) : 2 * sumNat n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumNat k + (k + 1)) = (k + 1) * (k + 2)
    rw [Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem sum_squares (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 6 * (sumSq k + (k + 1) * (k + 1)) = (k + 1) * (k + 2) * (2 * (k + 1) + 1)
    rw [Nat.mul_add, ih]
    -- Expand both sides as polynomials in k with explicit Nat distributivity
    have hlhs : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
        (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
      rw [Nat.mul_comm k (k + 1), Nat.mul_assoc]
      rw [show 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) by
        rw [Nat.mul_comm 6, Nat.mul_assoc, Nat.mul_comm (k + 1) 6]]
      rw [← Nat.mul_add]
    have hrhs : (k + 1) * (k + 2) * (2 * (k + 1) + 1) =
        (k + 1) * ((k + 2) * (2 * k + 3)) := by
      rw [Nat.mul_assoc, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    rw [hlhs, hrhs]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem sum_cubes_eq_gauss_sq (n : Nat) :
    4 * sumCube n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 4 * (sumCube k + (k + 1) * (k + 1) * (k + 1)) =
      ((k + 1) * (k + 2)) * ((k + 1) * (k + 2))
    rw [Nat.mul_add, ih]
    have hlhs : (k * (k + 1)) * (k * (k + 1)) + 4 * ((k + 1) * (k + 1) * (k + 1)) =
        ((k + 1) * (k + 1)) * (k * k + 4 * (k + 1)) := by
      have h1 : (k * (k + 1)) * (k * (k + 1)) = ((k + 1) * (k + 1)) * (k * k) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have h2 : 4 * ((k + 1) * (k + 1) * (k + 1)) = ((k + 1) * (k + 1)) * (4 * (k + 1)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [h1, h2, ← Nat.mul_add]
    have hrhs : ((k + 1) * (k + 2)) * ((k + 1) * (k + 2)) =
        ((k + 1) * (k + 1)) * ((k + 2) * (k + 2)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hlhs, hrhs]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem gauss_sum_off_by_one_fails : 2 * sumNat 4 ≠ 4 * 4 := by
  decide

theorem sum_squares_off_by_one_fails : 6 * sumSq 3 ≠ 3 * 4 * (2 * 3) := by
  decide

end DTBROrderNV39Series
