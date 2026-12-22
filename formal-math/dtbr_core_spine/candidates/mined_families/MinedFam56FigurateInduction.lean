import DTBRCore
namespace MinedFam56FigurateInduction
open DTBRCore

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

def pent : Nat → Nat
  | 0 => 0
  | n + 1 => pent n + (3 * n + 1)

def hex : Nat → Nat
  | 0 => 0
  | n + 1 => hex n + (4 * n + 1)

def sqSum : Nat → Nat
  | 0 => 0
  | n + 1 => sqSum n + (n + 1) * (n + 1)

def cubeSum : Nat → Nat
  | 0 => 0
  | n + 1 => cubeSum n + (n + 1) * (n + 1) * (n + 1)

theorem tri_closed (n : Nat) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold tri; grind

theorem tri_step (n : Nat) : tri (n + 1) = tri n + (n + 1) := rfl

theorem tri_plus_prev_eq_sq (n : Nat) : tri n + tri (n + 1) = (n + 1) * (n + 1) := by
  have h1 := tri_closed n
  have h2 := tri_closed (n + 1)
  grind

theorem odd_sum_eq_sq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold oddSum; grind

theorem sq_diff_consecutive (n : Nat) : (n + 1) * (n + 1) - n * n = 2 * n + 1 := by
  grind

theorem pent_closed (n : Nat) : 2 * pent n = n * (3 * n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold pent
    cases k with
    | zero => decide
    | succ m => grind

theorem hex_closed (n : Nat) : hex n = n * (2 * n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold hex
    cases k with
    | zero => decide
    | succ m => grind

theorem hex_eq_tri_odd (n : Nat) (hn : 1 ≤ n) : hex n = tri (2 * n - 1) := by
  have h1 := hex_closed n
  have h2 := tri_closed (2 * n - 1)
  have h3 : (2 * n - 1) + 1 = 2 * n := by omega
  rw [h3] at h2
  have h4 : 2 * hex n = 2 * tri (2 * n - 1) := by
    rw [h1, h2]
    rw [Nat.mul_comm (2 * n - 1) (2 * n)]
    rw [Nat.mul_assoc]
  omega

theorem six_sq_sum_closed (n : Nat) : 6 * sqSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sqSum; grind

theorem four_cube_sum_closed (n : Nat) : 4 * cubeSum n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold cubeSum; grind

end MinedFam56FigurateInduction
