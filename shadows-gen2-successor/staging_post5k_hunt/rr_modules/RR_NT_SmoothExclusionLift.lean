import DTBRCore
namespace RR_NT_SmoothExclusionLift

theorem three_not_dvd_pow2 (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    rcases ih with h1 | h2
    · right; omega
    · left; omega

theorem two_not_dvd_pow3 (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; omega

theorem five_not_dvd_pow2 (k : Nat) : 2 ^ k % 5 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; omega

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

end RR_NT_SmoothExclusionLift
