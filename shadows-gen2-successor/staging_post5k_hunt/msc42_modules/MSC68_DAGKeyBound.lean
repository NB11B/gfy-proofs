import DTBRCore
namespace MSC68_DAGKeyBound
theorem key_space_double (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]
end MSC68_DAGKeyBound
