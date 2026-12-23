import DTBRCore
import MinedFam33PythagoreanTriples
import MSC68_DAGKeyBound

namespace Stage3PythagKeyBoundBridge
open DTBRCore

-- Quadratic Pythagorean parameterization (m > n >= 1)
def pythA (m n : Nat) : Nat := m * m - n * n
def pythB (m n : Nat) : Nat := 2 * m * n
def pythC (m n : Nat) : Nat := m * m + n * n

theorem pyth_nondeg_3_2 :
    pythA 3 2 = 5 ∧ pythB 3 2 = 12 ∧ pythC 3 2 = 13 ∧
    5 * 5 + 12 * 12 = 13 * 13 ∧
    pythC 3 2 ≤ 2 ^ 4 := by
  exact ⟨by decide, by decide, by decide, MinedFam33PythagoreanTriples.py_003_triple_3_2, by decide⟩

-- Universal Pythagorean-to-keyspace bound: if m^2 + n^2 <= 2^k then 2*m*n <= 2^k
theorem pyth_leg_le_keyspace (m n k : Nat) (h : pythC m n ≤ 2 ^ k) :
    pythB m n ≤ 2 ^ k := by
  unfold pythC at h
  unfold pythB
  have hle : 2 * m * n ≤ m * m + n * n := by
    by_cases hmn : n ≤ m
    · rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
      have he : (n + d) * (n + d) + n * n = 2 * (n + d) * n + d * d := by grind
      omega
    · rcases Nat.exists_eq_add_of_le (Nat.le_of_not_le hmn) with ⟨d, rfl⟩
      have he : m * m + (m + d) * (m + d) = 2 * m * (m + d) + d * d := by grind
      omega
  exact Nat.le_trans hle h

-- Doubling bit-depth strictly preserves Pythagorean hypotenuse containment (via MSC68_DAGKeyBound)
theorem pyth_keyspace_double_preserves (m n k : Nat) (h : pythC m n ≤ 2 ^ k) :
    pythC m n ≤ 2 ^ (k + 1) := by
  rw [MSC68_DAGKeyBound.key_space_double k]; omega

def pythagKeyStratum : VerifiedStratum where
  name := "WL_02_MinedFam33_MSC68_PythagKeyBound"
  α := Nat
  op := fun k => k + 1
  inv := fun k => pythC 3 2 ≤ 2 ^ k
  preserves := fun k hk => by
    rw [MSC68_DAGKeyBound.key_space_double k]; omega
  negWitness := 3
  negBreaks := by decide

theorem stage3_pythag_key_master (m n k : Nat) (h : pythC m n ≤ 2 ^ k) :
    pythB m n ≤ 2 ^ k ∧
    pythC m n ≤ 2 ^ (k + 1) ∧
    pythC 3 2 ≤ 2 ^ 4 :=
  ⟨pyth_leg_le_keyspace m n k h, pyth_keyspace_double_preserves m n k h, pyth_nondeg_3_2.2.2.2.2⟩

end Stage3PythagKeyBoundBridge
