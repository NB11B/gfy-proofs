import DTBRCore
namespace MinedFam108
open DTBRCore

-- 3-bit maximal-length LFSR: x^3 + x + 1, period 2^3 - 1 = 7
def lfsr3 (s : Nat) : Nat :=
  let fb := Nat.xor (s &&& 1) ((s >>> 1) &&& 1)
  (s >>> 1) ||| (fb <<< 2)
def lfsr3Iter : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => lfsr3Iter k (lfsr3 s)

theorem lfsr3_zero_fixed : lfsr3 0 = 0 := by decide
theorem lfsr3_period_7 : lfsr3Iter 7 1 = 1 := by decide
theorem lfsr3_no_short_1 : lfsr3Iter 1 1 ≠ 1 := by decide
theorem lfsr3_no_short_2 : lfsr3Iter 2 1 ≠ 1 := by decide
theorem lfsr3_no_short_3 : lfsr3Iter 3 1 ≠ 1 := by decide
theorem lfsr3_no_short_4 : lfsr3Iter 4 1 ≠ 1 := by decide
theorem lfsr3_no_short_5 : lfsr3Iter 5 1 ≠ 1 := by decide
theorem lfsr3_no_short_6 : lfsr3Iter 6 1 ≠ 1 := by decide
theorem lfsr3_nonzero_closed : ∀ s : Fin 8, s.val ≠ 0 → lfsr3 s.val ≠ 0 ∧ lfsr3 s.val < 8 := by decide

def lfsrStratum : VerifiedStratum where
  name := "LFSR3NonzeroState"
  α := Nat
  op := lfsr3
  inv := fun s => s ≠ 0 ∧ s < 8
  preserves := fun s hs => lfsr3_nonzero_closed ⟨s, hs.2⟩ hs.1
  negWitness := 0
  negBreaks := by decide

end MinedFam108
