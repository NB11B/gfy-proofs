import DTBRCore
namespace MinedFam99
open DTBRCore

-- Primitive 4th root of unity mod 17: w = 4 (4^2 = 16 = -1, 4^4 = 1 mod 17)
def nttSum4 (w j : Nat) : Nat :=
  (1 + w ^ j + (w ^ (2 * j)) + (w ^ (3 * j))) % 17

theorem ntt_w4_order : (4 ^ 4) % 17 = 1 := by decide
theorem ntt_w4_half : (4 ^ 2) % 17 = 16 := by decide
theorem ntt_w4_j0 : nttSum4 4 0 = 4 := by decide
theorem ntt_w4_j1 : nttSum4 4 1 = 0 := by decide
theorem ntt_w4_j2 : nttSum4 4 2 = 0 := by decide
theorem ntt_w4_j3 : nttSum4 4 3 = 0 := by decide
theorem ntt_nonprim_w1_fails : nttSum4 1 1 ≠ 0 := by decide
theorem ntt_nonprim_w16_j2_fails : nttSum4 16 2 ≠ 0 := by decide
theorem ntt_w13_j1 : nttSum4 13 1 = 0 := by decide

def nttStratum : VerifiedStratum where
  name := "NTTMod17Orthogonal"
  α := Nat
  op := fun j => (j + 1) % 4
  inv := fun j => j < 4
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 4
  negBreaks := by decide

end MinedFam99
