import DTBRCore
import MinedFam57BinomialIdentities
namespace MinedFam101
open DTBRCore MinedFam57BinomialIdentities

def vConv (m n r : Nat) : Nat :=
  (List.range (r + 1)).foldl (fun acc k => acc + binom m k * binom n (r - k)) 0

theorem vand_1_1_1 : vConv 1 1 1 = binom 2 1 := by decide
theorem vand_2_3_2 : vConv 2 3 2 = binom 5 2 := by decide
theorem vand_3_3_3 : vConv 3 3 3 = binom 6 3 := by decide
theorem vand_4_3_3 : vConv 4 3 3 = binom 7 3 := by decide
theorem vand_4_4_4 : vConv 4 4 4 = binom 8 4 := by decide
theorem vand_5_3_4 : vConv 5 3 4 = binom 8 4 := by decide
theorem vand_zero_r (m n : Nat) : vConv m n 0 = 1 := by
  simp [vConv, binom_zero_right]
theorem vand_symm_3_5_3 : vConv 3 5 3 = vConv 5 3 3 := by decide
theorem vand_off_by_one_fails :
    (List.range 2).foldl (fun acc k => acc + binom 2 k * binom 2 (2 - k)) 0 ≠ binom 4 2 := by decide

def vandStratum : VerifiedStratum where
  name := "VandermondePos"
  α := Nat
  op := fun r => r + 1
  inv := fun r => 1 ≤ r
  preserves := fun _ hr => by omega
  negWitness := 0
  negBreaks := by decide

end MinedFam101
