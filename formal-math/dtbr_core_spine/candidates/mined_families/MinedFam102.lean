import DTBRCore
import MinedFam57BinomialIdentities
namespace MinedFam102
open DTBRCore MinedFam57BinomialIdentities

def hSum (r n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc i => acc + binom i r) 0

theorem hockey_r1_n4 : hSum 1 4 = binom 5 2 := by decide
theorem hockey_r2_n5 : hSum 2 5 = binom 6 3 := by decide
theorem hockey_r3_n6 : hSum 3 6 = binom 7 4 := by decide
theorem hockey_r4_n7 : hSum 4 7 = binom 8 5 := by decide
theorem hockey_r2_n7 : hSum 2 7 = binom 8 3 := by decide
theorem hockey_r3_n7 : hSum 3 7 = binom 8 4 := by decide
theorem hockey_zero_r (n : Nat) : hSum 0 n = n + 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    unfold hSum at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, binom_zero_right]
theorem hockey_drop_bottom_fails : hSum 2 5 ≠ binom 6 2 := by decide
theorem hockey_step (r n : Nat) : hSum r (n + 1) = hSum r n + binom (n + 1) r := by
  unfold hSum
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

def hockeyStratum : VerifiedStratum where
  name := "HockeyStickPos"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 2 ≤ hSum 0 n
  preserves := fun n _ => by rw [hockey_zero_r]; omega
  negWitness := 0
  negBreaks := by decide

end MinedFam102
