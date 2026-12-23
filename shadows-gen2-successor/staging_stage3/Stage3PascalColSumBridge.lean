import DTBRCore
import MinedFam57BinomialIdentities
import MinedFam76
import MSC05_PascalRule

/-!
# Stage3PascalColSumBridge (WL #11: MinedFam76 × MSC 05)

Connects `MinedFam76.sumBinomCol` / `MinedFam57BinomialIdentities.binom` directly
to `MSC05_PascalRule.binom` via a proved structural isomorphism, unifying the
hockey-stick column sum and Pascal diagonal identity into a single
`DTBRCore.VerifiedStratum`.
-/

namespace Stage3PascalColSumBridge

open DTBRCore

/-- Direct kernel isomorphism between `MinedFam57BinomialIdentities.binom` and `MSC05_PascalRule.binom`. -/
theorem binom_eq_msc05 (n k : Nat) :
    MinedFam57BinomialIdentities.binom n k = MSC05_PascalRule.binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j =>
      change MinedFam57BinomialIdentities.binom m j + MinedFam57BinomialIdentities.binom m (j + 1) =
             MSC05_PascalRule.binom m j + MSC05_PascalRule.binom m (j + 1)
      rw [ih j, ih (j + 1)]

/-- Hockey-stick column sum expressed directly in terms of `MSC05_PascalRule.binom`. -/
theorem msc05_col_sum_pascal_step (n k : Nat) :
    MinedFam76.sumBinomCol (k + 1) (n + 1) = MSC05_PascalRule.binom (n + 2) (k + 2) := by
  rw [MinedFam76.col_sum_pascal_step, binom_eq_msc05]

/-- Combined diagonal + column-sum identity across both modules. -/
theorem pascal_diag_and_col_sum (n : Nat) :
    MSC05_PascalRule.binom n n = 1 ∧ MinedFam76.sumBinomCol 0 n = n + 1 :=
  ⟨MSC05_PascalRule.binom_self_eq_one n, MinedFam76.hockey_stick_zero n⟩

/-- Non-degenerate `DTBRCore.VerifiedStratum` combining `MinedFam76` positivity and `MSC05_PascalRule` diagonal. -/
def pascalColSumStratum : VerifiedStratum where
  name := "Stage3_WL11_PascalColSum_MinedFam76_MSC05"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 0 < MinedFam57BinomialIdentities.binom n 2 ∧ MSC05_PascalRule.binom n n = 1
  preserves := fun n ⟨hpos, _⟩ => by
    refine ⟨?_, MSC05_PascalRule.binom_self_eq_one (n + 1)⟩
    have h2 : 2 ≤ n := by
      by_cases h : n < 2
      · have hz := MinedFam57BinomialIdentities.binom_above_zero n 2 h
        omega
      · omega
    exact MinedFam57BinomialIdentities.binom_pos_of_le (n + 1) 2 (by omega)
  negWitness := 1
  negBreaks := by decide

end Stage3PascalColSumBridge
