import DTBRCore
namespace MinedFam104
open DTBRCore

def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

theorem st2_zero_zero : stirling2 0 0 = 1 := rfl
theorem st2_self (n : Nat) : stirling2 n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have habove : ∀ a b : Nat, a < b → stirling2 a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ p ihp =>
        intro b hb; cases b with
        | zero => omega
        | succ q => unfold stirling2; rw [ihp (q + 1) (by omega), ihp q (by omega)]; omega
    unfold stirling2; rw [habove m (m + 1) (by omega), ih]; omega
theorem st2_3_2 : stirling2 3 2 = 3 := by decide
theorem st2_4_2 : stirling2 4 2 = 7 := by decide
theorem st2_4_3 : stirling2 4 3 = 6 := by decide
theorem st2_5_2 : stirling2 5 2 = 15 := by decide
theorem st2_5_3 : stirling2 5 3 = 25 := by decide
theorem st2_bell_4 : stirling2 4 0 + stirling2 4 1 + stirling2 4 2 + stirling2 4 3 + stirling2 4 4 = 15 := by decide
theorem st2_drop_k_fails : stirling2 3 2 + stirling2 3 1 ≠ stirling2 4 2 := by decide

def stirlingStratum : VerifiedStratum where
  name := "StirlingDiagonalOne"
  α := Nat
  op := fun n => n + 1
  inv := fun n => stirling2 n n = 1 ∧ 1 ≤ n
  preserves := fun n hn => ⟨st2_self (n + 1), by omega⟩
  negWitness := 0
  negBreaks := by decide

end MinedFam104
