import DTBRCore
namespace MSC60_DiscreteMarkov
def tailMass (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (x, w) :: rest => (if a ≤ x then w else 0) + tailMass a rest
def expectSum : List (Nat × Nat) → Nat
  | [] => 0
  | (x, w) :: rest => x * w + expectSum rest
theorem markov_ineq_list (a : Nat) (dist : List (Nat × Nat)) :
    a * tailMass a dist ≤ expectSum dist := by
  induction dist with
  | nil => simp [tailMass, expectSum]
  | cons e rest ih =>
    rcases e with ⟨x, w⟩
    simp only [tailMass, expectSum, Nat.mul_add]
    by_cases hax : a ≤ x
    · simp only [hax, ↓reduceIte]
      have hm : a * w ≤ x * w := Nat.mul_le_mul_right w hax
      omega
    · simp only [hax, ↓reduceIte, Nat.mul_zero, Nat.zero_add]; omega
end MSC60_DiscreteMarkov
