import DTBRCore
namespace MSC05_PascalRule

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem pascal_recurrence (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_self_eq_one (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m j : Nat, m < j → binom m j = 0 := by
      intro m
      induction m with
      | zero => intro j hj; cases j with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro j hj
        cases j with
        | zero => omega
        | succ b =>
          simp only [binom, iha b (by omega), iha (b + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (by omega)]

end MSC05_PascalRule
