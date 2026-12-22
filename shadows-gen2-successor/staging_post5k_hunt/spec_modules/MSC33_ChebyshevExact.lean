import DTBRCore
namespace MSC33_ChebyshevExact

def cheb : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * cheb (n + 1) x - cheb n x

theorem cheb_at_one (n : Nat) : cheb n 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [cheb, ih (m + 1) (by omega), ih m (by omega)]
      decide

theorem cheb_two_formula (x : Int) : cheb 2 x = 2 * x * x - 1 := rfl

end MSC33_ChebyshevExact
