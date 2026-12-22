import DTBRCore
namespace RR_Cmb_DoubleCountSums

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem gauss_two_mul_tri (n : Nat) : 2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triSum]
    have h1 : 2 * (triSum n + (n + 1)) = 2 * triSum n + 2 * (n + 1) := Nat.mul_add ..
    rw [h1, ih]
    have h2 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by rw [Nat.add_mul]
    rw [h2, Nat.mul_comm]

theorem list_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum :=
  List.sum_append

theorem handshaking_even_sum (e : Nat) : (2 * e) % 2 = 0 := by omega

theorem tri_mono (n : Nat) : triSum n ≤ triSum (n + 1) := by
  simp only [triSum]; omega

end RR_Cmb_DoubleCountSums
