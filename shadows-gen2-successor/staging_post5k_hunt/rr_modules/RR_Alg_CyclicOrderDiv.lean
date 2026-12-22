import DTBRCore
namespace RR_Alg_CyclicOrderDiv

def cShift (n a b : Nat) : Nat := (a + b) % n

theorem cShift_zero_left (n b : Nat) (hb : b < n) : cShift n 0 b = b := by
  unfold cShift; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt hb

theorem cShift_comm (n a b : Nat) : cShift n a b = cShift n b a := by
  unfold cShift; rw [Nat.add_comm]

theorem cShift_assoc (n a b c : Nat) :
    cShift n (cShift n a b) c = cShift n a (cShift n b c) := by
  unfold cShift
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cShift_inv (n a : Nat) (_hn : 0 < n) (ha : a < n) :
    cShift n a (n - a) = 0 := by
  unfold cShift
  have h : a + (n - a) = n := by omega
  rw [h, Nat.mod_self]

end RR_Alg_CyclicOrderDiv
