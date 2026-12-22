import DTBRCore
namespace Post5K_CyclicBurnside
open DTBRCore

def rot (n g x : Nat) : Nat := (g + x) % n

theorem rot_id (n x : Nat) (hx : x < n) : rot n 0 x = x := by
  unfold rot; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt hx

theorem rot_comm (n g h : Nat) : rot n g h = rot n h g := by
  unfold rot; rw [Nat.add_comm]

theorem rot_assoc (n g h x : Nat) : rot n (rot n g h) x = rot n g (rot n h x) := by
  unfold rot
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod g ((h + x) % n) n, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem rot_range (n g x : Nat) (hn : 0 < n) : rot n g x < n :=
  Nat.mod_lt _ hn

theorem rot_no_fix_of_pos_lt (n g x : Nat) (hg0 : 0 < g) (hgn : g < n) (hx : x < n) :
    rot n g x ≠ x := by
  unfold rot
  intro heq
  by_cases hsum : g + x < n
  · rw [Nat.mod_eq_of_lt hsum] at heq; omega
  · have hsub : g + x - n < n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at heq; omega

theorem rot_inv_cancel (n g x : Nat) (hg : g < n) (hx : x < n) :
    rot n (n - g) (rot n g x) = x := by
  rw [← rot_assoc]
  unfold rot
  have : (n - g + g) % n = 0 := by
    have heq : n - g + g = n := by omega
    rw [heq, Nat.mod_self]
  rw [this, Nat.zero_add]
  exact Nat.mod_eq_of_lt hx

end Post5K_CyclicBurnside
