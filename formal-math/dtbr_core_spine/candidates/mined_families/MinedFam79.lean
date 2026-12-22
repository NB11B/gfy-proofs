import DTBRCore
namespace MinedFam79
open DTBRCore

theorem xor_self_zero (a : Nat) : Nat.xor a a = 0 := by
  exact Nat.xor_self a

theorem xor_zero_right (a : Nat) : Nat.xor a 0 = a := by
  exact Nat.xor_zero a

theorem xor_zero_left (a : Nat) : Nat.xor 0 a = a := by
  exact Nat.zero_xor a

theorem xor_comm_nat (a b : Nat) : Nat.xor a b = Nat.xor b a := by
  exact Nat.xor_comm a b

theorem xor_assoc_nat (a b c : Nat) : Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) := by
  exact Nat.xor_assoc a b c

theorem xor_invol (k x : Nat) : Nat.xor k (Nat.xor k x) = x := by
  change k ^^^ (k ^^^ x) = x
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_mask_lt (k x : Nat) (hk : k < 16) (hx : x < 16) : Nat.xor k x < 16 := by
  exact Nat.xor_lt_two_pow (n := 4) hk hx

theorem xor_vs_add_carry_witness : Nat.xor 5 3 ≠ 5 + 3 := by decide
theorem xor_15_15_zero : Nat.xor 15 15 = 0 := by decide

def xorAffineStratum : VerifiedStratum where
  name := "Xor4BitClosure"
  α := Nat
  op := fun x => Nat.xor 5 x
  inv := fun x => x < 16
  preserves := fun x hx => xor_mask_lt 5 x (by decide) hx
  negWitness := 16
  negBreaks := by decide

end MinedFam79
