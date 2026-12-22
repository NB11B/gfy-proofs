import DTBRCore
namespace MinedFam128
open DTBRCore

def nimSum3 (a b c : Nat) : Nat := Nat.xor (Nat.xor a b) c

theorem nim_0_0_0 : nimSum3 0 0 0 = 0 := by decide
theorem nim_1_2_3_losing : nimSum3 1 2 3 = 0 := by decide
theorem nim_3_4_7_losing : nimSum3 3 4 7 = 0 := by decide
theorem nim_1_2_4_winning : nimSum3 1 2 4 ≠ 0 := by decide
theorem nim_pair_zero (a : Nat) : nimSum3 a a 0 = 0 := by
  unfold nimSum3; change (a ^^^ a) ^^^ 0 = 0; rw [Nat.xor_self, Nat.zero_xor]
theorem nim_comm_12 (a b c : Nat) : nimSum3 a b c = nimSum3 b a c := by
  unfold nimSum3; change (a ^^^ b) ^^^ c = (b ^^^ a) ^^^ c; rw [Nat.xor_comm a b]
theorem nim_cancel_move (a b c : Nat) (h : nimSum3 a b c = 0) :
    c = Nat.xor a b := by
  unfold nimSum3 at h
  change (a ^^^ b) ^^^ c = 0 at h
  have := congrArg (fun x => (a ^^^ b) ^^^ x) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
  exact this
theorem nim_add_not_xor : 1 + 2 + 3 ≠ nimSum3 1 2 3 := by decide
theorem nim_move_winning_to_losing : nimSum3 1 2 (Nat.xor 1 2) = 0 := by decide

def nimStratum : VerifiedStratum where
  name := "NimLosingZeroXor"
  α := Nat
  op := id
  inv := fun c => nimSum3 1 2 c = 0
  preserves := fun _ hc => hc
  negWitness := 4
  negBreaks := by decide

end MinedFam128
