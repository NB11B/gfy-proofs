import DTBRCore
namespace MinedFam169
open DTBRCore
def parityBit (x : Nat) : Nat :=
  ((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) % 2
def rmEnc (a b : Bool) : Bool × Bool × Bool × Bool := (a, xor a b, a, xor a b)
def rmSyn (c : Bool × Bool × Bool × Bool) : Bool × Bool :=
  (xor c.1 c.2.2.1, xor c.2.1 c.2.2.2)
theorem t1_rm_valid_00 : rmSyn (rmEnc false false) = (false, false) := rfl
theorem t2_rm_valid_01 : rmSyn (rmEnc false true) = (false, false) := rfl
theorem t3_rm_valid_10 : rmSyn (rmEnc true false) = (false, false) := rfl
theorem t4_rm_valid_11 : rmSyn (rmEnc true true) = (false, false) := rfl
theorem t5_rm_all_valid : ∀ a b : Bool, rmSyn (rmEnc a b) = (false, false) := by decide
theorem t6_rm_flip1_detected : rmSyn (true, false, false, false) ≠ (false, false) := by decide
theorem t7_rm_flip2_detected : rmSyn (false, true, false, false) ≠ (false, false) := by decide
theorem t8_parity_bound (x : Nat) : parityBit x < 2 := Nat.mod_lt _ (by decide)
theorem t9_xor_mask_self : Nat.xor 3 3 = 0 := by decide
def sStratum : VerifiedStratum where
  name := "MinedFam169_RMSyndromeZero"
  α := Bool × Bool × Bool × Bool
  op := id
  inv := fun c => rmSyn c = (false, false)
  preserves := fun _ hc => hc
  negWitness := (true, false, false, false)
  negBreaks := by decide
end MinedFam169
