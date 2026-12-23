import DTBRCore
import MinedFam143
import MSC39_FibCassini

namespace Stage3FibCassiniBridge
open DTBRCore

-- Non-base step evaluation at n=2 and n=3 (alternating +1 and -1 Cassini parity!)
theorem fib_cassini_nondeg_n2_n3 :
    (MSC39_FibCassini.fibPair 2).2 * (MSC39_FibCassini.fibPair 2).2 -
      (MSC39_FibCassini.fibPair 2).1 * ((MSC39_FibCassini.fibPair 2).1 + (MSC39_FibCassini.fibPair 2).2) = 1 ∧
    (MSC39_FibCassini.fibPair 3).2 * (MSC39_FibCassini.fibPair 3).2 -
      (MSC39_FibCassini.fibPair 3).1 * ((MSC39_FibCassini.fibPair 3).1 + (MSC39_FibCassini.fibPair 3).2) = -1 ∧
    MinedFam143.specTrace = 20 := by
  exact ⟨by decide, by decide, MinedFam143.t1_trace_eq⟩

-- Universal parity bridge tying MinedFam143 quadratic shift invariance to Cassini alternation
theorem bridge_wl10_minedfam143_msc39 (n : Nat) (x y s : Int) :
    ((MSC39_FibCassini.fibPair n).2 * (MSC39_FibCassini.fibPair n).2 -
      (MSC39_FibCassini.fibPair n).1 * ((MSC39_FibCassini.fibPair n).1 + (MSC39_FibCassini.fibPair n).2) =
      if n % 2 = 0 then 1 else -1) ∧
    0 ≤ MinedFam143.specQuad x y ∧
    MinedFam143.specQuad (x + s) (y + s) = MinedFam143.specQuad x y :=
  ⟨ MSC39_FibCassini.dtbr_root_to_msc39_fibonacci_cassini_identity n
  , MinedFam143.t3_quad_psd x y
  , MinedFam143.t5_shift_inv s x y
  ⟩

-- Typed DTBRCore.VerifiedStratum: shift by 3 preserves strictly positive MinedFam143 energy
def fibCassiniStratum : VerifiedStratum where
  name := "WL_10_MinedFam143_MSC39_FibCassini"
  α := Int × Int
  op := fun p => (p.1 + 3, p.2 + 3)
  inv := fun p => 1 ≤ MinedFam143.specQuad p.1 p.2
  preserves := fun (x, y) h => by
    have hs := MinedFam143.t5_shift_inv 3 x y
    rw [hs]; exact h
  negWitness := (2, 2)
  negBreaks := by decide

theorem stage3_fib_cassini_master (n : Nat) (x y s : Int) :
    ((MSC39_FibCassini.fibPair n).2 * (MSC39_FibCassini.fibPair n).2 -
      (MSC39_FibCassini.fibPair n).1 * ((MSC39_FibCassini.fibPair n).1 + (MSC39_FibCassini.fibPair n).2) =
      if n % 2 = 0 then 1 else -1) ∧
    MinedFam143.specQuad (x + s) (y + s) = MinedFam143.specQuad x y ∧
    MinedFam143.specTrace = 20 :=
  ⟨MSC39_FibCassini.dtbr_root_to_msc39_fibonacci_cassini_identity n,
   MinedFam143.t5_shift_inv s x y,
   MinedFam143.t1_trace_eq⟩

end Stage3FibCassiniBridge
