import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam71
namespace MinedFam81
open DTBRCore MinedFam53QuaternionUniversal MinedFam71

structure DTBR16 where
  lo : DTBR8
  hi : DTBR8
  deriving DecidableEq

def sZero : DTBR16 := ⟨⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩
def sOne : DTBR16 := ⟨oOne, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩
def oAdd (x y : DTBR8) : DTBR8 := ⟨qAdd x.lo y.lo, qAdd x.hi y.hi⟩
def oSub (x y : DTBR8) : DTBR8 :=
  ⟨⟨x.lo.w0 - y.lo.w0, x.lo.w1 - y.lo.w1, x.lo.w2 - y.lo.w2, x.lo.w3 - y.lo.w3⟩,
   ⟨x.hi.w0 - y.hi.w0, x.hi.w1 - y.hi.w1, x.hi.w2 - y.hi.w2, x.hi.w3 - y.hi.w3⟩⟩
def sConj (x : DTBR16) : DTBR16 :=
  ⟨oConj x.lo,
   ⟨⟨-x.hi.lo.w0, -x.hi.lo.w1, -x.hi.lo.w2, -x.hi.lo.w3⟩,
    ⟨-x.hi.hi.w0, -x.hi.hi.w1, -x.hi.hi.w2, -x.hi.hi.w3⟩⟩⟩
def sMul (x y : DTBR16) : DTBR16 :=
  ⟨oSub (oMul x.lo y.lo) (oMul (oConj y.hi) x.hi),
   oAdd (oMul y.hi x.lo) (oMul x.hi (oConj y.lo))⟩
def sNorm (x : DTBR16) : Int := oNorm x.lo + oNorm x.hi

-- Classic sedenion zero-divisor pair: (e3 + e10) * (e6 - e15) = 0
def zdA : DTBR16 := ⟨⟨⟨0,0,0,1⟩, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,1,0⟩, ⟨0,0,0,0⟩⟩⟩
def zdB : DTBR16 := ⟨⟨⟨0,0,0,0⟩, ⟨0,0,1,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,-1⟩⟩⟩

theorem s_norm_one : sNorm sOne = 1 := by decide
theorem s_zdA_nonzero : zdA ≠ sZero := by decide
theorem s_zdB_nonzero : zdB ≠ sZero := by decide
theorem s_zdA_norm : sNorm zdA = 2 := by decide
theorem s_zdB_norm : sNorm zdB = 2 := by decide
theorem s_zero_divisor_witness : sMul zdA zdB = sZero := by decide
theorem s_norm_mult_fails : sNorm (sMul zdA zdB) ≠ sNorm zdA * sNorm zdB := by decide

theorem s_conj_invol (x : DTBR16) : sConj (sConj x) = x := by
  cases x with | mk lo hi =>
    cases lo with | mk l1 l2 =>
      cases hi with | mk h1 h2 =>
        cases l1; cases l2; cases h1; cases h2
        unfold sConj oConj qConj
        simp only [DTBR16.mk.injEq, DTBR8.mk.injEq, DTBR4.mk.injEq]
        refine ⟨⟨⟨trivial, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩,
                ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩⟩

theorem s_norm_conj (x : DTBR16) : sNorm (sConj x) = sNorm x := by
  cases x with | mk lo hi =>
    cases lo with | mk l1 l2 =>
      cases hi with | mk h1 h2 =>
        cases l1; cases l2; cases h1; cases h2
        unfold sNorm sConj oNorm oConj qNorm qConj; grind

def sedenionStratum : VerifiedStratum where
  name := "SedenionDTBR16ConjNorm"
  α := DTBR16
  op := sConj
  inv := fun x => sNorm x = 1
  preserves := fun x hx => by rw [s_norm_conj]; exact hx
  negWitness := zdA
  negBreaks := by decide

end MinedFam81
