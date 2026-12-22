import DTBRCore
import MinedFam53QuaternionUniversal
namespace MinedFam71
open DTBRCore MinedFam53QuaternionUniversal

structure DTBR8 where
  lo : DTBR4
  hi : DTBR4
  deriving DecidableEq

def oOne : DTBR8 := ⟨qOne, ⟨0, 0, 0, 0⟩⟩
def oConj (x : DTBR8) : DTBR8 := ⟨qConj x.lo, ⟨-x.hi.w0, -x.hi.w1, -x.hi.w2, -x.hi.w3⟩⟩
def oMul (x y : DTBR8) : DTBR8 :=
  let c1 := qMul x.lo y.lo
  let c2 := qMul (qConj y.hi) x.hi
  let d1 := qMul y.hi x.lo
  let d2 := qMul x.hi (qConj y.lo)
  ⟨⟨c1.w0 - c2.w0, c1.w1 - c2.w1, c1.w2 - c2.w2, c1.w3 - c2.w3⟩,
   qAdd d1 d2⟩
def oNorm (x : DTBR8) : Int := qNorm x.lo + qNorm x.hi

def e1 : DTBR8 := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
def e2 : DTBR8 := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
def e4 : DTBR8 := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

theorem o_mul_one (x : DTBR8) : oMul x oOne = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oMul oOne qMul qConj qAdd qOne
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem o_one_mul (x : DTBR8) : oMul oOne x = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oMul oOne qMul qConj qAdd qOne
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem o_conj_invol (x : DTBR8) : oConj (oConj x) = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oConj qConj
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨trivial, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

theorem o_norm_conj (x : DTBR8) : oNorm (oConj x) = oNorm x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oNorm oConj qNorm qConj; grind

theorem o_norm_one : oNorm oOne = 1 := by decide

theorem o_e1_norm : oNorm e1 = 1 := by decide

theorem o_e4_norm : oNorm e4 = 1 := by decide

theorem o_non_assoc_witness : oMul (oMul e1 e2) e4 ≠ oMul e1 (oMul e2 e4) := by decide

theorem o_embed_quat_mul (p q : DTBR4) :
    oMul ⟨p, ⟨0, 0, 0, 0⟩⟩ ⟨q, ⟨0, 0, 0, 0⟩⟩ = ⟨qMul p q, ⟨0, 0, 0, 0⟩⟩ := by
  cases p; cases q; unfold oMul qMul qConj qAdd
  simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

def octonionStratum : VerifiedStratum where
  name := "OctonionDTBR8ConjNorm"
  α := DTBR8
  op := oConj
  inv := fun x => oNorm x = 1
  preserves := fun x hx => by rw [o_norm_conj]; exact hx
  negWitness := ⟨⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  negBreaks := by decide

end MinedFam71
