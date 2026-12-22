import DTBRCore
import MinedFam53QuaternionUniversal
namespace MinedFam63QuaternionStratum
open DTBRCore MinedFam53QuaternionUniversal

def quatMonoid : MonoidInvariant where
  α := DTBR4
  mul := qMul
  one := qOne
  norm := qNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact q_norm_mul _ _ _ _ _ _ _ _

def quatStratum : VerifiedStratum where
  name := "QuaternionDTBR4UnitNorm"
  α := DTBR4
  op := qMul ⟨0, 1, 0, 0⟩
  inv := fun x => qNorm x = 1
  preserves := fun x hx => by
    have h := quatMonoid.unit_preserves_norm ⟨0, 1, 0, 0⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨1, 1, 1, 1⟩
  negBreaks := by decide

theorem quat_unit_iter_preserves_norm (u x : DTBR4) (hu : qNorm u = 1) (k : Nat) :
    qNorm (Iter (qMul u) k x) = qNorm x :=
  MonoidInvariant.iter_unit_preserves_norm quatMonoid u x hu k

theorem quat_stratum_i_preserves (x : DTBR4) (hx : qNorm x = 1) :
    qNorm (qMul ⟨0, 1, 0, 0⟩ x) = 1 :=
  quatStratum.preserves x hx

theorem quat_neg_witness_breaks : ¬ (qNorm ⟨1, 1, 1, 1⟩ = 1) :=
  quatStratum.negBreaks

theorem quat_noncomm_refuted :
    qMul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ≠ qMul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by
  decide

end MinedFam63QuaternionStratum
