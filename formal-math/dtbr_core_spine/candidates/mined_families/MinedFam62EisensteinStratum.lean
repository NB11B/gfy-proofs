import DTBRCore
import MinedFam52EisensteinUniversal
namespace MinedFam62EisensteinStratum
open DTBRCore MinedFam52EisensteinUniversal

def eisenMonoid : MonoidInvariant where
  α := Eisen
  mul := eMul
  one := eOne
  norm := eNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact e_norm_mul _ _ _ _

def eisenStratum : VerifiedStratum where
  name := "EisensteinUnitNorm"
  α := Eisen
  op := eMul ⟨0, 1⟩
  inv := fun x => eNorm x = 1
  preserves := fun x hx => by
    have h := eisenMonoid.unit_preserves_norm ⟨0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 1⟩
  negBreaks := by decide

theorem eisen_unit_iter_preserves_norm (u x : Eisen) (hu : eNorm u = 1) (k : Nat) :
    eNorm (Iter (eMul u) k x) = eNorm x :=
  MonoidInvariant.iter_unit_preserves_norm eisenMonoid u x hu k

theorem eisen_stratum_omega_preserves (x : Eisen) (hx : eNorm x = 1) :
    eNorm (eMul ⟨0, 1⟩ x) = 1 :=
  eisenStratum.preserves x hx

theorem eisen_neg_witness_breaks : ¬ (eNorm ⟨2, 1⟩ = 1) :=
  eisenStratum.negBreaks

theorem eisen_bad_cross_refuted :
    ¬ ((1 * 1 + 1 * 1 + 1 * 1 : Int) = eNorm ⟨1, 1⟩) := by
  decide

end MinedFam62EisensteinStratum
