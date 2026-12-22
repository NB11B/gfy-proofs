import DTBRCore
import MinedFam51GaussianUniversal
namespace MinedFam61GaussianStratum
open DTBRCore MinedFam51GaussianUniversal

def gaussMonoid : MonoidInvariant where
  α := Gauss
  mul := gMul
  one := gOne
  norm := gNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact g_norm_mul _ _ _ _

def gaussStratum : VerifiedStratum where
  name := "GaussianUnitNorm"
  α := Gauss
  op := gMul ⟨0, 1⟩
  inv := fun x => gNorm x = 1
  preserves := fun x hx => by
    have h := gaussMonoid.unit_preserves_norm ⟨0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 0⟩
  negBreaks := by decide

theorem gauss_unit_iter_preserves_norm (u x : Gauss) (hu : gNorm u = 1) (k : Nat) :
    gNorm (Iter (gMul u) k x) = gNorm x :=
  MonoidInvariant.iter_unit_preserves_norm gaussMonoid u x hu k

theorem gauss_stratum_rot_preserves (x : Gauss) (hx : gNorm x = 1) :
    gNorm (gMul ⟨0, 1⟩ x) = 1 :=
  gaussStratum.preserves x hx

theorem gauss_neg_witness_breaks : ¬ (gNorm ⟨2, 0⟩ = 1) :=
  gaussStratum.negBreaks

theorem gauss_bad_mul_refuted :
    ¬ (gNorm ⟨1 * 1 + 1 * 1, 1 * 1 + 1 * 1⟩ = gNorm ⟨1, 1⟩ * gNorm ⟨1, 1⟩) := by
  decide

end MinedFam61GaussianStratum
