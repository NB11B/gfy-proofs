import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam54SL2ZCayleyUniversal
namespace MinedFam64SL2ZStratum
open DTBRCore MinedFam7LinearAlgebra MinedFam54SL2ZCayleyUniversal

def sl2zMonoid : MonoidInvariant where
  α := M2
  mul := mul2
  one := mOne
  norm := det2
  norm_one := by decide
  norm_mul := m2_det_mul

def sl2zStratum : VerifiedStratum where
  name := "SL2ZUnitDet"
  α := M2
  op := mul2 ⟨1, 1, 0, 1⟩
  inv := fun x => det2 x = 1
  preserves := fun x hx => by
    have h := sl2zMonoid.unit_preserves_norm ⟨1, 1, 0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

theorem sl2z_unit_iter_preserves_det (u x : M2) (hu : det2 u = 1) (k : Nat) :
    det2 (Iter (mul2 u) k x) = det2 x :=
  MonoidInvariant.iter_unit_preserves_norm sl2zMonoid u x hu k

theorem sl2z_stratum_shear_preserves (x : M2) (hx : det2 x = 1) :
    det2 (mul2 ⟨1, 1, 0, 1⟩ x) = 1 :=
  sl2zStratum.preserves x hx

theorem sl2z_neg_witness_breaks : ¬ (det2 ⟨2, 0, 0, 1⟩ = 1) :=
  sl2zStratum.negBreaks

theorem sl2z_ch_zero_universal (a b c d : Int) :
    chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ :=
  m2_cayley_hamilton a b c d

end MinedFam64SL2ZStratum
