import DTBRCore
import MinedFam61GaussianStratum
import MinedFam62EisensteinStratum
import MinedFam63QuaternionStratum
import MinedFam64SL2ZStratum
import MinedFam65PolyPowerInduction
import MinedFam66FibMatrixPower
import MinedFam67PellRecurrence
import MinedFam68LucasPellBridge
import MinedFam69WeightedDAGBounds
import MinedFam70RNSCRTBounds

namespace Round9StrataCapstone
open DTBRCore

def round9Strata : List VerifiedStratum :=
  [ MinedFam61GaussianStratum.gaussStratum
  , MinedFam62EisensteinStratum.eisenStratum
  , MinedFam63QuaternionStratum.quatStratum
  , MinedFam64SL2ZStratum.sl2zStratum
  , MinedFam65PolyPowerInduction.polyPowerStratum
  , MinedFam66FibMatrixPower.fibMatStratum
  , MinedFam67PellRecurrence.pellStratum
  , MinedFam68LucasPellBridge.lucasPellStratum
  , MinedFam69WeightedDAGBounds.weightedDagBoundStratum
  , MinedFam70RNSCRTBounds.rnsCrtRangeStratum
  ]

theorem round9_strata_count : round9Strata.length = 10 := rfl

theorem round9_all_neg_break :
    (∀ x, MinedFam61GaussianStratum.gaussStratum.inv x → MinedFam61GaussianStratum.gaussStratum.inv (MinedFam61GaussianStratum.gaussStratum.op x)) ∧
    ¬ MinedFam61GaussianStratum.gaussStratum.inv MinedFam61GaussianStratum.gaussStratum.negWitness ∧
    ¬ MinedFam62EisensteinStratum.eisenStratum.inv MinedFam62EisensteinStratum.eisenStratum.negWitness ∧
    ¬ MinedFam63QuaternionStratum.quatStratum.inv MinedFam63QuaternionStratum.quatStratum.negWitness ∧
    ¬ MinedFam64SL2ZStratum.sl2zStratum.inv MinedFam64SL2ZStratum.sl2zStratum.negWitness ∧
    ¬ MinedFam65PolyPowerInduction.polyPowerStratum.inv MinedFam65PolyPowerInduction.polyPowerStratum.negWitness ∧
    ¬ MinedFam66FibMatrixPower.fibMatStratum.inv MinedFam66FibMatrixPower.fibMatStratum.negWitness ∧
    ¬ MinedFam67PellRecurrence.pellStratum.inv MinedFam67PellRecurrence.pellStratum.negWitness ∧
    ¬ MinedFam68LucasPellBridge.lucasPellStratum.inv MinedFam68LucasPellBridge.lucasPellStratum.negWitness ∧
    ¬ MinedFam69WeightedDAGBounds.weightedDagBoundStratum.inv MinedFam69WeightedDAGBounds.weightedDagBoundStratum.negWitness ∧
    ¬ MinedFam70RNSCRTBounds.rnsCrtRangeStratum.inv MinedFam70RNSCRTBounds.rnsCrtRangeStratum.negWitness :=
  ⟨ MinedFam61GaussianStratum.gaussStratum.preserves
  , MinedFam61GaussianStratum.gaussStratum.negBreaks
  , MinedFam62EisensteinStratum.eisenStratum.negBreaks
  , MinedFam63QuaternionStratum.quatStratum.negBreaks
  , MinedFam64SL2ZStratum.sl2zStratum.negBreaks
  , MinedFam65PolyPowerInduction.polyPowerStratum.negBreaks
  , MinedFam66FibMatrixPower.fibMatStratum.negBreaks
  , MinedFam67PellRecurrence.pellStratum.negBreaks
  , MinedFam68LucasPellBridge.lucasPellStratum.negBreaks
  , MinedFam69WeightedDAGBounds.weightedDagBoundStratum.negBreaks
  , MinedFam70RNSCRTBounds.rnsCrtRangeStratum.negBreaks
  ⟩

theorem round9_strata_master :
    round9Strata.length = 10 ∧
    (∀ u x : MinedFam51GaussianUniversal.Gauss, MinedFam51GaussianUniversal.gNorm u = 1 → ∀ k : Nat, MinedFam51GaussianUniversal.gNorm (Iter (MinedFam51GaussianUniversal.gMul u) k x) = MinedFam51GaussianUniversal.gNorm x) ∧
    (∀ n : Nat, MinedFam7LinearAlgebra.det2 (MinedFam66FibMatrixPower.fibMatPow n) = (-1 : Int) ^ n) ∧
    (∀ k : Nat, MinedFam67PellRecurrence.pellInv 2 (Iter (MinedFam67PellRecurrence.pellStep 2 3 2) k (1, 0))) ∧
    (∀ n w1 w2 b : Nat, w1 ≤ w2 → (n * 2 ^ w1 + 1) * b ≤ (n * 2 ^ w2 + 1) * b) :=
  ⟨ rfl
  , MinedFam61GaussianStratum.gauss_unit_iter_preserves_norm
  , MinedFam66FibMatrixPower.fibMatPow_det
  , MinedFam67PellRecurrence.pell2_iter_preserves
  , MinedFam69WeightedDAGBounds.bitceiling_mono_w
  ⟩

end Round9StrataCapstone
