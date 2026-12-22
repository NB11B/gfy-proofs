import DTBRCore
import MinedFam71
import MinedFam72
import MinedFam73
import MinedFam74
import MinedFam75
import MinedFam76
import MinedFam77
import MinedFam78
import MinedFam79
import MinedFam80

namespace Round10StrataCapstone
open DTBRCore

def round10Strata : List VerifiedStratum :=
  [ MinedFam71.octonionStratum
  , MinedFam72.bezoutStratum
  , MinedFam73.mat3Stratum
  , MinedFam74.finiteDiffStratum
  , MinedFam75.polyEvalStratum
  , MinedFam76.binomRowStratum
  , MinedFam77.cfStratum
  , MinedFam78.quadFormStratum
  , MinedFam79.xorAffineStratum
  , MinedFam80.spineBridgeR10Stratum
  ]

theorem round10_strata_count : round10Strata.length = 10 := rfl

theorem round10_all_neg_break :
    ¬ MinedFam71.octonionStratum.inv MinedFam71.octonionStratum.negWitness ∧
    ¬ MinedFam72.bezoutStratum.inv MinedFam72.bezoutStratum.negWitness ∧
    ¬ MinedFam73.mat3Stratum.inv MinedFam73.mat3Stratum.negWitness ∧
    ¬ MinedFam74.finiteDiffStratum.inv MinedFam74.finiteDiffStratum.negWitness ∧
    ¬ MinedFam75.polyEvalStratum.inv MinedFam75.polyEvalStratum.negWitness ∧
    ¬ MinedFam76.binomRowStratum.inv MinedFam76.binomRowStratum.negWitness ∧
    ¬ MinedFam77.cfStratum.inv MinedFam77.cfStratum.negWitness ∧
    ¬ MinedFam78.quadFormStratum.inv MinedFam78.quadFormStratum.negWitness ∧
    ¬ MinedFam79.xorAffineStratum.inv MinedFam79.xorAffineStratum.negWitness ∧
    ¬ MinedFam80.spineBridgeR10Stratum.inv MinedFam80.spineBridgeR10Stratum.negWitness :=
  ⟨ MinedFam71.octonionStratum.negBreaks
  , MinedFam72.bezoutStratum.negBreaks
  , MinedFam73.mat3Stratum.negBreaks
  , MinedFam74.finiteDiffStratum.negBreaks
  , MinedFam75.polyEvalStratum.negBreaks
  , MinedFam76.binomRowStratum.negBreaks
  , MinedFam77.cfStratum.negBreaks
  , MinedFam78.quadFormStratum.negBreaks
  , MinedFam79.xorAffineStratum.negBreaks
  , MinedFam80.spineBridgeR10Stratum.negBreaks
  ⟩

theorem round10_strata_master :
    round10Strata.length = 10 ∧
    (MinedFam71.oMul (MinedFam71.oMul MinedFam71.e1 MinedFam71.e2) MinedFam71.e4 ≠
     MinedFam71.oMul MinedFam71.e1 (MinedFam71.oMul MinedFam71.e2 MinedFam71.e4)) ∧
    (∀ m : MinedFam73.M3, MinedFam73.det3 (MinedFam73.transpose3 m) = MinedFam73.det3 m) ∧
    (∀ as : List Int, MinedFam7LinearAlgebra.det2 (MinedFam77.cfProd as) = (-1 : Int) ^ as.length) ∧
    (∀ m : MinedFam7LinearAlgebra.M2, ∀ q : MinedFam78.QForm,
      MinedFam7LinearAlgebra.det2 m = 1 → MinedFam78.disc (MinedFam78.actQF m q) = MinedFam78.disc q) ∧
    (∀ k x : Nat, Nat.xor k (Nat.xor k x) = x) :=
  ⟨ rfl
  , MinedFam71.o_non_assoc_witness
  , MinedFam73.det3_transpose
  , MinedFam77.cfProd_det
  , MinedFam78.disc_sl2z_invariant
  , MinedFam79.xor_invol
  ⟩

end Round10StrataCapstone
