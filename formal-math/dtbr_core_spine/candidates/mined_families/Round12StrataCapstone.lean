import DTBRCore
import MinedFam91
import MinedFam92
import MinedFam93
import MinedFam94
import MinedFam95
import MinedFam96
import MinedFam97
import MinedFam98
import MinedFam99
import MinedFam100

namespace Round12StrataCapstone
open DTBRCore

def round12Strata : List VerifiedStratum :=
  [ MinedFam91.det3ShearStratum
  , MinedFam92.adj3Stratum
  , MinedFam93.ch3Stratum
  , MinedFam94.lagrangeStratum
  , MinedFam95.pickStratum
  , MinedFam96.lattice2dStratum
  , MinedFam97.gsStratum
  , MinedFam98.hadamardStratum
  , MinedFam99.nttStratum
  , MinedFam100.circulantStratum
  ]

theorem round12_strata_count : round12Strata.length = 10 := rfl

theorem round12_all_neg_break : ∀ s ∈ round12Strata, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

end Round12StrataCapstone
