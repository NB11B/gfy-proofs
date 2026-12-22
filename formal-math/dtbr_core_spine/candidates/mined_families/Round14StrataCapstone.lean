import DTBRCore
import MinedFam111
import MinedFam112
import MinedFam113
import MinedFam114
import MinedFam115
import MinedFam116
import MinedFam117
import MinedFam118
import MinedFam119
import MinedFam120

namespace Round14StrataCapstone
open DTBRCore

def round14Strata : List VerifiedStratum :=
  [ MinedFam111.polyRemStratum
  , MinedFam112.lagrangeInterpStratum
  , MinedFam113.resultantStratum
  , MinedFam114.dagShareStratum
  , MinedFam115.fracNormStratum
  , MinedFam116.hornerStratum
  , MinedFam117.karaStratum
  , MinedFam118.deMorganStratum
  , MinedFam119.tseitinStratum
  , MinedFam120.bitcostStratum
  ]

theorem round14_strata_count : round14Strata.length = 10 := rfl

end Round14StrataCapstone
