import DTBRCore
import MinedFam121
import MinedFam122
import MinedFam123
import MinedFam124
import MinedFam125
import MinedFam126
import MinedFam127
import MinedFam128
import MinedFam129
import MinedFam130

namespace Round15StrataCapstone
open DTBRCore

def round15Strata : List VerifiedStratum :=
  [ MinedFam121.sbpStratum
  , MinedFam122.green2dStratum
  , MinedFam123.ktStratum
  , MinedFam124.galoisStratum
  , MinedFam125.maxflowStratum
  , MinedFam126.bfStratum
  , MinedFam127.minimaxStratum
  , MinedFam128.nimStratum
  , MinedFam129.phpStratum
  , MinedFam130.ramseyStratum
  ]

theorem round15_strata_count : round15Strata.length = 10 := rfl

end Round15StrataCapstone
