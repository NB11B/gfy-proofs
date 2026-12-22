import DTBRCore
import MinedFam141
import MinedFam142
import MinedFam143
import MinedFam144
import MinedFam145
import MinedFam146
import MinedFam147
import MinedFam148
import MinedFam149
import MinedFam150

namespace Round17StrataCapstone
open DTBRCore

def round17Strata : List VerifiedStratum :=
  [ MinedFam141.sStratum,
    MinedFam142.sStratum,
    MinedFam143.sStratum,
    MinedFam144.sStratum,
    MinedFam145.sStratum,
    MinedFam146.sStratum,
    MinedFam147.sStratum,
    MinedFam148.sStratum,
    MinedFam149.sStratum,
    MinedFam150.sStratum
  ]

theorem round17_strata_count : round17Strata.length = 10 := rfl

end Round17StrataCapstone
