import DTBRCore
import MinedFam151
import MinedFam152
import MinedFam153
import MinedFam154
import MinedFam155
import MinedFam156
import MinedFam157
import MinedFam158
import MinedFam159
import MinedFam160

namespace Round18StrataCapstone
open DTBRCore

def round18Strata : List VerifiedStratum :=
  [ MinedFam151.sStratum,
    MinedFam152.sStratum,
    MinedFam153.sStratum,
    MinedFam154.sStratum,
    MinedFam155.sStratum,
    MinedFam156.sStratum,
    MinedFam157.sStratum,
    MinedFam158.sStratum,
    MinedFam159.sStratum,
    MinedFam160.sStratum
  ]

theorem round18_strata_count : round18Strata.length = 10 := rfl

end Round18StrataCapstone
