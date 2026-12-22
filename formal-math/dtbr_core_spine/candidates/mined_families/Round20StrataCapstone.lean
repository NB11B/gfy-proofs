import DTBRCore
import MinedFam171
import MinedFam172
import MinedFam173
import MinedFam174
import MinedFam175
import MinedFam176
import MinedFam177
import MinedFam178
import MinedFam179
import MinedFam180

namespace Round20StrataCapstone
open DTBRCore

def round20Strata : List VerifiedStratum :=
  [ MinedFam171.sStratum,
    MinedFam172.sStratum,
    MinedFam173.sStratum,
    MinedFam174.sStratum,
    MinedFam175.sStratum,
    MinedFam176.sStratum,
    MinedFam177.sStratum,
    MinedFam178.sStratum,
    MinedFam179.sStratum,
    MinedFam180.sStratum
  ]

theorem round20_strata_count : round20Strata.length = 10 := rfl

end Round20StrataCapstone
