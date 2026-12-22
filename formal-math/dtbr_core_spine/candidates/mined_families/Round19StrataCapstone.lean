import DTBRCore
import MinedFam161
import MinedFam162
import MinedFam163
import MinedFam164
import MinedFam165
import MinedFam166
import MinedFam167
import MinedFam168
import MinedFam169
import MinedFam170

namespace Round19StrataCapstone
open DTBRCore

def round19Strata : List VerifiedStratum :=
  [ MinedFam161.sStratum,
    MinedFam162.sStratum,
    MinedFam163.sStratum,
    MinedFam164.sStratum,
    MinedFam165.sStratum,
    MinedFam166.sStratum,
    MinedFam167.sStratum,
    MinedFam168.sStratum,
    MinedFam169.sStratum,
    MinedFam170.sStratum
  ]

theorem round19_strata_count : round19Strata.length = 10 := rfl

end Round19StrataCapstone
