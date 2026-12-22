import DTBRCore
import MinedFam131
import MinedFam132
import MinedFam133
import MinedFam134
import MinedFam135
import MinedFam136
import MinedFam137
import MinedFam138
import MinedFam139
import MinedFam140

namespace Round16StrataCapstone
open DTBRCore

def round16Strata : List VerifiedStratum :=
  [ MinedFam131.c3ActionStratum,
    MinedFam132.c4Stratum,
    MinedFam133.c5Stratum,
    MinedFam134.c6Stratum,
    MinedFam135.c7Stratum,
    MinedFam136.c8Stratum,
    MinedFam137.v4Stratum,
    MinedFam138.s3Stratum,
    MinedFam139.d4Stratum,
    MinedFam140.c12Stratum
  ]

theorem round16_strata_count : round16Strata.length = 10 := rfl

end Round16StrataCapstone
