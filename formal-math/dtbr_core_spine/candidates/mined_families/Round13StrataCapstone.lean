import DTBRCore
import MinedFam101
import MinedFam102
import MinedFam103
import MinedFam104
import MinedFam105
import MinedFam106
import MinedFam107
import MinedFam108
import MinedFam109
import MinedFam110

namespace Round13StrataCapstone
open DTBRCore

def round13Strata : List VerifiedStratum :=
  [ MinedFam101.vandStratum
  , MinedFam102.hockeyStratum
  , MinedFam103.catalanStratum
  , MinedFam104.stirlingStratum
  , MinedFam105.hammingDistStratum
  , MinedFam106.hamming74Stratum
  , MinedFam107.crc4Stratum
  , MinedFam108.lfsrStratum
  , MinedFam109.fstMod3Stratum
  , MinedFam110.derangStratum
  ]

theorem round13_strata_count : round13Strata.length = 10 := rfl

end Round13StrataCapstone
