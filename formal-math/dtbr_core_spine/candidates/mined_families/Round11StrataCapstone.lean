import DTBRCore
import MinedFam81
import MinedFam82
import MinedFam83
import MinedFam84
import MinedFam85
import MinedFam86
import MinedFam87
import MinedFam88
import MinedFam89
import MinedFam90

namespace Round11StrataCapstone
open DTBRCore

def round11Strata : List VerifiedStratum :=
  [ MinedFam81.sedenionStratum
  , MinedFam82.laplacianStratum
  , MinedFam83.baryStratum
  , MinedFam84.fltStratum
  , MinedFam85.convexStratum
  , MinedFam86.vietaStratum
  , MinedFam87.manhattanStratum
  , MinedFam88.crtConstructStratum
  , MinedFam89.parityDfaStratum
  , MinedFam90.bridgeR11Stratum
  ]

theorem round11_strata_count : round11Strata.length = 10 := rfl

theorem round11_all_neg_break :
    ∀ s ∈ round11Strata, ¬ s.inv s.negWitness := by
  intro s _
  exact s.negBreaks

theorem round11_strata_master :
    round11Strata.length = 10 ∧
    (MinedFam81.sMul MinedFam81.zdA MinedFam81.zdB = MinedFam81.sZero) ∧
    (∀ x0 x1 x2 x3 : Int, 0 ≤ MinedFam82.lapK4 x0 x1 x2 x3) ∧
    (∀ p : Int, ∀ w : DTBR4, MinedFam83.omega4 (MinedFam83.mix01 p w) = p * MinedFam83.omega4 w) ∧
    (∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)) ∧
    (∀ x y z : DTBR4, MinedFam87.l1 x z ≤ MinedFam87.l1 x y + MinedFam87.l1 y z) :=
  ⟨ rfl
  , MinedFam81.s_zero_divisor_witness
  , MinedFam82.lapK4_psd
  , MinedFam83.mix01_mass_scale
  , MinedFam85.cauchy_schwarz_2
  , MinedFam87.l1_triangle
  ⟩

end Round11StrataCapstone
