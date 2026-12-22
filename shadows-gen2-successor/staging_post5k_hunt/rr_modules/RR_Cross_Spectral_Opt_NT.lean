import DTBRCore
import RR_LA_QuadFormInequalities
import RR_An_PrimalDualGapNonneg
import RR_NT_ModCarryOdometer
namespace RR_Cross_Spectral_Opt_NT

theorem cross_spectral_opt_odometer
    (a b c d : Int)
    (plan : List (Int × Int × Nat)) (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1)
    (n base : Nat) (hbase : 0 < base) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∧
    0 ≤ RR_An_PrimalDualGapNonneg.gapSum plan ∧
    (n + 2 * base) / base = n / base + 2 :=
  ⟨ RR_LA_QuadFormInequalities.lagrange_identity_2d a b c d
  , RR_An_PrimalDualGapNonneg.gapSum_nonneg plan hfeas
  , RR_NT_ModCarryOdometer.carry_shift_two_base n base hbase
  ⟩

end RR_Cross_Spectral_Opt_NT
