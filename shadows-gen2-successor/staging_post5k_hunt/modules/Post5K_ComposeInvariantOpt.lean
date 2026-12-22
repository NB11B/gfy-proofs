import DTBRCore
import Post5K_TropicalClosure
import Post5K_CyclicBurnside
import Post5K_SpectralRayleigh
import Post5K_OTWeakDualityList
import SuperStrataCapstone143
namespace Post5K_ComposeInvariantOpt
open DTBRCore

theorem compose_all_tier1_with_super143
    (edges : List (Nat × Nat × Int)) (d : Nat → Int) (x : Nat)
    (n g p : Nat) (hg0 : 0 < g) (hgn : g < n) (hp : p < n)
    (es : List (Int × Int))
    (plan : List (Int × Int × Nat)) (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1) :
    Post5K_TropicalClosure.relaxAll d edges x ≤ d x ∧
    Post5K_CyclicBurnside.rot n g p ≠ p ∧
    0 ≤ Post5K_SpectralRayleigh.lapForm es ∧
    Post5K_SpectralRayleigh.lapForm es ≤ Post5K_SpectralRayleigh.nodeEnergy2 es ∧
    Post5K_OTWeakDualityList.dualSum plan ≤ Post5K_OTWeakDualityList.primalCost plan ∧
    SuperStrataCapstone143.allStrata143.length = 143 :=
  ⟨ Post5K_TropicalClosure.relaxAll_noninc edges d x
  , Post5K_CyclicBurnside.rot_no_fix_of_pos_lt n g p hg0 hgn hp
  , Post5K_SpectralRayleigh.lapForm_psd es
  , Post5K_SpectralRayleigh.lapForm_rayleigh_ub es
  , Post5K_OTWeakDualityList.ot_weak_duality_list plan hfeas
  , SuperStrataCapstone143.all_143_strata_count
  ⟩

end Post5K_ComposeInvariantOpt
