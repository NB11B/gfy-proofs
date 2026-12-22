import DTBRCore
import Post5K_TropicalClosure
import Post5K_CyclicBurnside
import Post5K_SpectralRayleigh
import Post5K_OTWeakDualityList
namespace Post5K_BoundaryCounterexamples
open DTBRCore

theorem ot_infeasible_dual_breaks :
    ¬ (Post5K_OTWeakDualityList.dualSum [(5, 2, 1)] ≤ Post5K_OTWeakDualityList.primalCost [(5, 2, 1)]) := by
  decide

theorem lap_neg_weight_breaks :
    (-1 : Int) * ((1 - 0) * (1 - 0)) < 0 := by decide

theorem burnside_zero_rot_exists_fix (n : Nat) (hn : 0 < n) :
    ∃ x : Nat, x < n ∧ Post5K_CyclicBurnside.rot n 0 x = x :=
  ⟨0, hn, Post5K_CyclicBurnside.rot_id n 0 hn⟩

theorem bellman_ford_neg_3cycle_empty_potentials (d0 d1 d2 : Int)
    (e1 : d1 ≤ d0 - 1) (e2 : d2 ≤ d1 - 1) (e3 : d0 ≤ d2 - 1) : False := by omega

theorem ot_slack_strict_gap_witness :
    Post5K_OTWeakDualityList.dualSum [(1, 3, 2)] < Post5K_OTWeakDualityList.primalCost [(1, 3, 2)] := by
  decide

end Post5K_BoundaryCounterexamples
