import DTBRCore
import Stage3SuperCapstone13
import Stage3WLDualityFlowBridge
import Stage3WLAltZeroSumBridge

namespace Stage3SuperCapstone15
open DTBRCore

def stage3AllStrata15 : List VerifiedStratum :=
  Stage3SuperCapstone13.stage3AllStrata13 ++
  [Stage3WLDualityFlowBridge.wlDualityFlowStratum, Stage3WLAltZeroSumBridge.altZeroSumStratum]

theorem stage3_all_15_strata_count : stage3AllStrata15.length = 15 := rfl

theorem stage3_super_capstone_15_master
    (s : Int × Int × Int) (w : DTBR4)
    (k a b : Nat)
    (x y z : MSC17_LieJacobi2x2.M2) (ma mb mc md : Int) (u v : Int × Int)
    (e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31 : Int)
    (muA muB muInter : Int) (hInter : 0 ≤ muInter)
    (ev ee ef hx hy hz : Int) :
    stage3AllStrata15.length = 15 ∧
    Stage3FunctorialBridge.maxwellChain.d s = (0, 0, 0) ∧
    Stage3WLDualityFlowBridge.kirchhoffBalance 3 7 11 ≠ (0, 0, 0) ∧
    Stage3WLAltZeroSumBridge.exactZeroTriple
      (Stage3WLAltZeroSumBridge.eulerDelta ev ee ef,
       Stage3WLAltZeroSumBridge.centeredTotal x1 x2 x3,
       Stage3WLAltZeroSumBridge.maxwellDivCurl hx hy hz) := by
  have h13 := Stage3SuperCapstone13.stage3_super_capstone_master s w k a b x y z ma mb mc md u v e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31
  have hwl1 := Stage3WLDualityFlowBridge.stage3_wl_duality_flow_master muA muB muInter hInter f12 f23 f31 1
  have hwl2 := Stage3WLAltZeroSumBridge.stage3_wl_alt_zero_sum_master ev ee ef x1 x2 x3 hx hy hz
  exact ⟨stage3_all_15_strata_count, h13.2.1, hwl1.2.2, hwl2.1⟩

end Stage3SuperCapstone15
