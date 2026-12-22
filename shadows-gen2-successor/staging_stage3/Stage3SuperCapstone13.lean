import DTBRCore
import Stage3FunctorialBridge
import Stage3OrderContinuityBridge
import Stage3LinLieOperatorBridge
import Stage3ZeroSumBridge
import Stage3ConservationFoldBridge

namespace Stage3SuperCapstone13
open DTBRCore

def stage3AllStrata13 : List VerifiedStratum :=
  Stage3FunctorialBridge.stage3Strata5 ++
  Stage3OrderContinuityBridge.orderContStrata3 ++
  Stage3LinLieOperatorBridge.linLieStrata2 ++
  [Stage3ZeroSumBridge.zeroSumStratum] ++
  Stage3ConservationFoldBridge.conservationStrata2

theorem stage3_all_13_strata_count : stage3AllStrata13.length = 13 := rfl

theorem stage3_super_capstone_master
    (s : Int × Int × Int) (w : DTBR4)
    (k a b : Nat)
    (x y z : MSC17_LieJacobi2x2.M2) (ma mb mc md : Int) (u v : Int × Int)
    (e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31 : Int) :
    stage3AllStrata13.length = 13 ∧
    Stage3FunctorialBridge.maxwellChain.d s = (0, 0, 0) ∧
    Stage3OrderContinuityBridge.keySpacePow (k + 1) = Stage3OrderContinuityBridge.doubleMap (Stage3OrderContinuityBridge.keySpacePow k) ∧
    (Stage3OrderContinuityBridge.doubleMap a ≤ b ↔ a ≤ Stage3OrderContinuityBridge.halveMap b) ∧
    MSC17_LieJacobi2x2.lieB Stage3LinLieOperatorBridge.matE11 Stage3LinLieOperatorBridge.matE12 ≠ ⟨0, 0, 0, 0⟩ ∧
    Stage3ZeroSumBridge.zeroSum3 (Stage3ZeroSumBridge.kirchhoffVec f12 f23 f31) ∧
    Stage3ConservationFoldBridge.conservationStrata2.length = 2 := by
  have h1 := Stage3FunctorialBridge.stage3_functorial_bridge_master s w
  have h2 := Stage3OrderContinuityBridge.stage3_order_continuity_master k a b
  have h3 := Stage3LinLieOperatorBridge.stage3_lin_lie_operator_master x y z ma mb mc md u v
  have h4 := Stage3ZeroSumBridge.stage3_zero_sum_master e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31
  exact ⟨ stage3_all_13_strata_count
        , h1.2.1
        , h2.2.2.2
        , h2.2.2.1
        , h3.2.1
        , h4.2.2.1
        , Stage3ConservationFoldBridge.conservation_strata_count
        ⟩

end Stage3SuperCapstone13
