import DTBRCore
import GrandApexCapstone4
import Stage8SuperCapstone3

/-!
# GrandApexCapstone5

Manifest-safe root-to-apex Lean 4.37.1 kernel audit unifying **Stages 1–8**
including exact Bennett `3^k` step count and reversible height-`h` pyramid
tradeoffs (leaving `GrandApexCapstone`–`GrandApexCapstone4` and
`Stage8SuperCapstone`–`Stage8SuperCapstone2` verbatim).
-/

namespace GrandApexCapstone5

open GrandApexCapstone4 Stage8SuperCapstone3

theorem grand_apex_5_master_audit :
    -- Stages 1..7 apex
    (SuperGrandCapstone203.grandAllStrata203.length = 203 ∧
     MSC60SuperCapstone.msc60ModuleCount = 60 ∧
     Stage4FullSpineBasis.fullSpineBasisReps.length = 70) ∧
    -- Stage 8 exact Bennett line step count (k = 16 -> 43046721) & reversible pyramid (h = 16 -> S=33, T=5726623061)
    (Stage8ReversibleExactAndPyramidSep.countRealSteps (Stage8ReversiblePebbling.bennettLineTrace [0] 0 16) = 43046721 ∧
     Stage8PyramidBounds.pyramidMinPebbles 16 = 17 ∧
     Stage8ReversibleExactAndPyramidSep.revPyrSpace 16 = 33 ∧
     Stage8ReversibleExactAndPyramidSep.revPyrSteps 16 = 5726623061) :=
  ⟨ grand_apex_4_master_audit.1
  , ⟨ Stage8ReversibleExactAndPyramidSep.bennett_realSteps_sweep_2_4_8_16.2.2.2
    , stage8_master_audit_3.2.2.2.1
    , stage8_master_audit_3.2.2.2.2.1
    , stage8_master_audit_3.2.2.2.2.2
    ⟩
  ⟩

end GrandApexCapstone5
