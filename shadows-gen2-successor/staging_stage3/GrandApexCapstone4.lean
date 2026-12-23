import DTBRCore
import GrandApexCapstone3
import Stage8SuperCapstone2

/-!
# GrandApexCapstone4

Manifest-safe root-to-apex Lean 4.37.1 kernel audit unifying **Stages 1–8**
including exact height-`h` pyramid tightness and reversible (Bennett) pebbling
(leaving `GrandApexCapstone`, `GrandApexCapstone2`, `GrandApexCapstone3`,
and `Stage8SuperCapstone` verbatim inside prior manifests).
-/

namespace GrandApexCapstone4

open GrandApexCapstone3 Stage8SuperCapstone2

theorem grand_apex_4_master_audit :
    -- Stages 1..7 apex
    (SuperGrandCapstone203.grandAllStrata203.length = 203 ∧
     MSC60SuperCapstone.msc60ModuleCount = 60 ∧
     Stage4FullSpineBasis.fullSpineBasisReps.length = 70) ∧
    -- Stage 8 exact pyramid tightness (h = 16 -> 17) & Bennett reversible (k = 16 -> 2^16 in 18 vs 65537)
    (Stage8DAGPebbling.maxPebbles (Stage8PyramidTightness.pyrTraceAt [] 16 0) = 17 ∧
     Stage8ReversiblePebbling.bennettLen 16 = 65536 ∧
     Stage8ReversiblePebbling.bennettTotalSpace 16 = 18 ∧
     Stage8ReversiblePebbling.bennettTotalSpace 16 < Stage8ReversiblePebbling.naiveRevSpace 16) :=
  ⟨ grand_apex_3_master_audit.1
  , ⟨ stage8_master_audit_2.2.2.1
    , Stage8ReversiblePebbling.bennett_sweep_2_4_8_16.2.2.2.1
    , Stage8ReversiblePebbling.bennett_sweep_2_4_8_16.2.2.2.2.1
    , stage8_master_audit_2.2.2.2.2 16 (by decide)
    ⟩
  ⟩

end GrandApexCapstone4
