import DTBRCore
import Stage8SuperCapstone3
import Stage8ClosedFormAndGrid

/-!
# Stage8SuperCapstone4

Manifest-safe unification of all **6 Stage 8 DAG pebbling modules**
(leaving `Stage8SuperCapstone`–`Stage8SuperCapstone3` verbatim):
  - Prior 5 modules via `Stage8SuperCapstone3`
  - `Stage8ClosedFormAndGrid` (closed form `3 * revPyrSteps h + 1 = 4^(h+1)`,
    atomic 1-pebble reversible pyramid separation `h = 1 → ≥ 3 > 2`,
    and 2D grid DAG pebbling across `n ∈ {2, 4, 8, 16}`)
-/

namespace Stage8SuperCapstone4

open Stage8DAGPebbling Stage8PyramidBounds Stage8PyramidTightness
open Stage8ReversibleExactAndPyramidSep Stage8ClosedFormAndGrid

theorem stage8_master_audit_4 :
    -- Exact closed form for revPyrSteps (all h)
    (∀ h : Nat, 3 * revPyrSteps h + 1 = 4 ^ (h + 1)) ∧
    -- Atomic 1-pebble reversible separation at h = 1 (> standard pyramidMinPebbles 1 = 2)
    (∀ cur : List Nat, validStep pyrPreds cur (pyrEnc 1 0 :: cur) →
      pyrEnc 1 0 ∉ cur → pyramidMinPebbles 1 < (pyrEnc 1 0 :: cur).length) ∧
    -- 2D grid row-0 valid 2-pebble trace for all n
    (∀ n : Nat, isValidTrace gridPreds (gridRow0Trace n) ∧ maxPebbles (gridRow0Trace n) ≤ 2) ∧
    -- 2D grid diagonal-cut vs row-by-row envelope (n = 16 -> cut 16, upper 17, keyVol 131072)
    (gridDiagCut 16 16 = 16 ∧ gridUpperSpace 16 16 = 17 ∧
     Stage5SharpSATDAGBounds.keyVol (gridUpperSpace 16 16) = 131072) :=
  ⟨ revPyrSteps_closed_form
  , atomic_h1_strictly_exceeds_std
  , fun n => ⟨(gridRow0Trace_valid n).1, (gridRow0Trace_valid n).2.1⟩
  , grid_sweep_2_4_8_16.2.2.2
  ⟩

end Stage8SuperCapstone4
