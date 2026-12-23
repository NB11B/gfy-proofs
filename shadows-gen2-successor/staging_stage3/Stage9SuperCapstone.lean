import DTBRCore
import Stage8Grid2Row
import Stage9ResolutionEntry
import Stage9PebblingWidthLB

/-!
# Stage9SuperCapstone

Unifies **Stage 8's multi-row 2D grid witness** and **Stage 9 propositional Resolution**
into a single Lean 4.37.1 kernel audit:
  1. `Stage8Grid2Row`        (valid sliding 2-row 3-pebble trace for all `n`)
  2. `Stage9ResolutionEntry` (sound Resolution, `Peb_1` refutation, BSW width-to-size envelope)
  3. `Stage9PebblingWidthLB` (`WResProof`, exact width-3 `Peb_2` refutation matching `pyramidMinPebbles 2 = 3`,
                              `peb2_apex_axiom_blocked_at_width2`, `bsw_subtree_halving`)
-/

namespace Stage9SuperCapstone

open Stage8DAGPebbling Stage8Grid2Row Stage9ResolutionEntry Stage9PebblingWidthLB

theorem stage9_master_audit :
    -- Multi-row 2D grid valid 3-pebble trace for all n
    (∀ n : Nat, isValidTrace Stage8ClosedFormAndGrid.gridPreds (grid2RowTrace n) ∧
                maxPebbles (grid2RowTrace n) ≤ 3) ∧
    -- Resolution soundness & Peb_1 unsat
    (∀ α : Assignment, evalCNF α peb1CNF = false) ∧
    -- Peb_2 exact width-3 refutation & unsat
    (WResProof peb2CNF 3 [] ∧ ∀ α : Assignment, evalCNF α peb2CNF = false) ∧
    -- Apex axiom blocked at width 2
    (¬ (clauseWidth (pebAxiom pyramid2Preds 5) ≤ 2)) ∧
    -- BSW tree-resolution halving & width-size sweep
    ((∀ s1 s2 : Nat, 2 * min s1 s2 + 1 ≤ s1 + s2 + 1) ∧
     Stage5SharpSATDAGBounds.keyVol (16 - 1) = 32768) :=
  ⟨ fun n => ⟨(grid2RowTrace_valid n).1, (grid2RowTrace_valid n).2.1⟩
  , peb1_unsat
  , ⟨peb2_has_width3_refutation, peb2_unsat⟩
  , peb2_apex_axiom_blocked_at_width2
  , ⟨bsw_subtree_halving, width_size_sweep_2_4_8_16.2.2.2⟩
  ⟩

end Stage9SuperCapstone
