import DTBRCore
import Stage9SuperCapstone
import Stage9AtseriasDalmauPeb2
import Stage9PigeonholeCNF

/-!
# Stage9SuperCapstone2

Manifest-safe unification of **Stage 9** (leaving `Stage9SuperCapstone.lean` verbatim):
  - `Stage9SuperCapstone`      (multi-row 2D grid, Resolution soundness, `Peb_1`, `Peb_2` width-3, BSW)
  - `Stage9AtseriasDalmauPeb2` (semantic `¬ WResProof peb2CNF 2 []`, exact `Peb_2` width `= 3`)
  - `Stage9PigeonholeCNF`      (`PHP_{2^k+1}^{2^k}` unsat via Stage 5 pigeonhole, `n ∈ {1, 2, 3, 4}`)
-/

namespace Stage9SuperCapstone2

open Stage9ResolutionEntry Stage9PebblingWidthLB Stage9AtseriasDalmauPeb2 Stage9PigeonholeCNF

theorem stage9_master_audit_2 :
    -- Exact semantic resolution width of Peb_2 = 3 (matching pyramidMinPebbles 2 = 3)
    (WResProof peb2CNF 3 [] ∧ ¬ WResProof peb2CNF 2 [] ∧
     Stage8PyramidBounds.pyramidMinPebbles 2 = 3) ∧
    -- PHP_{2^k+1}^{2^k} exact unsatisfiability via Stage 5 encoder_collision_of_gt_keyVol
    (∀ (k : Nat) (α : Assignment), evalCNF α (phpCNF (Stage5SharpSATDAGBounds.keyVol k)) = false) ∧
    -- PHP_{5}^{4} concrete clause count & pigeon width
    ((phpCNF 4).length = 45 ∧ clauseWidth (pigeonClause 4 0) = 4) :=
  ⟨ peb2_exact_resolution_width_3
  , php_pow2_unsat_via_stage5
  , php_sweep_1_2_3_4.2.2.2
  ⟩

end Stage9SuperCapstone2
