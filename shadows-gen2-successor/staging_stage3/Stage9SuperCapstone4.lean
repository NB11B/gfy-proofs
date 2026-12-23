import DTBRCore
import Stage9SuperCapstone3
import Stage9ExactWidthClosure

/-!
# Stage9SuperCapstone4

Decisive closure of **Stage 9** (leaving `Stage9SuperCapstone`–`3` verbatim):
  - `Stage9SuperCapstone3`  (general `phpCNF n` unsat, width-`(n-1)` LB, `pebPyrCNF h` width-2 LB)
  - `Stage9ExactWidthClosure` (exact `PHP_2^3` width `= 2` vs `PHP_3^4 > 2`,
                             exact `pebPyrCNF h` width `= 3` for ALL `h ≥ 1`)
-/

namespace Stage9SuperCapstone4

open Stage9PebblingWidthLB Stage9PigeonholeCNF Stage9PHPGeneralAndPebPyr Stage9ExactWidthClosure

theorem stage9_master_audit_4 :
    -- Exact PHP_2^3 width = 2 vs PHP_3^4 > 2
    (WResProof (phpCNF 2) 2 [] ∧ ¬ WResProof (phpCNF 2) 1 [] ∧ ¬ WResProof (phpCNF 3) 2 []) ∧
    -- Exact resolution width = 3 for the entire infinite pyramid family (∀ h ≥ 1)
    (∀ h : Nat, 1 ≤ h → WResProof (pebPyrCNF h) 3 [] ∧ ¬ WResProof (pebPyrCNF h) 2 []) ∧
    -- Verified h = 16 exact width-3 witness
    (WResProof (pebPyrCNF 16) 3 [] ∧ ¬ WResProof (pebPyrCNF 16) 2 []) :=
  ⟨ php2_exact_width_2_and_php3_gt_2
  , pebPyr_exact_width_3
  , pebPyr_exact_width3_sweep_1_2_4_8_16.2.2.2.2
  ⟩

end Stage9SuperCapstone4
