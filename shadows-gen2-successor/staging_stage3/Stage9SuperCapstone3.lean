import DTBRCore
import Stage9SuperCapstone2
import Stage9PHPGeneralAndPebPyr

/-!
# Stage9SuperCapstone3

Manifest-safe unification of **Stage 9** (leaving `Stage9SuperCapstone` and
`Stage9SuperCapstone2` verbatim inside locked manifests):
  - `Stage9SuperCapstone2`    (exact `Peb_2` width `= 3`, `PHP_{2^k+1}^{2^k}` via Stage 5)
  - `Stage9PHPGeneralAndPebPyr` (general `phpCNF n` unsat for ALL `n`,
                               `¬ WResProof (phpCNF n) (n - 1) []` for ALL `n ≥ 3`,
                               `¬ WResProof (pebPyrCNF h) 2 []` for ALL `h ≥ 1`)
-/

namespace Stage9SuperCapstone3

open Stage9ResolutionEntry Stage9PebblingWidthLB Stage9PigeonholeCNF Stage9PHPGeneralAndPebPyr

theorem stage9_master_audit_3 :
    -- General PHP_{n+1}^n unsatisfiability for ALL n
    (∀ (n : Nat) (α : Assignment), evalCNF α (phpCNF n) = false) ∧
    -- General PHP width-(n-1) impossibility for ALL n ≥ 3
    (∀ n : Nat, 3 ≤ n → ¬ WResProof (phpCNF n) (n - 1) []) ∧
    -- Parametric height-h pyramid width-2 impossibility for ALL h ≥ 1
    (∀ h : Nat, 1 ≤ h → ¬ WResProof (pebPyrCNF h) 2 []) ∧
    -- Concrete scale witnesses (n = 16, h = 16)
    (¬ WResProof (phpCNF 16) 15 [] ∧ ¬ WResProof (pebPyrCNF 16) 2 []) :=
  ⟨ php_general_unsat
  , php_no_width_pred_refutation
  , pebPyr_no_width2_refutation
  , ⟨php_width_lb_sweep_3_4_8_16.2.2.2, pebPyr_width2_sweep_1_2_4_8_16.2.2.2.2⟩
  ⟩

end Stage9SuperCapstone3
