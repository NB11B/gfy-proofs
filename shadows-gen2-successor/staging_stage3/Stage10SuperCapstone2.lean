import DTBRCore
import Stage10SuperCapstone
import Stage10ResToCP

/-!
# Stage10SuperCapstone2

Manifest-safe unification of all **4 Stage 10 modules** (leaving
`Stage10SuperCapstone.lean` verbatim inside `GLOBAL-MANIFEST-1667.json`):
  1. `Stage10DPLLTreeEquiv`    (`DPLLRefut`, `dpll_implies_resProof`)
  2. `Stage10CuttingPlanesPHP` (pure-`Int` `CPProof`, `divRound`, `2n + 1` sweep)
  3. `Stage10CPConstructive`   (`cp_divRound_2x_ge_1`, constructive `PHP_{n+1}^n` refutation)
  4. `Stage10ResToCP`          (constructive **`Res ≤ CP`** p-simulation via `divRound 2`,
                                **`DPLL ≤ Res ≤ CP`** chain on `peb1`, `peb2`, `pebPyr h`, `php2`)
-/

namespace Stage10SuperCapstone2

open Stage9ResolutionEntry Stage9PHPGeneralAndPebPyr Stage9PigeonholeCNF
open Stage10DPLLTreeEquiv Stage10CuttingPlanesPHP Stage10ResToCP

theorem stage10_master_audit_2 :
    -- Exact clause-to-inequality equivalence
    (∀ (α : Assignment) (c : Clause), satIneq α (clauseToIneq c) ↔ evalClause α c = true) ∧
    -- Full constructive Res ≤ CP p-simulation
    (∀ {F : List Clause} {C : Clause}, ResProof F C → CPProofP (resCPContext F) (clauseToIneq C)) ∧
    -- Full DPLL ≤ Res ≤ CP end-to-end simulation
    (∀ {F : List Clause} {s : Nat}, DPLLRefut F s → CPProofP (resCPContext F) ⟨[], 1⟩) ∧
    -- Concrete cross-stage CP refutations (peb1, peb2, pebPyr h, php2)
    (CPProofP (resCPContext peb1CNF) ⟨[], 1⟩ ∧
     CPProofP (resCPContext Stage9PebblingWidthLB.peb2CNF) ⟨[], 1⟩ ∧
     (∀ h : Nat, CPProofP (resCPContext (pebPyrCNF h)) ⟨[], 1⟩) ∧
     CPProofP (resCPContext (phpCNF 2)) ⟨[], 1⟩) :=
  ⟨ clauseToIneq_sat_iff
  , fun h => resProof_to_cpProofP h
  , fun h => dpll_to_cp_refutation h
  , ⟨peb1_cp_refutation, peb2_cp_refutation, pebPyr_cp_refutation, php2_cp_refutation⟩
  ⟩

end Stage10SuperCapstone2
