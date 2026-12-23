import DTBRCore
import Stage10DPLLTreeEquiv
import Stage10CuttingPlanesPHP
import Stage10CPConstructive

/-!
# Stage10SuperCapstone

Unifies all **3 Stage 10 modules** into a single Lean 4.37.1 kernel audit:
  1. `Stage10DPLLTreeEquiv`    (`DPLLRefut`, `dpll_refut_unsat`, `dpll_implies_resProof`, 5-node `peb1CNF`)
  2. `Stage10CuttingPlanesPHP` (`CPProof`, Chvátal–Gomory `divRound`, `php_cp_unsat_all_n`, `2n + 1` sweep)
  3. `Stage10CPConstructive`   (`cp_divRound_2x_ge_1`, `CPProofE`, constructive `php_cp_constructive_refutation`)
-/

namespace Stage10SuperCapstone

open Stage9ResolutionEntry Stage9PigeonholeCNF
open Stage10DPLLTreeEquiv Stage10CuttingPlanesPHP Stage10CPConstructive

theorem stage10_master_audit :
    -- DPLL soundness, simulation by Resolution, and 5-node peb1CNF witness
    (DPLLRefut peb1CNF 5 ∧ (∀ F s, DPLLRefut F s → ResProof F [])) ∧
    -- Concrete CP divRound witness (2·x_0 ≥ 1 ⊢ x_0 ≥ 1)
    CPProof [⟨[(0, (2 : Int))], 1⟩] ⟨[(0, (1 : Int))], 1⟩ ∧
    -- Constructive linear-size CP refutation of PHP_{n+1}^n for ALL n
    (∀ n : Nat, CPProofE (phpCPIneqs n) ⟨[], 1⟩) ∧
    -- Verified linear CP size at n = 16 (33 inequalities)
    ((phpCPIneqs 16).length = 33) :=
  ⟨ ⟨peb1_has_dpll_refut, fun _ _ h => dpll_implies_resProof h⟩
  , cp_divRound_2x_ge_1
  , php_cp_constructive_refutation
  , php_cp_sweep_2_4_8_16.2.2.2
  ⟩

end Stage10SuperCapstone
