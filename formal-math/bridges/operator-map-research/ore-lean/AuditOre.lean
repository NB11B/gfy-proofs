import OreSeedsAndCommutation
import MultiBaseOre
import MultiBaseFixClosure
import WorkedExampleTakagiJq

/-!
# Axiom Audit for `ore-lean`

Prints `#print axioms` for every main theorem across all four files:
- `OreSeedsAndCommutation.lean` (Targets 1, 2, 4, 5)
- `MultiBaseOre.lean` (Target 3)
- `MultiBaseFixClosure.lean` (Target 6)
- `WorkedExampleTakagiJq.lean` (Target 7)

Expected axioms: only Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`
(or a subset thereof).
-/

-- Target 1: Seed Equations (Cantor EGF & Takagi EGF)
#print axioms OreLean.cantorEGF_seed_eq
#print axioms OreLean.takagiI1_add_I2
#print axioms OreLean.expSeries_mul
#print axioms OreLean.takagiRHS_mul_X_sq
#print axioms OreLean.takagiEGF_seed_eq
#print axioms OreLean.takagiEGF_seed_eq_cleared
#print axioms OreLean.takagiEGF_unique

-- Target 2: Multi-Base Commutation Rules on PowerSeries ℚ
#print axioms OreLean.D_iter_comp_S
#print axioms OreLean.S_D_iter_comp_S_D_iter
#print axioms OreLean.D_comp_mul_S_D_iter
#print axioms OreLean.S_comp_mul_S_D_iter

-- Target 3: Multi-Base Skew Ore Algebra K⟨D, S_{a_1}, ..., S_{a_k}⟩
#print axioms MultiBaseOre.multiOreMul_ne_zero
#print axioms MultiBaseOre.multi_left_ore
#print axioms MultiBaseOre.MultiDDModuleCtx.eval_multiOreMul
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_iff_isMultiDDHom
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_add
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_smul
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_sub
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_D
#print axioms MultiBaseOre.MultiDDModuleCtx.isMultiDD_of_eval_op

-- Target 4: Gamma-Gauge Collapse & Pullbacks
#print axioms OreLean.gammaUnweight_JAlpha
#print axioms OreLean.gammaUnweight_JAlpha_zero_offset
#print axioms OreLean.gammaUnweight_HBeta
#print axioms OreLean.gammaUnweight_Mx

-- Target 5: Extended Borel Conjugation Dictionary
#print axioms OreLean.Borel_J2
#print axioms OreLean.Borel_Jq
#print axioms OreLean.Borel_Mx_diff
#print axioms OreLean.Borel_J_diff
#print axioms OreLean.Borel_Jq_diff
#print axioms OreLean.Borel_Fix_Mx
#print axioms OreLean.Borel_Fix_J
#print axioms OreLean.Borel_Fix_Jq

-- Target 6: Fix Existence/Uniqueness & Multi-Base DD Fix-Closure
#print axioms OreLean.fixOp_eq
#print axioms OreLean.fixOp_unique
#print axioms OreLean.existsUnique_fix
#print axioms OreLean.isMultiDD_S
#print axioms OreLean.isMultiDD_R_fix_Mx_S
#print axioms OreLean.isMultiDD_R_fix_J_S
#print axioms OreLean.isMultiDD_R_fix_J2_S
#print axioms OreLean.isMultiDD_R_fix_H_J
#print axioms OreLean.isMultiDD_R_fix_Jq
#print axioms OreLean.isMultiDD_R_fix_J_add_Jq
#print axioms OreLean.expPolyMultiDD_fix_Mx_S
#print axioms OreLean.expPolyMultiDD_fix_J_S
#print axioms OreLean.expPolyMultiDD_fix_J2_S
#print axioms OreLean.expPolyMultiDD_fix_H_J
#print axioms OreLean.expPolyMultiDD_fix_Jq
#print axioms OreLean.expPolyMultiDD_fix_J_add_Jq

-- Target 7: Worked Example Fix(takagi_egf; Jq_{1/2})
#print axioms OreLean.worked_Q_comp_LT
#print axioms OreLean.worked_Q_RT_mul_X_sq
#print axioms OreLean.worked_fix_takagi_Jq_half
#print axioms OreLean.worked_fix_takagi_Jq_half_cleared
