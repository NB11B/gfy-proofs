import DDClosureGeneral
import DDClosurePowerSeries
import CantorImpossibilityExt

-- Section 1 & 2: Abstract Ore Algebra & Higher-Order DD Closure (DDClosureGeneral.lean)
#print axioms Stage11DDClosure.oreMul_ne_zero
#print axioms Stage11DDClosure.left_ore
#print axioms Stage11DDClosure.DDModuleCtx.eval_oreMul
#print axioms Stage11DDClosure.DDModuleCtx.isDD_iff_isDDHom
#print axioms Stage11DDClosure.DDModuleCtx.isDD_zero
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_mem_K
#print axioms Stage11DDClosure.DDModuleCtx.isDD_add
#print axioms Stage11DDClosure.DDModuleCtx.isDD_sub
#print axioms Stage11DDClosure.DDModuleCtx.isDD_smul
#print axioms Stage11DDClosure.DDModuleCtx.isDD_D
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_D
#print axioms Stage11DDClosure.DDModuleCtx.isDD_S_q
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_sub_S
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_D_sub_id
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_D2_sub_id
#print axioms Stage11DDClosure.DDModuleCtx.isDD_of_comm_scaling

-- Section 3: Concrete PowerSeries ℚ Instantiation (DDClosurePowerSeries.lean)
#print axioms Stage11DDPowerSeries.isDD_R_iff_isDD_fracSubfield
#print axioms Stage11DDPowerSeries.isDD_R_add
#print axioms Stage11DDPowerSeries.isDD_R_sub
#print axioms Stage11DDPowerSeries.isDD_R_mul_mem
#print axioms Stage11DDPowerSeries.isDD_R_Mx
#print axioms Stage11DDPowerSeries.isDD_R_D
#print axioms Stage11DDPowerSeries.isDD_R_J
#print axioms Stage11DDPowerSeries.isDD_R_S_c
#print axioms Stage11DDPowerSeries.isDD_R_H
#print axioms Stage11DDPowerSeries.isDD_R_Jq
#print axioms Stage11DDPowerSeries.isDD_R_fix_Mx
#print axioms Stage11DDPowerSeries.isDD_R_fix_J
#print axioms Stage11DDPowerSeries.isDD_R_fix_J2
#print axioms Stage11DDPowerSeries.polyDD_add
#print axioms Stage11DDPowerSeries.polyDD_D
#print axioms Stage11DDPowerSeries.polyDD_J
#print axioms Stage11DDPowerSeries.polyDD_Mx
#print axioms Stage11DDPowerSeries.polyDD_S_c
#print axioms Stage11DDPowerSeries.polyDD_H
#print axioms Stage11DDPowerSeries.polyDD_Jq
#print axioms Stage11DDPowerSeries.expPolyDD_add
#print axioms Stage11DDPowerSeries.expPolyDD_D
#print axioms Stage11DDPowerSeries.expPolyDD_J
#print axioms Stage11DDPowerSeries.expPolyDD_Mx
#print axioms Stage11DDPowerSeries.expPolyDD_S_c
#print axioms Stage11DDPowerSeries.expPolyDD_H
#print axioms Stage11DDPowerSeries.expPolyDD_Jq

-- Section 4: Impossibility Extensions (CantorImpossibilityExt.lean)
#print axioms Stage11ImpossibilityExt.complex_extreme_point
#print axioms Stage11ImpossibilityExt.complex_exponential_decay_margin
#print axioms Stage11ImpossibilityExt.root_of_unity_residue_nontrivial
#print axioms Stage11ImpossibilityExt.gammaRatio_cantor_not_P_recursive
#print axioms Stage11ImpossibilityExt.gammaRatio_no_rational_shift
