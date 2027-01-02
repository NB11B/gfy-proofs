import ConcreteInstances
import CoupledInstances
import LaurentSeries

/-!
# Comprehensive Axiom Audit for lean-concrete-link-v2

Every declaration below is audited with `#print axioms`.
Requirement:
  - ZERO `sorryAx`
  - ZERO `Classical.choice`
  - ZERO custom axioms
  - Only standard definitional/quotient axioms `propext` and `Quot.sound` (or none).
-/

-- ============================================================
-- PART A: Original 19 declarations from v1 (previously 18 used Classical.choice)
-- ============================================================
#print axioms CoreConcrete.Q.instCoreField
#print axioms CoreConcrete.SkewPoly.toLeftOreAlgebra
#print axioms CoreConcrete.SkewPoly.toOreAction
#print axioms CoreConcrete.constOpLeftOre
#print axioms CoreConcrete.constDiffFpsAction
#print axioms CoreConcrete.diffOpLeftOre
#print axioms CoreConcrete.diffOpRatFuncAction
#print axioms CoreConcrete.dilOpLeftOre
#print axioms CoreConcrete.dilOpRatFuncAction
#print axioms CoreConcrete.mahlerOpLeftOre
#print axioms CoreConcrete.mahlerOpRatFuncAction
#print axioms CoreConcrete.Seeds.L_exp_annihilates_expFPS
#print axioms CoreConcrete.Seeds.D1_exp_all_words_hom
#print axioms CoreConcrete.Seeds.D1_exp_concrete_word_INT_DIFF
#print axioms CoreConcrete.Seeds.cantor_egf_all_words_hom
#print axioms CoreConcrete.Seeds.takagi_egf_all_words_tracked
#print axioms CoreConcrete.Seeds.B1_all_words_hom
#print axioms CoreConcrete.Seeds.D2_bessel_all_words_hom
#print axioms CoreConcrete.Seeds.M1_y_E4_quarter_all_words_hom

-- ============================================================
-- PART B: General LeftOreDomain & Multi-Generator Coupled Algebras K⟨D, S₁, …, S_k⟩
-- ============================================================
#print axioms CoreConcrete.SkewPoly.instLeftOreDomain
#print axioms CoreConcrete.DiffOpLift.liftToDiffOp
#print axioms CoreConcrete.MultiOre.instLeftOreDomain
#print axioms CoreConcrete.MultiOre.toLeftOreAlgebra
#print axioms CoreConcrete.CoreDDModuleCtx.toOreAction
#print axioms CoreConcrete.CoreDDModuleCtx.toOreAction_eval_zero

-- ============================================================
-- PART C: Concrete Coupled Instances & Coupled Seeds (D + S_r)
-- ============================================================
#print axioms CoreConcrete.multiConstDilLeftOre
#print axioms CoreConcrete.multiConstDilFpsAction
#print axioms CoreConcrete.ratFuncDilLeftOre
#print axioms CoreConcrete.ratFuncDilAction
#print axioms CoreConcrete.ratFuncMahler1LeftOre
#print axioms CoreConcrete.ratFuncMahler1Action
#print axioms CoreConcrete.CoupledSeeds.L_A3_ne_zero
#print axioms CoreConcrete.CoupledSeeds.L_A3_eval_expFPS_zero
#print axioms CoreConcrete.CoupledSeeds.A3_weierstrass_fps_all_words_hom
#print axioms CoreConcrete.CoupledSeeds.L_A3_rat_ne_zero
#print axioms CoreConcrete.CoupledSeeds.A3_weierstrass_ratFunc_all_words_hom
#print axioms CoreConcrete.CoupledSeeds.L_E1a_ne_zero
#print axioms CoreConcrete.CoupledSeeds.smooth23FPS_ne_zero
#print axioms CoreConcrete.CoupledSeeds.L_E1a_annihilates_smooth23FPS
#print axioms CoreConcrete.CoupledSeeds.E1a_smooth_2_3_fps_all_words_hom
#print axioms CoreConcrete.CoupledSeeds.L_mahler2_D_ne_zero
#print axioms CoreConcrete.CoupledSeeds.mahler2_D_ratFunc_all_words_hom

-- ============================================================
-- PART D: Concrete Formal Laurent Series Q((x)) Action for Q(x)⟨D⟩
-- ============================================================
#print axioms CoreConcrete.LaurentQ.mulPoly_injective
#print axioms CoreConcrete.LaurentQ.mulPoly_divPoly
#print axioms CoreConcrete.diffOpLaurentAction
#print axioms CoreConcrete.LaurentSeeds.expDivX_pole
#print axioms CoreConcrete.LaurentSeeds.L_expDivX_ne_zero
#print axioms CoreConcrete.LaurentSeeds.L_expDivX_annihilates_expDivX
#print axioms CoreConcrete.LaurentSeeds.expDivX_laurent_all_words_hom
