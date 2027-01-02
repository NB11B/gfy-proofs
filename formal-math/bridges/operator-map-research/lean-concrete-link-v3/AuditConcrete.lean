import ConcreteInstances
import CoupledInstances
import LaurentSeries
import MultiMahler
import ExpRatField
import ConvergentFPS

/-!
# Comprehensive Axiom Audit for lean-concrete-link-v3

Every declaration below is audited with `#print axioms`.
Requirement:
  - ZERO `sorryAx`
  - ZERO `Classical.choice`
  - ZERO custom axioms
  - Only standard definitional/quotient axioms `propext` and `Quot.sound` (or none).
-/

-- ============================================================
-- PART A: Original 19 declarations from v1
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

-- ============================================================
-- PART E: Multi-Generator Mahler Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩ & Q(x)⟨D, S_2, S_3⟩
-- ============================================================
#print axioms CoreConcrete.ratFunc_substPow_comm
#print axioms CoreConcrete.ratFunc_mahler_u_comm
#print axioms CoreConcrete.ratFuncMultiMahlerCtx
#print axioms CoreConcrete.ratFuncMultiMahlerLeftOre
#print axioms CoreConcrete.ratFuncMultiMahlerAction
#print axioms CoreConcrete.MultiMahlerSeeds.mahler23LeftOre
#print axioms CoreConcrete.MultiMahlerSeeds.mahler23Action
#print axioms CoreConcrete.MultiMahlerSeeds.geomRat_ne_zero
#print axioms CoreConcrete.MultiMahlerSeeds.L_mahler23_ne_zero
#print axioms CoreConcrete.MultiMahlerSeeds.L_mahler23_annihilates_geomRat
#print axioms CoreConcrete.MultiMahlerSeeds.L_mahler23_nontrivial
#print axioms CoreConcrete.MultiMahlerSeeds.mahler23_all_words_hom
#print axioms CoreConcrete.MultiMahlerSeeds.mahler23_geomRat_all_words_hom

-- ============================================================
-- PART F: Concrete Exponential Field Q(c)(x)(E) with Additive Shift S_h
-- ============================================================
#print axioms CoreConcrete.RatFunc.liftDeriv
#print axioms CoreConcrete.RatFunc.liftDeriv_liftEndo
#print axioms CoreConcrete.RatFunc.substShift
#print axioms CoreConcrete.RatFunc.deriv_substShift
#print axioms CoreConcrete.RatFunc.substShift_comm
#print axioms CoreConcrete.Poly.expDeriv_expShift
#print axioms CoreConcrete.ExpRat.expDeriv_expShift
#print axioms CoreConcrete.ExpRat.expShiftCtx
#print axioms CoreConcrete.ExpRat.expShiftLeftOre
#print axioms CoreConcrete.ExpRat.expShiftAction
#print axioms CoreConcrete.ExpRat.ExpSeeds.fermiElem_ne_zero
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_fermi_ne_zero
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_fermi_annihilates_fermiElem
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_fermi_nontrivial
#print axioms CoreConcrete.ExpRat.ExpSeeds.fermi_all_words_hom
#print axioms CoreConcrete.ExpRat.ExpSeeds.fermi_elem_all_words_hom
#print axioms CoreConcrete.ExpRat.ExpSeeds.expDivXElem_ne_zero
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_xexp_ne_zero
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_xexp_annihilates_expDivX
#print axioms CoreConcrete.ExpRat.ExpSeeds.L_xexp_nontrivial
#print axioms CoreConcrete.ExpRat.ExpSeeds.xexp_all_words_hom
#print axioms CoreConcrete.ExpRat.ExpSeeds.xexp_elem_all_words_hom

-- ============================================================
-- PART G: Convergent Power Series with Rational Radius Bounds (ConvFPS)
-- ============================================================
#print axioms CoreConcrete.ConvFPS.constDilConvModule
#print axioms CoreConcrete.ConvFPS.multiConstDilConvAction
#print axioms CoreConcrete.ConvFPS.expConvFPS
#print axioms CoreConcrete.ConvFPS.geomConvFPS
#print axioms CoreConcrete.ConvFPS.expConvFPS_ne_zero
#print axioms CoreConcrete.ConvFPS.A3_convFPS_all_words_hom
