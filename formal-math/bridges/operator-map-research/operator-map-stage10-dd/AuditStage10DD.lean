import OperatorMapStage10DD

-- Section 1: Commutation Rules & Borel Conjugation
#print axioms OperatorMapStage10DD.D_comp_S
#print axioms OperatorMapStage10DD.J_comp_S_mul
#print axioms OperatorMapStage10DD.J_comp_S
#print axioms OperatorMapStage10DD.Mx_comp_S_mul
#print axioms OperatorMapStage10DD.Mx_comp_S
#print axioms OperatorMapStage10DD.D_comp_J
#print axioms OperatorMapStage10DD.J_comp_D
#print axioms OperatorMapStage10DD.commutator_D_Mx
#print axioms OperatorMapStage10DD.S_comp_S
#print axioms OperatorMapStage10DD.S_expSeries
#print axioms OperatorMapStage10DD.D_expSeries
#print axioms OperatorMapStage10DD.H_comp_Mx
#print axioms OperatorMapStage10DD.Mx_comp_D_comp_H
#print axioms OperatorMapStage10DD.I_sub_S_comp_Jq
#print axioms OperatorMapStage10DD.Borel_S
#print axioms OperatorMapStage10DD.Borel_H
#print axioms OperatorMapStage10DD.Borel_Mx
#print axioms OperatorMapStage10DD.Borel_J
#print axioms OperatorMapStage10DD.Borel_D

-- Section 2: General Derivative-Elimination Rule
#print axioms OperatorMapStage10DD.derivative_elimination_const
#print axioms OperatorMapStage10DD.derivative_elimination_step
#print axioms OperatorMapStage10DD.derivative_elimination_poly
#print axioms OperatorMapStage10DD.derivative_elimination_unit
#print axioms OperatorMapStage10DD.cantor_derivative_eq

-- Section 3: Cantor Moment Recurrence, Uniqueness, Existence & Exact Values
#print axioms OperatorMapStage10DD.cantor_moment_recurrence
#print axioms OperatorMapStage10DD.cantor_unique
#print axioms OperatorMapStage10DD.cantorEGF_constantCoeff
#print axioms OperatorMapStage10DD.cantorEGF_satisfies_eq
#print axioms OperatorMapStage10DD.cantor_moment_zero
#print axioms OperatorMapStage10DD.cantor_moment_one
#print axioms OperatorMapStage10DD.cantor_moment_two
#print axioms OperatorMapStage10DD.cantor_moment_three

-- Section 4: Second-Refinement Identity for Fix(Φ_C; J_{1/2})
#print axioms OperatorMapStage10DD.second_refinement_general
#print axioms OperatorMapStage10DD.fix_Jq_half_h_eq
#print axioms OperatorMapStage10DD.S_quarter_cantorA
#print axioms OperatorMapStage10DD.cantor_fix_Jq_half_second_refinement

-- Section 5: Gamma-Weighted Recurrence & General Γ-Gauge Pullback
#print axioms OperatorMapStage10DD.J12_geom_recurrence
#print axioms OperatorMapStage10DD.gammaGauge_comp_fracWeight

-- Section 6: General First-Order DD Closure Lemmas
#print axioms OperatorMapStage10DD.dd_closure_J
#print axioms OperatorMapStage10DD.dd_closure_J_Dfirst
#print axioms OperatorMapStage10DD.dd_closure_J2
#print axioms OperatorMapStage10DD.dd_closure_Mx
#print axioms OperatorMapStage10DD.dd_closure_S
#print axioms OperatorMapStage10DD.dd_closure_H
#print axioms OperatorMapStage10DD.dd_closure_Fix_Mx
#print axioms OperatorMapStage10DD.dd_closure_Jp_twobase
#print axioms OperatorMapStage10DD.dd_closure_Jq_single
#print axioms OperatorMapStage10DD.dd_closure_mul_homog
#print axioms OperatorMapStage10DD.dd_closure_Fix_J
