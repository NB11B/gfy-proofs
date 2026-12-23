import DTBRCore
import Stage8DAGPebbling
import Stage8PyramidBounds
import Stage9ResolutionEntry
import Stage9PebblingWidthLB

/-!
# Stage9AtseriasDalmauPeb2

True **semantic width lower bound** proving **`¬ WResProof peb2CNF 2 []`**
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. `WResProof.to_filtered_resProof`: every `WResProof F w C` only invokes axioms
     of width `≤ w`, so it lifts directly to `ResProof (F.filter (fun c => clauseWidth c ≤ w)) C`.
  2. **`no_wres_of_sat_filtered`:** for ANY CNF `F` and width `w`, if there exists
     an assignment `α` satisfying all clauses of `F` of width `≤ w`, then
     `¬ WResProof F w []`.
  3. **`peb2_no_width2_refutation : ¬ WResProof peb2CNF 2 []`:**
     witnessed by `peb2Witness α` (`α 5 = false`, `α _ = true`), which satisfies
     all 4 width-`≤ 2` unit clauses of `peb2CNF`.
  4. **`peb2_exact_resolution_width_3`:**
     combines `peb2_has_width3_refutation` (upper bound `3`) with
     `peb2_no_width2_refutation` (lower bound `3`) — matching `pyramidMinPebbles 2 = 3`!
-/

namespace Stage9AtseriasDalmauPeb2

open Stage8PyramidBounds Stage9ResolutionEntry Stage9PebblingWidthLB

/-- Every width-`w` Resolution proof uses only axioms from `F` of width `≤ w`. -/
theorem WResProof.to_filtered_resProof {F : List Clause} {w : Nat} {C : Clause}
    (hp : WResProof F w C) :
    ResProof (F.filter (fun c => decide (clauseWidth c ≤ w))) C := by
  induction hp with
  | ax c hc hw =>
    exact ResProof.ax c (List.mem_filter.mpr ⟨hc, decide_eq_true hw⟩)
  | res v c1 c2 _ _ _ ih1 ih2 =>
    exact ResProof.res v c1 c2 ih1 ih2
  | weak c1 c2 hsub _ _ ih =>
    exact ResProof.weak c1 c2 hsub ih

/-- **General Semantic Width Lower Bound:**
    If an assignment `α` satisfies every clause of `F` with `clauseWidth ≤ w`,
    then NO width-`w` Resolution refutation `WResProof F w []` exists. -/
theorem no_wres_of_sat_filtered {F : List Clause} {w : Nat} (α : Assignment)
    (hsat : evalCNF α (F.filter (fun c => decide (clauseWidth c ≤ w))) = true) :
    ¬ WResProof F w [] := by
  intro hp
  have hunsat := res_refutation_unsat (WResProof.to_filtered_resProof hp) α
  rw [hsat] at hunsat
  exact absurd hunsat (by decide)

/-- Witness assignment satisfying all width-`≤ 2` clauses of `peb2CNF`. -/
def peb2Width2Witness : Assignment :=
  fun v => !(v == 5)

theorem peb2_sat_width2_filtered :
    evalCNF peb2Width2Witness (peb2CNF.filter (fun c => decide (clauseWidth c ≤ 2))) = true := by
  decide

/-- **True Semantic Impossibility:** `peb2CNF` has NO width-`2` Resolution refutation. -/
theorem peb2_no_width2_refutation : ¬ WResProof peb2CNF 2 [] :=
  no_wres_of_sat_filtered peb2Width2Witness peb2_sat_width2_filtered

/-- **Exact Resolution Width of `Peb_2`:**
    upper bound `3`, lower bound `3`, matching `pyramidMinPebbles 2 = 3`. -/
theorem peb2_exact_resolution_width_3 :
    WResProof peb2CNF 3 [] ∧
    ¬ WResProof peb2CNF 2 [] ∧
    pyramidMinPebbles 2 = 3 :=
  ⟨peb2_has_width3_refutation, peb2_no_width2_refutation, pyramidMinPebbles_eq 2⟩

end Stage9AtseriasDalmauPeb2
