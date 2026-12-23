import DTBRCore
import MinedFam141
import MSC28_FiniteMeasure

namespace Stage3GraphMeasureBridge
open DTBRCore

-- Non-degeneracy witness: K3 trace=6, edges=3, non-zero Laplacian energy at (1, 4)
theorem graph_measure_nondeg :
    MinedFam141.specTrace = 6 ∧
    MinedFam141.specEdges * 2 = 6 ∧
    MinedFam141.specQuad 1 4 = 9 ∧
    (10 + 8 - 3 : Int) ≤ 10 + 8 := by
  exact ⟨MinedFam141.t1_trace_eq, MinedFam141.t2_handshake, by decide, by decide⟩

-- Universal bridge: K3 shift-invariant PSD quadratic + finite measure inclusion-exclusion
theorem bridge_wl06_minedfam141_msc28
    (x y s muA muB muInter : Int) (hI : 0 ≤ muInter) :
    0 ≤ MinedFam141.specQuad x y ∧
    MinedFam141.specQuad (x + s) (y + s) = MinedFam141.specQuad x y ∧
    (muA + muB - muInter) ≤ muA + muB :=
  ⟨ MinedFam141.t3_quad_psd x y
  , MinedFam141.t5_shift_inv s x y
  , MSC28_FiniteMeasure.meas_incl_excl_2 muA muB muInter hI
  ⟩

def graphMeasureStratum : VerifiedStratum where
  name := "WL_06_MinedFam141_MSC28_GraphMeasure"
  α := Int × Int
  op := fun p => (p.1 + 5, p.2 + 5)
  inv := fun p => 1 ≤ MinedFam141.specQuad p.1 p.2
  preserves := fun (x, y) h => by
    rw [MinedFam141.t5_shift_inv 5 x y]; exact h
  negWitness := (3, 3)
  negBreaks := by decide

theorem stage3_graph_measure_master (x y s muA muB muInter : Int) (hI : 0 ≤ muInter) :
    MinedFam141.specQuad (x + s) (y + s) = MinedFam141.specQuad x y ∧
    (muA + muB - muInter) ≤ muA + muB ∧
    MinedFam141.specTrace = 6 :=
  ⟨MinedFam141.t5_shift_inv s x y,
   MSC28_FiniteMeasure.meas_incl_excl_2 muA muB muInter hI,
   MinedFam141.t1_trace_eq⟩

end Stage3GraphMeasureBridge
