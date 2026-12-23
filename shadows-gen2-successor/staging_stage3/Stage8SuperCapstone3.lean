import DTBRCore
import Stage8SuperCapstone2
import Stage8ReversibleExactAndPyramidSep

/-!
# Stage8SuperCapstone3

Manifest-safe unification of all **5 Stage 8 DAG pebbling modules**
(leaving `Stage8SuperCapstone.lean` and `Stage8SuperCapstone2.lean` verbatim):
  1. `Stage8DAGPebbling`
  2. `Stage8PyramidBounds`
  3. `Stage8PyramidTightness`
  4. `Stage8ReversiblePebbling`
  5. `Stage8ReversibleExactAndPyramidSep` (exact `3^k` Bennett line steps,
     Bennett reversible pyramid `S = 2h + 1`, `T(h+1) = 4T(h) + 1`,
     sandwich `h + 1 < 2h + 1 < V(h)`, `h ∈ {2, 4, 8, 16}`)
-/

namespace Stage8SuperCapstone3

open Stage8DAGPebbling Stage8PyramidBounds Stage8PyramidTightness
open Stage8ReversiblePebbling Stage8ReversibleExactAndPyramidSep

theorem stage8_master_audit_3 :
    -- Exact Bennett line non-stutter step count = 3^k for all k
    (∀ k : Nat, countRealSteps (bennettLineTrace [0] 0 k) = bennettSteps k) ∧
    -- Exact Bennett reversible height-h pyramid trace for all h
    (∀ h : Nat,
      isValidRevTrace pyrPreds (revPyrTraceAt [] h 0) ∧
      (revPyrTraceAt [] h 0).getLastD [] = [pyrEnc h 0] ∧
      maxPebbles (revPyrTraceAt [] h 0) = revPyrSpace h ∧
      countRealSteps (revPyrTraceAt [] h 0) = revPyrSteps h) ∧
    -- Space sandwich: standard < Bennett reversible < naive reversible
    (∀ h : Nat, (1 ≤ h → pyramidMinPebbles h < revPyrSpace h) ∧
                (3 ≤ h → 2 * revPyrSpace h < pyramidVertices2 h)) ∧
    -- Verified h = 16 witness (standard 17, Bennett 33, naive 153 = 306/2)
    (pyramidMinPebbles 16 = 17 ∧ revPyrSpace 16 = 33 ∧ revPyrSteps 16 = 5726623061) :=
  ⟨ fun k => bennettLineTrace_realSteps [0] 0 k
  , bennett_pyramid_exact
  , rev_pyramid_space_sandwich
  , ⟨rev_pyramid_sweep_2_4_8_16.2.2.2.1,
     rev_pyramid_sweep_2_4_8_16.2.2.2.2.1,
     rev_pyramid_sweep_2_4_8_16.2.2.2.2.2.1⟩
  ⟩

end Stage8SuperCapstone3
