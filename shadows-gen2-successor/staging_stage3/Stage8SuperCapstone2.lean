import DTBRCore
import Stage8SuperCapstone
import Stage8PyramidTightness
import Stage8ReversiblePebbling

/-!
# Stage8SuperCapstone2

Manifest-safe unification of all four **Stage 8 DAG pebbling modules**
(leaving `Stage8SuperCapstone.lean` verbatim inside `GLOBAL-MANIFEST-1627.json`):
  1. `Stage8DAGPebbling`        (`step_space_ge_fanin`, `pebble_keyVol_lb`, pyramid-2 3-pebble trace)
  2. `Stage8PyramidBounds`      (parametric 2-pebble line DAG, height-`h` pyramid `h + 1`, cubic `S · T`)
  3. `Stage8PyramidTightness`   (exact height-`h` pyramid trace: `maxPebbles = h + 1`, `h ∈ {0,1,2,4,8,16}`)
  4. `Stage8ReversiblePebbling` (Bennett reversible line-DAG trace: `2^k` in `k + 2` space, `k ∈ {2,4,8,16}`)

Zero Mathlib, zero floats, zero rationals, zero `sorry`.
-/

namespace Stage8SuperCapstone2

open Stage8DAGPebbling Stage8PyramidBounds Stage8PyramidTightness Stage8ReversiblePebbling

theorem stage8_master_audit_2 :
    -- Prior Stage 8 capstone
    (isValidTrace pyramid2Preds pyramid2ValidTrace ∧
     pyramidMinPebbles 2 = maxPebbles pyramid2ValidTrace) ∧
    -- Exact height-h pyramid tightness for ALL h (maxPebbles = pyramidMinPebbles h = h + 1)
    (∀ h : Nat,
      isValidTrace pyrPreds (pyrTraceAt [] h 0) ∧
      (pyrTraceAt [] h 0).getLastD [] = [pyrEnc h 0] ∧
      maxPebbles (pyrTraceAt [] h 0) = pyramidMinPebbles h) ∧
    -- Verified tightness sweep h = 16 -> 17
    (maxPebbles (pyrTraceAt [] 16 0) = 17) ∧
    -- Bennett reversible line-DAG exact space for ALL k (2^k in k + 2 space)
    (∀ k : Nat,
      isValidRevTrace linePreds (bennettLineTrace [0] 0 k) ∧
      (bennettLineTrace [0] 0 k).getLastD [] = [bennettLen k, 0] ∧
      maxPebbles (bennettLineTrace [0] 0 k) = bennettTotalSpace k) ∧
    -- Bennett strictly beats naive reversible space for all k ≥ 2
    (∀ k : Nat, 2 ≤ k → bennettTotalSpace k < naiveRevSpace k) :=
  ⟨ Stage8SuperCapstone.stage8_master_audit.1
  , pyramid_exact_tightness
  , pyramid_tightness_sweep_0_1_2_4_8_16.2.2.2.2.2
  , bennett_line_reversible_exact
  , bennett_beats_naive_rev
  ⟩

end Stage8SuperCapstone2
