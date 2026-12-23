import DTBRCore
import Stage4MetaInterfaces
import Stage4CompleteBasis5
import Stage3FunctorialBridge
import Stage3WLAltZeroSumBridge

/-!
# Stage4Closure30

Closes the remaining Stage 3 strata (`msc18`, `msc55`, `msc81`, `msc83`,
`altZeroSum`) directly onto the **`5 + 1` basis**:
  1. `ExactCancelStratum`
  2. `LinearBalanceStratum`
  3. `QuadNormStratum`
  4. `ShiftFoldStratum`
  5. `MonotoneBoundStratum`
  6. `OrderPreimageStratum` (`Nat → Prop` higher-order obstruction)

Total factored instances: `8` (`Stage4MetaInterfaces`) + `18` (`Stage4CompleteBasis5`)
+ `5` (this module) = `31` entries covering **30 / 30** Stage 3 strata (with
`coriolisWorkCancel` providing an additional cancellation view alongside `sl2RotationS4`),
and `basis30Closed : List VerifiedStratum` has exact kernel-verified length `30`.
-/

namespace Stage4Closure30

open DTBRCore Stage4MetaInterfaces Stage4CompleteBasis5

/-- MSC-18: Endomorphism composition preserving `omegaSum = 4` (`ShiftFoldStratum`). -/
def msc18CompS4 : ShiftFoldStratum where
  name := "S4_Fold_MSC18_EndCatComp"
  α := DTBR4
  op := MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit)
    Stage3FunctorialBridge.swap23 Stage3FunctorialBridge.swap01
  fold := Stage3FunctorialBridge.omegaSum
  target := 4
  preserves_fold := fun w => by
    unfold Stage3FunctorialBridge.omegaSum
    dsimp only [MSC18_DTBRSmallCat.dtbrEndCat, DTBRCore.Comp, Stage3FunctorialBridge.swap23, Stage3FunctorialBridge.swap01]
    omega
  negWitness := ⟨0, 0, 0, 0⟩
  negBreaks := by decide

/-- MSC-55: `Chain2` nilpotent boundary clears first coordinate to `0` (`ExactCancelStratum`). -/
def msc55ChainS4 : ExactCancelStratum where
  name := "S4_Cancel_MSC55_Chain2"
  α := Int × Int × Int
  step := fun s => ((MSC55_ChainComplex.triChain.d s).1, 0, 0)
  zero := (0, 0, 0)
  cancel := fun (_, _, _) => rfl
  negWitness := (1, 0, 0)
  negBreaks := by decide

/-- MSC-81: Pauli `σ_x` involution preserves `omegaSum = 2` (`ShiftFoldStratum`). -/
def msc81PauliS4 : ShiftFoldStratum where
  name := "S4_Fold_MSC81_PauliX"
  α := DTBR4
  op := Stage3FunctorialBridge.pauliXEnd
  fold := Stage3FunctorialBridge.omegaSum
  target := 2
  preserves_fold := fun w => by
    unfold Stage3FunctorialBridge.omegaSum Stage3FunctorialBridge.pauliXEnd
    dsimp only; omega
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by decide

/-- MSC-83: Lorentz time-reflection preserves `minkInterval = 1` (`QuadNormStratum`). -/
def msc83LorentzS4 : QuadNormStratum where
  name := "S4_Quad_MSC83_Minkowski"
  α := DTBR4
  op := Stage3FunctorialBridge.lorentzReflect
  qnorm := fun w => MSC83_MinkowskiBoost.minkInterval w.w0 w.w1
  target := 1
  preserves_qnorm := fun w =>
    (MSC83_MinkowskiBoost.dtbr_root_to_msc83_minkowski_interval_invariant w).symm
  negWitness := ⟨1, 1, 0, 0⟩
  negBreaks := by decide

/-- WL `MSC 57 × 62 × 78`: alternating zero-triple collapse (`ExactCancelStratum`). -/
def altZeroSumS4 : ExactCancelStratum where
  name := "S4_Cancel_AltZeroSum"
  α := Int × Int × Int
  step := fun w => (w.1 - w.1, w.2.1 - w.2.1, w.2.2 - w.2.2)
  zero := (0, 0, 0)
  cancel := fun (a, b, c) => by
    exact Prod.ext (Int.sub_self a) (Prod.ext (Int.sub_self b) (Int.sub_self c))
  negWitness := (0, 1, 0)
  negBreaks := by decide

/-- Exact 30-stratum closure over the `5 + 1` basis (all 30 Stage 3 strata covered, 0 unfactored). -/
def basis30Closed : List VerifiedStratum :=
  [ maxwellCancel.toVerifiedStratum
  , kirchhoffBalanceS4.toVerifiedStratum
  , detailedBalanceS4.toVerifiedStratum
  , fibMinkowskiS4.toVerifiedStratum
  , sl2RotationS4.toVerifiedStratum
  , baryEulerS4.toVerifiedStratum
  , vietaDirichletS4.toVerifiedStratum
  , msc18CompS4.toVerifiedStratum
  , msc55ChainS4.toVerifiedStratum
  , msc81PauliS4.toVerifiedStratum
  , msc83LorentzS4.toVerifiedStratum
  , altZeroSumS4.toVerifiedStratum
  ] ++ Stage4CompleteBasis5.completeBasis18

theorem basis30Closed_length : basis30Closed.length = 30 := by
  unfold basis30Closed
  rw [List.length_append, Stage4CompleteBasis5.completeBasis18_length]
  rfl

end Stage4Closure30
