import DTBRCore
import Stage3SuperCapstone17
import Stage3FigurateGaussBonnetBridge
import Stage3PythagKeyBoundBridge
import Stage3FarkasDualBridge
import Stage3FibCassiniBridge

namespace Stage3SuperCapstone21
open DTBRCore

def stage3AllStrata21 : List VerifiedStratum :=
  Stage3SuperCapstone17.stage3AllStrata17 ++
  [ Stage3FigurateGaussBonnetBridge.figGaussBonnetStratum
  , Stage3PythagKeyBoundBridge.pythagKeyStratum
  , Stage3FarkasDualBridge.farkasDualStratum
  , Stage3FibCassiniBridge.fibCassiniStratum
  ]

theorem stage3_all_21_strata_count : stage3AllStrata21.length = 21 := rfl

theorem stage3_super_capstone_21_master
    (v m n k : Nat) (hpy : Stage3PythagKeyBoundBridge.pythC m n ≤ 2 ^ k)
    (x y s : Int) :
    stage3AllStrata21.length = 21 ∧
    Stage3FigurateGaussBonnetBridge.defectSum (v + 2) =
      Stage3FigurateGaussBonnetBridge.defectSum v + 6 ∧
    Stage3PythagKeyBoundBridge.pythB m n ≤ 2 ^ k ∧
    MinedFam146.specQuad (x + s) (y + s) = MinedFam146.specQuad x y ∧
    MinedFam143.specTrace = 20 :=
  ⟨ stage3_all_21_strata_count
  , Stage3FigurateGaussBonnetBridge.defect_shift_by_face v
  , Stage3PythagKeyBoundBridge.pyth_leg_le_keyspace m n k hpy
  , MinedFam146.t5_shift_inv s x y
  , MinedFam143.t1_trace_eq
  ⟩

end Stage3SuperCapstone21
