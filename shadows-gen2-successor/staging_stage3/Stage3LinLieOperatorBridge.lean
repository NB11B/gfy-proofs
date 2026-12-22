import DTBRCore
import MSC15_DiagMat3Trace
import MSC17_LieJacobi2x2
import MSC22_SL2ZClosure
import MSC47_AdjointInvol

namespace Stage3LinLieOperatorBridge
open DTBRCore

-- Non-trivial non-commuting Lie bracket witness (not degenerate zero!)
def matE11 : MSC17_LieJacobi2x2.M2 := ⟨1, 0, 0, 0⟩
def matE12 : MSC17_LieJacobi2x2.M2 := ⟨0, 1, 0, 0⟩
def slShear : MSC22_SL2ZClosure.S2 := ⟨1, 1, 0, 1⟩
def slLower : MSC22_SL2ZClosure.S2 := ⟨1, 0, 1, 1⟩

theorem nondeg_lie_and_sl2_witness :
    MSC17_LieJacobi2x2.lieB matE11 matE12 = ⟨0, 1, 0, 0⟩ ∧
    MSC17_LieJacobi2x2.lieB matE11 matE12 ≠ ⟨0, 0, 0, 0⟩ ∧
    MSC22_SL2ZClosure.det slShear = 1 ∧
    MSC22_SL2ZClosure.det slLower = 1 ∧
    MSC22_SL2ZClosure.mul slShear slLower ≠ MSC22_SL2ZClosure.mul slLower slShear := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have := congrArg MSC22_SL2ZClosure.S2.a h
  dsimp only [MSC22_SL2ZClosure.mul, slShear, slLower] at this
  omega

-- 1. MSC-15: 3x3 diagonal matrix determinant preservation under scaling by unit (-1, -1, 1)
def unitDiag3 : Int × Int × Int := (-1, -1, 1)

def msc15Stratum : VerifiedStratum where
  name := "MSC15_Diag3_UnitDet"
  α := Int × Int × Int
  op := fun x => MSC15_DiagMat3Trace.mulDiag3 unitDiag3 x
  inv := fun x => MSC15_DiagMat3Trace.detDiag3 x = 6
  preserves := fun x hx => by
    rw [MSC15_DiagMat3Trace.diag3_det_mul]
    have hu : MSC15_DiagMat3Trace.detDiag3 unitDiag3 = 1 := by decide
    rw [hu, hx]; decide
  negWitness := (1, 1, 1)
  negBreaks := by decide

-- 2. MSC-22: SL(2,Z) shear preserves determinant = 1
def msc22Stratum : VerifiedStratum where
  name := "MSC22_SL2Z_Shear"
  α := MSC22_SL2ZClosure.S2
  op := fun m => MSC22_SL2ZClosure.mul slShear m
  inv := fun m => MSC22_SL2ZClosure.det m = 1
  preserves := fun m hm => MSC22_SL2ZClosure.sl2_mul_closed slShear m (by decide) hm
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

-- 3. MSC-47: Non-symmetric shear operator has distinct transpose adjoint
theorem adjoint_non_symmetric_witness :
    MSC47_AdjointInvol.matVec 1 1 0 1 (0, 1) ≠ MSC47_AdjointInvol.matVec 1 0 1 1 (0, 1) := by
  decide

-- Unified bridge tying MSC 15 × 17 × 22 × 47 together
theorem bridge_lin_lie_sl2_adjoint
    (d1 d2 : Int × Int × Int)
    (x y z : MSC17_LieJacobi2x2.M2)
    (s1 s2 : MSC22_SL2ZClosure.S2) (h1 : MSC22_SL2ZClosure.det s1 = 1) (h2 : MSC22_SL2ZClosure.det s2 = 1)
    (a b c d : Int) (u v : Int × Int) :
    MSC15_DiagMat3Trace.detDiag3 (MSC15_DiagMat3Trace.mulDiag3 d1 d2) =
      MSC15_DiagMat3Trace.detDiag3 d1 * MSC15_DiagMat3Trace.detDiag3 d2 ∧
    MSC17_LieJacobi2x2.mAdd
      (MSC17_LieJacobi2x2.mAdd (MSC17_LieJacobi2x2.lieB x (MSC17_LieJacobi2x2.lieB y z))
                               (MSC17_LieJacobi2x2.lieB y (MSC17_LieJacobi2x2.lieB z x)))
      (MSC17_LieJacobi2x2.lieB z (MSC17_LieJacobi2x2.lieB x y)) = ⟨0, 0, 0, 0⟩ ∧
    MSC22_SL2ZClosure.det (MSC22_SL2ZClosure.mul s1 s2) = 1 ∧
    MSC47_AdjointInvol.dot2 (MSC47_AdjointInvol.matVec a b c d u) v =
      MSC47_AdjointInvol.dot2 u (MSC47_AdjointInvol.matVec a c b d v) :=
  ⟨ MSC15_DiagMat3Trace.diag3_det_mul d1 d2
  , MSC17_LieJacobi2x2.lie_jacobi x y z
  , MSC22_SL2ZClosure.sl2_mul_closed s1 s2 h1 h2
  , MSC47_AdjointInvol.adjoint_transpose_2x2 a b c d u v
  ⟩

def linLieStrata2 : List VerifiedStratum := [msc15Stratum, msc22Stratum]

theorem lin_lie_strata_count : linLieStrata2.length = 2 := rfl

theorem stage3_lin_lie_operator_master
    (x y z : MSC17_LieJacobi2x2.M2) (a b c d : Int) (u v : Int × Int) :
    linLieStrata2.length = 2 ∧
    MSC17_LieJacobi2x2.lieB matE11 matE12 ≠ ⟨0, 0, 0, 0⟩ ∧
    MSC17_LieJacobi2x2.mAdd
      (MSC17_LieJacobi2x2.mAdd (MSC17_LieJacobi2x2.lieB x (MSC17_LieJacobi2x2.lieB y z))
                               (MSC17_LieJacobi2x2.lieB y (MSC17_LieJacobi2x2.lieB z x)))
      (MSC17_LieJacobi2x2.lieB z (MSC17_LieJacobi2x2.lieB x y)) = ⟨0, 0, 0, 0⟩ ∧
    MSC47_AdjointInvol.dot2 (MSC47_AdjointInvol.matVec a b c d u) v =
      MSC47_AdjointInvol.dot2 u (MSC47_AdjointInvol.matVec a c b d v) := by
  have hb := bridge_lin_lie_sl2_adjoint unitDiag3 unitDiag3 x y z slShear slLower (by decide) (by decide) a b c d u v
  exact ⟨lin_lie_strata_count, nondeg_lie_and_sl2_witness.2.1, hb.2.1, hb.2.2.2⟩

end Stage3LinLieOperatorBridge
