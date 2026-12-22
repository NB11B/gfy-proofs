import DTBRCore
import MSC58_DiscreteExtDeriv
import MSC62_SampleCenteredSum
import MSC76_KirchhoffFlux

namespace Stage3ZeroSumBridge
open DTBRCore

-- Common zero-sum balance invariant: v1 + v2 + v3 = 0 (pairing with constant cochain 1)
abbrev zeroSum3 (v : Int × Int × Int) : Prop := v.1 + v.2.1 + v.2.2 = 0

-- 1. MSC-58: 2-plaquette Stokes boundary sum (shared interior edge cancels)
def stokesVec (e01 e12 e23 e30 e13 : Int) : Int × Int × Int :=
  (e01 + e13 + e30, -e13 + e12 + e23, -(e01 + e12 + e23 + e30))

theorem stokes_zero_sum (e01 e12 e23 e30 e13 : Int) :
    zeroSum3 (stokesVec e01 e12 e23 e30 e13) := by
  unfold zeroSum3 stokesVec; dsimp only
  have hs := MSC58_DiscreteExtDeriv.stokes_2plaquette_cancel e01 e12 e23 e30 e13
  omega

-- 2. MSC-62: Scaled sample residuals (3*x_i - S)
def centeredVec (x1 x2 x3 : Int) : Int × Int × Int :=
  let s := x1 + x2 + x3
  (3 * x1 - s, 3 * x2 - s, 3 * x3 - s)

theorem centered_zero_sum (x1 x2 x3 : Int) :
    zeroSum3 (centeredVec x1 x2 x3) := by
  unfold zeroSum3 centeredVec; dsimp only
  exact MSC62_SampleCenteredSum.centered_sum_zero_3 x1 x2 x3

-- 3. MSC-76: 3-node Kirchhoff closed directed network divergences
def kirchhoffVec (f12 f23 f31 : Int) : Int × Int × Int :=
  (f31 - f12, f12 - f23, f23 - f31)

theorem kirchhoff_zero_sum (f12 f23 f31 : Int) :
    zeroSum3 (kirchhoffVec f12 f23 f31) := by
  unfold zeroSum3 kirchhoffVec; dsimp only
  exact MSC76_KirchhoffFlux.kirchhoff_3node_div_zero f12 f23 f31

-- Non-degeneracy witness: all 3 produce non-zero individual components while summing to 0
theorem zero_sum_nondeg_witness :
    stokesVec 1 2 3 4 5 ≠ (0, 0, 0) ∧
    centeredVec 1 2 9 ≠ (0, 0, 0) ∧
    kirchhoffVec 1 2 4 ≠ (0, 0, 0) := by decide

-- Unified VerifiedStratum: cyclic shift preserves zeroSum3
def rot3 (v : Int × Int × Int) : Int × Int × Int := (v.2.1, v.2.2, v.1)

def zeroSumStratum : VerifiedStratum where
  name := "Stage3_ZeroSum3_Coboundary_Residual_Kirchhoff"
  α := Int × Int × Int
  op := rot3
  inv := zeroSum3
  preserves := fun (a, b, c) h => by
    unfold zeroSum3 at h ⊢
    dsimp only [rot3] at h ⊢; omega
  negWitness := (1, 1, 0)
  negBreaks := by decide

theorem stage3_zero_sum_master
    (e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31 : Int) :
    zeroSum3 (stokesVec e01 e12 e23 e30 e13) ∧
    zeroSum3 (centeredVec x1 x2 x3) ∧
    zeroSum3 (kirchhoffVec f12 f23 f31) ∧
    zeroSumStratum.inv (rot3 (centeredVec x1 x2 x3)) :=
  ⟨ stokes_zero_sum e01 e12 e23 e30 e13
  , centered_zero_sum x1 x2 x3
  , kirchhoff_zero_sum f12 f23 f31
  , zeroSumStratum.preserves _ (centered_zero_sum x1 x2 x3)
  ⟩

end Stage3ZeroSumBridge
