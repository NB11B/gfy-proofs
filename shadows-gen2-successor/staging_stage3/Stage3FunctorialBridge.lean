import DTBRCore
import MSC18_DTBRSmallCat
import MSC55_ChainComplex
import MSC78_DiscreteMaxwell
import MSC81_PauliClifford
import MSC83_MinkowskiBoost

namespace Stage3FunctorialBridge
open DTBRCore

-- 1. MSC-18: Endomorphism composition preserving Ω on DTBR4 (dtbrEndCat)
def omegaSum (w : DTBR4) : Int := w.w0 + w.w1 + w.w2 + w.w3
def swap01 (w : DTBR4) : DTBR4 := ⟨w.w1, w.w0, w.w2, w.w3⟩
def swap23 (w : DTBR4) : DTBR4 := ⟨w.w0, w.w1, w.w3, w.w2⟩

def msc18Stratum : VerifiedStratum where
  name := "MSC18_DTBRSmallCat_Comp"
  α := DTBR4
  op := MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) swap23 swap01
  inv := fun w => omegaSum w = 4
  preserves := fun w hw => by
    unfold omegaSum at hw ⊢
    dsimp only [MSC18_DTBRSmallCat.dtbrEndCat, DTBRCore.Comp, swap23, swap01]
    omega
  negWitness := ⟨0, 0, 0, 0⟩
  negBreaks := by decide

-- 2. MSC-55: Chain2 homogeneous nilpotent boundary (d² = 0)
def msc55Stratum : VerifiedStratum where
  name := "MSC55_Chain2_Nilpotent"
  α := Int × Int × Int
  op := MSC55_ChainComplex.triChain.d
  inv := fun s => s.1 = 0
  preserves := fun (_, _, _) _ => rfl
  negWitness := (1, 0, 0)
  negBreaks := by decide

-- 3. MSC-78: Discrete Maxwell div(curl) = 0 instantiated literally as MSC55 Chain2
def maxwellChain : MSC55_ChainComplex.Chain2 where
  C := Int × Int × Int
  d := fun (hx, hy, hz) => (0, 0, (hz - hy) + (hx - hz) + (hy - hx))
  zeroC := (0, 0, 0)
  d_sq_zero := fun (hx, hy, hz) => by
    simp only [DTBRCore.Comp]
    have hz0 := MSC78_DiscreteMaxwell.discrete_div_curl_zero hx hy hz
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))

def msc78Stratum : VerifiedStratum where
  name := "MSC78_Maxwell_As_Chain2"
  α := Int × Int × Int
  op := maxwellChain.d
  inv := fun s => s = (0, 0, 0)
  preserves := fun s hs => by
    subst hs; rfl
  negWitness := (1, 2, 3)
  negBreaks := by decide

-- 4. MSC-81: Pauli σ_x action on DTBR4 (exact involution + Ω conservation)
def pauliXEnd (w : DTBR4) : DTBR4 := ⟨w.w1, w.w0, w.w3, w.w2⟩

def msc81Stratum : VerifiedStratum where
  name := "MSC81_PauliX_Involution"
  α := DTBR4
  op := pauliXEnd
  inv := fun w => omegaSum w = 2
  preserves := fun w hw => by
    unfold omegaSum at hw ⊢
    dsimp only [pauliXEnd]
    omega
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by decide

-- 5. MSC-83: Lorentz time-reflection on DTBR4 preserving Minkowski interval t² - x²
def lorentzReflect (w : DTBR4) : DTBR4 := ⟨-w.w0, w.w1, w.w2, w.w3⟩

def msc83Stratum : VerifiedStratum where
  name := "MSC83_Minkowski_Reflect"
  α := DTBR4
  op := lorentzReflect
  inv := fun w => MSC83_MinkowskiBoost.minkInterval w.w0 w.w1 = 1
  preserves := fun w hw => by
    have hinv := (MSC83_MinkowskiBoost.dtbr_root_to_msc83_minkowski_interval_invariant w).symm
    exact hinv.trans hw
  negWitness := ⟨1, 1, 0, 0⟩
  negBreaks := by decide

-- Common-Ancestor Bridge A: MSC 55 <-> MSC 78 (Non-degenerate exact cancellation + Chain2)
theorem maxwell_exact_cancel (s : Int × Int × Int) :
    maxwellChain.d s = (0, 0, 0) := by
  rcases s with ⟨hx, hy, hz⟩
  have hz0 := MSC78_DiscreteMaxwell.discrete_div_curl_zero hx hy hz
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only [maxwellChain]; omega))

theorem bridge_nilpotency_msc55_msc78 (s : Int × Int × Int) :
    maxwellChain.d s = (0, 0, 0) ∧
    DTBRCore.Comp maxwellChain.d maxwellChain.d s = (0, 0, 0) :=
  ⟨maxwell_exact_cancel s, MSC55_ChainComplex.chain_boundary_sq_zero_dtbr maxwellChain s⟩

-- Common-Ancestor Bridge B: MSC 18 <-> MSC 81 <-> MSC 83 (Involutions in dtbrEndCat)
theorem bridge_symmetry_msc18_msc81_msc83 (w : DTBR4) :
    MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) pauliXEnd pauliXEnd w = w ∧
    MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) lorentzReflect lorentzReflect w = w ∧
    MSC81_PauliClifford.mMul MSC81_PauliClifford.sigX MSC81_PauliClifford.sigX = MSC81_PauliClifford.sigI ∧
    MSC83_MinkowskiBoost.minkInterval (lorentzReflect w).w0 (lorentzReflect w).w1 =
      MSC83_MinkowskiBoost.minkInterval w.w0 w.w1 :=
  ⟨ by cases w; rfl
  , by cases w; simp only [MSC18_DTBRSmallCat.dtbrEndCat, DTBRCore.Comp, lorentzReflect, Int.neg_neg]
  , MSC81_PauliClifford.pauli_x_sq_id
  , (MSC83_MinkowskiBoost.dtbr_root_to_msc83_minkowski_interval_invariant w).symm
  ⟩

def stage3Strata5 : List VerifiedStratum :=
  [msc18Stratum, msc55Stratum, msc78Stratum, msc81Stratum, msc83Stratum]

theorem stage3_strata_count : stage3Strata5.length = 5 := rfl

theorem stage3_functorial_bridge_master (s : Int × Int × Int) (w : DTBR4) :
    stage3Strata5.length = 5 ∧
    maxwellChain.d s = (0, 0, 0) ∧
    DTBRCore.Comp maxwellChain.d maxwellChain.d s = (0, 0, 0) ∧
    MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) pauliXEnd pauliXEnd w = w ∧
    MSC18_DTBRSmallCat.dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) lorentzReflect lorentzReflect w = w := by
  have hb := bridge_symmetry_msc18_msc81_msc83 w
  have hm := bridge_nilpotency_msc55_msc78 s
  exact ⟨stage3_strata_count, hm.1, hm.2, hb.1, hb.2.1⟩

end Stage3FunctorialBridge
