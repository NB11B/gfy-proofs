import DTBRCore
import MSC35_DiscreteHeatMax
import MSC44_DiscreteRadon
import MSC57_BarySubdivEuler
import MSC92_SIRPopInvariant

namespace Stage3ConservationFoldBridge
open DTBRCore

-- Common redistribution carrier: DTBR4 Omega conservation
def omega4 (w : DTBR4) : Int := w.w0 + w.w1 + w.w2 + w.w3

-- 1. MSC-57: Barycentric subdivision delta (V+6, E-12, F+6) preserves alternating Euler sum
def barySubdiv (w : DTBR4) : DTBR4 := ⟨w.w0 + 6, w.w1 - 12, w.w2 + 6, w.w3⟩

def msc57EulerStratum : VerifiedStratum where
  name := "MSC57_BarySubdiv_Euler_Omega"
  α := DTBR4
  op := barySubdiv
  inv := fun w => omega4 w = 2
  preserves := fun w hw => by
    unfold omega4 at hw ⊢
    dsimp only [barySubdiv]; omega
  negWitness := ⟨4, -6, 5, 0⟩
  negBreaks := by decide

-- 2. MSC-92: Discrete SIR epidemic step preserves total population S+I+R (+ reserved lane)
def sirStep (inf rec : Int) (w : DTBR4) : DTBR4 :=
  ⟨w.w0 - inf, w.w1 + inf - rec, w.w2 + rec, w.w3⟩

def msc92SIRStratum : VerifiedStratum where
  name := "MSC92_SIR_Pop_Omega"
  α := DTBR4
  op := sirStep 2 1
  inv := fun w => omega4 w = 100
  preserves := fun w hw => by
    unfold omega4 at hw ⊢
    dsimp only [sirStep]
    have hs := MSC92_SIRPopInvariant.sir_total_pop_conserved w.w0 w.w1 w.w2 2 1
    omega
  negWitness := ⟨90, 5, 4, 0⟩
  negBreaks := by decide

-- Unified conservation master tying MSC 35 × 44 × 57 × 92 together
theorem stage3_conservation_fold_master
    (ul uc ur uNext M a b c d v e f s i r inf rec : Int)
    (hupd : 4 * uNext = ul + 2 * uc + ur)
    (hl : ul ≤ M) (hc : uc ≤ M) (hr : ur ≤ M) :
    uNext ≤ M ∧
    (a + b) + (c + d) = (a + c) + (b + d) ∧
    (v + 6) - (e + 12) + (f + 6) = v - e + f ∧
    (s - inf) + (i + inf - rec) + (r + rec) = s + i + r ∧
    omega4 (sirStep inf rec (barySubdiv ⟨s, i, r, 0⟩)) = s + i + r :=
  ⟨ MSC35_DiscreteHeatMax.heat_1d_preserves_ub ul uc ur uNext M hupd hl hc hr
  , MSC44_DiscreteRadon.radon_2x2_mass_invariant a b c d
  , MSC57_BarySubdivEuler.bary_subdiv_2simplex_euler v e f
  , MSC92_SIRPopInvariant.sir_total_pop_conserved s i r inf rec
  , by unfold omega4 sirStep barySubdiv; dsimp only; omega
  ⟩

def conservationStrata2 : List VerifiedStratum := [msc57EulerStratum, msc92SIRStratum]
theorem conservation_strata_count : conservationStrata2.length = 2 := rfl

end Stage3ConservationFoldBridge
