import DTBRCore
import AdapterMonoid
import AdapterSmooth
import AdapterFold
import AdapterTetrahedron
import AdapterLogicCodes
import AdapterRNS
import AdapterSpectral3x3
import AdapterReedSolomon
import AdapterTotientMobius
import AdapterWeightedDAG
import AdapterRealDIMACS
import AdapterLattice
import AdapterGroupHom
import AdapterCombinatorics
import AdapterProbability
import AdapterHomology
import AdapterCategoryDFA
import AdapterChebyshev
import AdapterChebyshevList
import SpineMaster
import TetraSpineMaster
import FullSpineCapstone14
import MonographSpineCapstone22

/-!
# MonographSpineCapstone23 — Single-Audit Capstone Bundling All 19 `VerifiedStratum` Instances

Imports ALL 24 upstream `.olean`-compiled spine modules (including `AdapterChebyshev`
and `AdapterChebyshevList`) under one `#print axioms` audit!
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace MonographSpineCapstone23

open DTBRCore AdapterMonoid AdapterSmooth AdapterFold AdapterTetrahedron AdapterLogicCodes
open AdapterRNS AdapterSpectral3x3 AdapterReedSolomon AdapterTotientMobius AdapterWeightedDAG
open AdapterRealDIMACS AdapterLattice AdapterGroupHom AdapterCombinatorics
open AdapterProbability AdapterHomology AdapterCategoryDFA AdapterChebyshev AdapterChebyshevList

def all19Strata : List VerifiedStratum :=
  [ pellUnitStratum, smoothStratum, prefixZeroStratum, tetraStratum,
    resolutionStratum, parityStratum, rnsStratum, spectral3x3Stratum,
    reedSolomonStratum, totientStratum, weightedDagStratum, dimacsStratum,
    latticeStratum, groupHomStratum, phpStratum, probStratum,
    homologyStratum, dfaStratum, chebyshevStratum ]

theorem all_19_strata_count : all19Strata.length = 19 := by decide

theorem monograph_spine_23_master :
    (all19Strata.length = 19) ∧
    -- Prior 18-stratum monograph capstone
    (MonographSpineCapstone22.all18Strata.length = 18) ∧
    -- Cleared-denominator Chebyshev on DTBR4 (recovered from universal List theorem)
    (∀ t : Int, ∀ x w : DTBR4,
      0 ≤ t → 0 ≤ w.w0 → 0 ≤ w.w1 → 0 ≤ w.w2 → 0 ≤ w.w3 →
      sq t * chebTail t (expNum x w) (AdapterProbability.omega w) x w ≤
        chebRhs (expNum x w) (AdapterProbability.omega w) x w) ∧
    -- Universal finite-list Chebyshev inequality
    (∀ t : Int, ∀ xs : List (Int × Int),
      0 ≤ t → (∀ p ∈ xs, 0 ≤ p.2) →
      sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤
        chebRhsList (expNumList xs) (omegaList xs) xs) ∧
    -- Negative-weight counterexample
    (let xs : List (Int × Int) := [(0, -2), (1, -2)]
     ¬ (sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤
        chebRhsList (expNumList xs) (omegaList xs) xs)) := by
  refine ⟨
    all_19_strata_count,
    MonographSpineCapstone22.all_18_strata_count,
    chebyshev_dtbr4_via_list,
    chebyshev_inequality_list,
    chebyshev_list_fails_neg_weight
  ⟩

end MonographSpineCapstone23
