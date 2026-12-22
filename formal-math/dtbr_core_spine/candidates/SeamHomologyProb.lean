import DTBRCore
import AdapterHomology
import AdapterProbability

/-!
# SeamHomologyProb — Cross-Seam Bridge: Pillar 5 (Simplicial Homology) × Pillar 4 (Probability on Δ³)

Literally `import`s `DTBRCore`, `AdapterHomology`, and `AdapterProbability`.
Pairs topological chain-complex nilpotency (`∂² = 0`, `χ(Δ³) = 1`, `χ(∂Δ³) = 2`) with
zero-float cleared-denominator Markov & variance non-negativity on the exact same `DTBR4` carrier,
plus machine-checked negative controls on both sides.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace SeamHomologyProb

open DTBRCore AdapterHomology AdapterProbability

theorem homology_and_prob_on_delta3 :
    (∀ f : DTBR4, d1 (d2 f) = ⟨0, 0, 0, 0⟩) ∧
    (∀ t : Int, d2 (d3 t) = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    ((4 : Int) - 6 + 4 - 1 = 1 ∧ (4 : Int) - 6 + 4 = 2) ∧
    (∀ a : Int, ∀ x w : DTBR4,
      0 ≤ x.w0 → 0 ≤ x.w1 → 0 ≤ x.w2 → 0 ≤ x.w3 →
      0 ≤ w.w0 → 0 ≤ w.w1 → 0 ≤ w.w2 → 0 ≤ w.w3 →
      a * tailMass a x w ≤ expNum x w) ∧
    (∀ x w : DTBR4,
      0 ≤ w.w0 → 0 ≤ w.w1 → 0 ≤ w.w2 → 0 ≤ w.w3 →
      0 ≤ AdapterProbability.omega w * expSqNum x w - expNum x w * expNum x w) :=
  ⟨d1_comp_d2_eq_zero,
   d2_comp_d3_eq_zero,
   ⟨euler_char_tetra_solid, euler_char_tetra_boundary⟩,
   markov_inequality_dtbr4,
   variance_nonneg_dtbr4⟩

theorem seam_homology_prob_both_neg_controls :
    (d2 (badD3 1) ≠ ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (¬ (1 * tailMass 1 ⟨2, 0, 0, 0⟩ ⟨-1, 0, 0, 0⟩ ≤ expNum ⟨2, 0, 0, 0⟩ ⟨-1, 0, 0, 0⟩)) :=
  ⟨bad_unsigned_d2_d3_nonzero, markov_fails_with_negative_weight⟩

def seamHomologyProbStratum : VerifiedStratum where
  name := "seam_homology_prob_delta3"
  α := Int
  op := fun t => d2 (d3 t) |>.e01
  inv := fun z => z = 0
  preserves := fun t _ => by simp [d2, d3]; omega
  negWitness := 1
  negBreaks := by decide

end SeamHomologyProb
