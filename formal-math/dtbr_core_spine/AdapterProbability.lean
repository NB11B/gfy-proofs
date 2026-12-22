import DTBRCore

/-!
# AdapterProbability — Zero-Float Discrete Probability on `Δ³` (`DTBRCore.DTBR4`) (Pillar 4)

Interprets non-negative `DTBR4` weights `(w0, w1, w2, w3)` with `Ω = w0 + w1 + w2 + w3`
as an exact 4-state probability distribution! Proves Markov's inequality and exact
cleared-denominator Variance Non-Negativity (`Ω · E[X²] - (E[X])² ≥ 0`) universally over `Int`!
-/

namespace AdapterProbability

open DTBRCore

def omega (w : DTBR4) : Int := w.w0 + w.w1 + w.w2 + w.w3

def expNum (x w : DTBR4) : Int :=
  x.w0 * w.w0 + x.w1 * w.w1 + x.w2 * w.w2 + x.w3 * w.w3

def expSqNum (x w : DTBR4) : Int :=
  x.w0 * x.w0 * w.w0 + x.w1 * x.w1 * w.w1 + x.w2 * x.w2 * w.w2 + x.w3 * x.w3 * w.w3

def tailMass (a : Int) (x w : DTBR4) : Int :=
  (if a ≤ x.w0 then w.w0 else 0) +
  (if a ≤ x.w1 then w.w1 else 0) +
  (if a ≤ x.w2 then w.w2 else 0) +
  (if a ≤ x.w3 then w.w3 else 0)

-- Cleared-denominator Markov's Inequality on Δ³ (zero floats!)
theorem markov_inequality_dtbr4 (a : Int) (x w : DTBR4)
    (hx0 : 0 ≤ x.w0) (hx1 : 0 ≤ x.w1) (hx2 : 0 ≤ x.w2) (hx3 : 0 ≤ x.w3)
    (hw0 : 0 ≤ w.w0) (hw1 : 0 ≤ w.w1) (hw2 : 0 ≤ w.w2) (hw3 : 0 ≤ w.w3) :
    a * tailMass a x w ≤ expNum x w := by
  have term : ∀ xi wi : Int, 0 ≤ xi → 0 ≤ wi → a * (if a ≤ xi then wi else 0) ≤ xi * wi := by
    intro xi wi hxi hwi
    split
    · rename_i hax
      exact Int.mul_le_mul_of_nonneg_right hax hwi
    · simp only [Int.mul_zero]
      exact Int.mul_nonneg hxi hwi
  unfold tailMass expNum
  have t0 := term x.w0 w.w0 hx0 hw0
  have t1 := term x.w1 w.w1 hx1 hw1
  have t2 := term x.w2 w.w2 hx2 hw2
  have t3 := term x.w3 w.w3 hx3 hw3
  grind

-- Exact cleared-denominator Variance Non-Negativity (Lagrange/Cauchy-Schwarz identity on Δ³!)
theorem variance_nonneg_dtbr4 (x w : DTBR4)
    (hw0 : 0 ≤ w.w0) (hw1 : 0 ≤ w.w1) (hw2 : 0 ≤ w.w2) (hw3 : 0 ≤ w.w3) :
    0 ≤ omega w * expSqNum x w - expNum x w * expNum x w := by
  have sq_nonneg : ∀ a b : Int, 0 ≤ (a - b) * (a - b) := by
    intro a b
    by_cases h : 0 ≤ a - b
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -(a - b) := by omega
      have := Int.mul_nonneg hneg hneg
      grind
  have lagrange :
      omega w * expSqNum x w - expNum x w * expNum x w =
      w.w0 * w.w1 * ((x.w0 - x.w1) * (x.w0 - x.w1)) +
      w.w0 * w.w2 * ((x.w0 - x.w2) * (x.w0 - x.w2)) +
      w.w0 * w.w3 * ((x.w0 - x.w3) * (x.w0 - x.w3)) +
      w.w1 * w.w2 * ((x.w1 - x.w2) * (x.w1 - x.w2)) +
      w.w1 * w.w3 * ((x.w1 - x.w3) * (x.w1 - x.w3)) +
      w.w2 * w.w3 * ((x.w2 - x.w3) * (x.w2 - x.w3)) := by
    cases x; cases w
    simp only [omega, expSqNum, expNum]
    grind
  rw [lagrange]
  have p01 : 0 ≤ w.w0 * w.w1 * ((x.w0 - x.w1) * (x.w0 - x.w1)) := Int.mul_nonneg (Int.mul_nonneg hw0 hw1) (sq_nonneg _ _)
  have p02 : 0 ≤ w.w0 * w.w2 * ((x.w0 - x.w2) * (x.w0 - x.w2)) := Int.mul_nonneg (Int.mul_nonneg hw0 hw2) (sq_nonneg _ _)
  have p03 : 0 ≤ w.w0 * w.w3 * ((x.w0 - x.w3) * (x.w0 - x.w3)) := Int.mul_nonneg (Int.mul_nonneg hw0 hw3) (sq_nonneg _ _)
  have p12 : 0 ≤ w.w1 * w.w2 * ((x.w1 - x.w2) * (x.w1 - x.w2)) := Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (sq_nonneg _ _)
  have p13 : 0 ≤ w.w1 * w.w3 * ((x.w1 - x.w3) * (x.w1 - x.w3)) := Int.mul_nonneg (Int.mul_nonneg hw1 hw3) (sq_nonneg _ _)
  have p23 : 0 ≤ w.w2 * w.w3 * ((x.w2 - x.w3) * (x.w2 - x.w3)) := Int.mul_nonneg (Int.mul_nonneg hw2 hw3) (sq_nonneg _ _)
  omega

-- Negative control: dropping non-negativity of weights breaks Markov's inequality!
theorem markov_fails_with_negative_weight :
    let x : DTBR4 := ⟨2, 0, 0, 0⟩
    let w : DTBR4 := ⟨-1, 0, 0, 0⟩
    ¬ (1 * tailMass 1 x w ≤ expNum x w) := by
  decide

def probStratum : VerifiedStratum where
  name := "dtbr4_nonneg_simplex_prob"
  α := DTBR4
  op := fun s => ⟨s.w0, s.w1, s.w2, s.w3⟩
  inv := fun s => 0 ≤ s.w0 ∧ 0 ≤ s.w1 ∧ 0 ≤ s.w2 ∧ 0 ≤ s.w3
  preserves := fun _ h => h
  negWitness := ⟨-1, 0, 0, 0⟩
  negBreaks := by
    intro ⟨h, _⟩
    exact absurd h (by decide)

end AdapterProbability
