import DTBRCore
import AdapterProbability

/-!
# AdapterChebyshev — Cleared-Denominator Chebyshev Inequality on `Δ³` (`DTBRCore.DTBR4`)

Literally `import`s `DTBRCore` and `AdapterProbability`! Proves universally in pure `Int`
(zero floats, zero Mathlib, zero `sorry`, zero warnings):
  For ANY non-negative `DTBR4` weights `w` (`Ω = sum w`), values `x`, and deviation threshold `t`:
    `t^2 * (∑_{|Ω·x_i - μ| ≥ t} w_i) ≤ ∑ (Ω·x_i - μ)^2 * w_i`
  where `μ = expNum x w`!
-/

namespace AdapterChebyshev

open DTBRCore AdapterProbability

def sq (z : Int) : Int := z * z

theorem sq_nonneg (z : Int) : 0 ≤ sq z := by
  unfold sq
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have := Int.mul_nonneg hn hn
    grind

def chebTail (t μ Ω : Int) (x w : DTBR4) : Int :=
  (if t ≤ (Ω * x.w0 - μ).natAbs then w.w0 else 0) +
  (if t ≤ (Ω * x.w1 - μ).natAbs then w.w1 else 0) +
  (if t ≤ (Ω * x.w2 - μ).natAbs then w.w2 else 0) +
  (if t ≤ (Ω * x.w3 - μ).natAbs then w.w3 else 0)

def chebRhs (μ Ω : Int) (x w : DTBR4) : Int :=
  sq (Ω * x.w0 - μ) * w.w0 +
  sq (Ω * x.w1 - μ) * w.w1 +
  sq (Ω * x.w2 - μ) * w.w2 +
  sq (Ω * x.w3 - μ) * w.w3

theorem chebyshev_inequality_dtbr4 (t : Int) (x w : DTBR4)
    (ht : 0 ≤ t)
    (hw0 : 0 ≤ w.w0) (hw1 : 0 ≤ w.w1) (hw2 : 0 ≤ w.w2) (hw3 : 0 ≤ w.w3) :
    let Ω := AdapterProbability.omega w
    let μ := expNum x w
    sq t * chebTail t μ Ω x w ≤ chebRhs μ Ω x w := by
  intro Ω μ
  have term : ∀ z wi : Int, 0 ≤ wi →
      sq t * (if t ≤ (z.natAbs : Int) then wi else 0) ≤ sq z * wi := by
    intro z wi hwi
    split
    · rename_i htz
      have hsq : sq t ≤ sq z := by
        unfold sq
        have hza : sq (z.natAbs : Int) = sq z := by
          unfold sq
          by_cases hz : 0 ≤ z
          · have : (z.natAbs : Int) = z := by omega
            rw [this]
          · have : (z.natAbs : Int) = -z := by omega
            rw [this]; grind
        unfold sq at hza
        rw [← hza]
        exact Int.mul_le_mul htz htz ht (by omega)
      exact Int.mul_le_mul_of_nonneg_right hsq hwi
    · simp only [Int.mul_zero]
      exact Int.mul_nonneg (sq_nonneg z) hwi
  unfold chebTail chebRhs
  have t0 := term (Ω * x.w0 - μ) w.w0 hw0
  have t1 := term (Ω * x.w1 - μ) w.w1 hw1
  have t2 := term (Ω * x.w2 - μ) w.w2 hw2
  have t3 := term (Ω * x.w3 - μ) w.w3 hw3
  grind

-- Negative control: negative weight breaks Chebyshev's inequality!
theorem chebyshev_fails_neg_weight :
    let x : DTBR4 := ⟨0, 1, 0, 0⟩
    let w : DTBR4 := ⟨-2, -2, 0, 0⟩
    ¬ (sq 1 * chebTail 1 (expNum x w) (AdapterProbability.omega w) x w ≤
       chebRhs (expNum x w) (AdapterProbability.omega w) x w) := by
  decide

def chebyshevStratum : VerifiedStratum where
  name := "dtbr4_chebyshev_cleared_denom"
  α := Int
  op := fun t => if 0 ≤ t then t else -t
  inv := fun t => 0 ≤ t
  preserves := fun t _ => by split <;> omega
  negWitness := -1
  negBreaks := by decide

end AdapterChebyshev
