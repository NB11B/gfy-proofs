import DTBRCore
import MinedFam87
import MSC57_BarySubdivEuler

/-!
# Stage3ManhattanEulerBridge (WL #13: MinedFam87 × MSC 57)

Embeds the 2-simplex face vector `(v, e, f, 0)` in `DTBR4` and proves that one
barycentric subdivision step `(v+6, e+12, f+6, 0)` is an exact `MinedFam87.l1`
step of distance `24` while preserving the Euler characteristic `v - e + f`.
-/

namespace Stage3ManhattanEulerBridge

open DTBRCore

/-- Barycentric 2-simplex subdivision lifted to `DTBR4`. -/
def baryStep4 (x : DTBR4) : DTBR4 :=
  ⟨x.w0 + 6, x.w1 + 12, x.w2 + 6, x.w3⟩

/-- Alternating Euler characteristic on `DTBR4` face vectors `(v, e, f, _)`. -/
abbrev euler4 (x : DTBR4) : Int := x.w0 - x.w1 + x.w2

/-- Barycentric subdivision preserves `euler4` directly via `MSC57_BarySubdivEuler`. -/
theorem baryStep4_preserves_euler (x : DTBR4) :
    euler4 (baryStep4 x) = euler4 x := by
  exact MSC57_BarySubdivEuler.bary_subdiv_2simplex_euler x.w0 x.w1 x.w2

/-- One barycentric subdivision step has exact `MinedFam87.l1` Manhattan displacement `24`. -/
theorem baryStep4_l1_eq_24 (x : DTBR4) :
    MinedFam87.l1 x (baryStep4 x) = 24 := by
  cases x
  unfold baryStep4 MinedFam87.l1 MinedFam87.absI
  dsimp only
  omega

/-- Barycentric subdivision is a `MinedFam87.l1` isometry across any two face vectors. -/
theorem baryStep4_isometry (x y : DTBR4) :
    MinedFam87.l1 (baryStep4 x) (baryStep4 y) = MinedFam87.l1 x y := by
  simpa [baryStep4, Int.add_zero] using MinedFam87.l1_shift_inv ⟨6, 12, 6, 0⟩ x y

/-- Non-degenerate `DTBRCore.VerifiedStratum` preserving tetrahedral Euler characteristic `χ = 2`. -/
def manhattanEulerStratum : VerifiedStratum where
  name := "Stage3_WL13_ManhattanEuler_MinedFam87_MSC57"
  α := DTBR4
  op := baryStep4
  inv := fun x => euler4 x = 2 ∧ 0 ≤ x.w0 ∧ 0 ≤ x.w1 ∧ 0 ≤ x.w2
  preserves := fun x ⟨he, h0, h1, h2⟩ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [baryStep4_preserves_euler x, he]
    · unfold baryStep4; dsimp only; omega
    · unfold baryStep4; dsimp only; omega
    · unfold baryStep4; dsimp only; omega
  negWitness := ⟨4, 6, 3, 0⟩
  negBreaks := by decide

end Stage3ManhattanEulerBridge
