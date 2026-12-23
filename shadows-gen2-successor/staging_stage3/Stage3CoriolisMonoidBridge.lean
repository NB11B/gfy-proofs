import DTBRCore
import AdapterMonoid
import MSC86_CoriolisZeroWork

/-!
# Stage3CoriolisMonoidBridge (WL #14: AdapterMonoid × MSC 86)

Pairs the skew-symmetric Coriolis zero-work law (`MSC86_CoriolisZeroWork`) with
`AdapterMonoid.mat2Monoid`: unit-circle rotations `⟨c, -s, s, c⟩` satisfy
`mat2Monoid.norm = c² + s² = 1` (so they preserve `det2` via `mat2_sl2_preserves_det`)
and their skew-symmetric generator `⟨0, -f, f, 0⟩` performs zero instantaneous work.
-/

namespace Stage3CoriolisMonoidBridge

open DTBRCore AdapterMonoid

/-- Skew-symmetric 2D Coriolis generator as a `DTBR4` matrix `(0, -f, f, 0)`. -/
def coriolisMat (f : Int) : DTBR4 := ⟨0, -f, f, 0⟩

/-- Instantaneous work `v · (C v)` vanishes identically via `MSC86_CoriolisZeroWork`. -/
theorem coriolis_mat_zero_work (f vx vy : Int) :
    let c := coriolisMat f
    vx * (c.w0 * vx + c.w1 * vy) + vy * (c.w2 * vx + c.w3 * vy) = 0 := by
  dsimp only [coriolisMat]
  have hz := MSC86_CoriolisZeroWork.coriolis_zero_work_2d f vx vy
  grind

/-- Determinant of the Coriolis generator equals `f²`, nonnegative for all `f : Int`. -/
theorem coriolis_mat_det_sq (f : Int) :
    mat2Monoid.norm (coriolisMat f) = f * f := by
  unfold mat2Monoid coriolisMat
  dsimp only
  grind

/-- Any unit-norm rotation matrix preserves `mat2Monoid.norm` on `coriolisMat f`. -/
theorem rotation_preserves_coriolis_det (u : DTBR4) (f : Int)
    (hu : mat2Monoid.norm u = 1) :
    mat2Monoid.norm (mat2Monoid.mul u (coriolisMat f)) = f * f := by
  rw [AdapterMonoid.mat2_sl2_preserves_det u (coriolisMat f) hu, coriolis_mat_det_sq]

/-- Non-degenerate `DTBRCore.VerifiedStratum` preserving unit-determinant SL₂(ℤ) orbit of a Coriolis frame. -/
def coriolisMonoidStratum : VerifiedStratum where
  name := "Stage3_WL14_CoriolisMonoid_AdapterMonoid_MSC86"
  α := DTBR4
  op := fun m => mat2Monoid.mul ⟨0, -1, 1, 0⟩ m
  inv := fun m => mat2Monoid.norm m = 1
  preserves := fun m hm => by
    rw [AdapterMonoid.mat2_sl2_preserves_det ⟨0, -1, 1, 0⟩ m (by decide), hm]
  negWitness := ⟨0, -2, 2, 0⟩
  negBreaks := by decide

end Stage3CoriolisMonoidBridge
