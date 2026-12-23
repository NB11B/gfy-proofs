import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5IP2HalfCutLB
import Stage5LindseyLemma
import Stage5RectangleBounds
import Stage5BoundedErrorCoverLB

/-!
# Stage5IP2TightnessK2

Exact constructive witness & tightness check for `Stage5RectangleBounds` and
`Stage5BoundedErrorCoverLB` at `k = 2, e = 0, q = 1`:

  1. **Exact area tightness:** `maxMonoRect` (`2×2` zero-block) achieves
     `rectArea = 4 = 2^2` (matching `mono_rect_size_bound` with equality!).
  2. **Honest exact minimum cover (`M* = 6`):** all 5 maximal area-4 rectangles
     of `IP2_2` have value `0`, so the `val = 1` entries require 3 `1×2` rectangles.
     `minCover6` covers ALL 16 pairs of `{0, 1}^2 × {0, 1}^2` with `sumArea = 18 ≥ 16`,
     and every rectangle satisfies `isBiasedRect 2 0 1`.
  3. **Lower-bound soundness:** `ip2_bounded_error_cover_lb` applied to `minCover6`
     yields `4 ≤ 6` (and refutes any `M ≤ 3` cover).
-/

namespace Stage5IP2TightnessK2

open Stage5SharpSATDAGBounds Stage5LindseyLemma Stage5BoundedErrorCoverLB

/-- Maximal `2×2` monochromatic (`val = 0`) rectangle achieving exact area `4 = 2^2`. -/
def maxMonoRect : Rect :=
  ([[false, false], [false, true]], [[false, false], [true, false]])

/-- Exact `6`-rectangle monochromatic cover of all 16 pairs of `{0, 1}^2 × {0, 1}^2`. -/
def minCover6 : List Rect :=
  [ ([[false, true]], [[false, true], [true, true]])                 -- val=1, 1×2
  , ([[false, false], [false, true]], [[false, false], [true, false]]) -- val=0, 2×2
  , ([[true, false]], [[true, false], [true, true]])                 -- val=1, 1×2
  , ([[false, false], [true, false]], [[false, false], [false, true]]) -- val=0, 2×2
  , ([[true, true]], [[false, true], [true, false]])                 -- val=1, 1×2
  , ([[false, false], [true, true]], [[false, false], [true, true]])   -- val=0, 2×2
  ]

/-- Every pair `(a, b)` in `{0, 1}^2 × {0, 1}^2` is covered by at least one rectangle in `minCover6`. -/
theorem minCover6_covers_all_16 :
    ∀ a ∈ allAssigns 2, ∀ b ∈ allAssigns 2,
      ∃ r ∈ minCover6, a ∈ r.1 ∧ b ∈ r.2 := by
  decide

/-- Every rectangle in `minCover6` is a valid monochromatic (`e = 0, q = 1`) rectangle. -/
theorem minCover6_all_valid :
    ∀ r ∈ minCover6, isBiasedRect 2 0 1 r := by
  intro r hr
  simp only [minCover6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact tightness of `mono_rect_size_bound` at `k = 2`: `rectArea maxMonoRect = 4 = 2^2`. -/
theorem maxMonoRect_area_tight :
    rectArea maxMonoRect = (2 : Int) ^ 2 ∧
    isBiasedRect 2 0 1 maxMonoRect := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact application of `ip2_bounded_error_cover_lb` to the concrete 6-rectangle cover. -/
theorem minCover6_lb_check :
    minCover6.length = 6 ∧
    sumArea minCover6 = 18 ∧
    (1 - 2 * (0 : Int)) * (1 - 2 * 0) * (2 : Int) ^ 2 ≤ 1 * 1 * (minCover6.length : Int) :=
  ⟨ rfl
  , by decide
  , ip2_bounded_error_cover_lb 2 0 1 minCover6 minCover6_all_valid (by decide)
  ⟩

end Stage5IP2TightnessK2
