/-!
# SHADOWS-SPACE-001 — Work Package 6.2: Freeze Order (Dyadic Centroid vs. Ternary `T` Ownership)

Formalizes Step 3 of `SHADOWS-SPACE-001 — freeze order` in
`~/Documents/kanat-alexander-shadows-review.md`, mirroring the exact
`Op`/`Vec4` conventions of `InverseBarycentric.lean` without modifying it.

Shows that on one shared `Construction` carrier:
  1. `dyadicCentroid` (scaled `2^n` centroid readout, exact `Nat` numerators
     and denominator `2^n`) and
  2. `ternaryOwner` (ternary `T` ownership record)
are **two distinct projections** of one underlying construction, and **neither
projection determines the other in general**:
  - **Direction 1 (`same_centroid_diff_ternary` / `same_ratio_diff_ternary`):**
    Two constructions share the exact same `2:1` ownership-ratio readout while
    differing on `ternaryOwner` (pure `D`-nesting with unfinished mass `1/4`
    vs. exact ternary `T` split with zero unfinished mass).
  - **Direction 2 (`same_ternary_and_counts_diff_centroid`):**
    Two pure `D`-nested constructions `B(B(a, b), c)` and `B(a, B(b, c))`
    share the exact same `ternaryOwner` (`none`) and unordered `Op` counts
    `(d=2, t=0, b=0, r=0)` yet produce distinct `dyadicCentroid` readouts:
    `(1/4, 1/4, 1/2)` vs. `(1/2, 1/4, 1/4)` over `4 = 2^2`.
  - **Non-factorization theorems:**
    `no_centroid_from_ternary` and `no_ternary_from_ratio` prove no resolver
    seeing only one reduced projection can recover the other.

No `sorry`, no custom axioms, no floating-point numbers, no Mathlib dependency.
-/

namespace ShadowsSpace001FreezeOrder

/-- Exact 3-address rational weight vector `(wa, wb, wc) / den`. -/
structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- Exact equality of two positive-denominator rational weight vectors. -/
def sameWeights (p q : Weight3) : Prop :=
  p.wa * q.den = q.wa * p.den ∧
  p.wb * q.den = q.wb * p.den ∧
  p.wc * q.den = q.wc * p.den

/-- `Op` multiplicity count `(d, t, b, r)` mirroring `InverseBarycentric.Vec4`. -/
structure OpCounts where
  d : Nat
  t : Nat
  b : Nat
  r : Nat
  deriving DecidableEq, Repr

/-- Ternary `T` ownership record (present only when a genuine `T` step ran). -/
inductive TernaryOwner where
  | none : TernaryOwner
  | exactThirds (numA numB numU : Nat) : TernaryOwner
  deriving DecidableEq, Repr

/-- One shared construction carrying both its dyadic `2^n` centroid path and
    its ternary `T` ownership assignment, plus its `Op` counts. -/
structure Construction where
  centroid : Weight3
  dyadicExp : Nat
  ternary : TernaryOwner
  counts : OpCounts
  deriving DecidableEq, Repr

/-- Projection 1: dyadic centroid readout (`2^n` denominator). -/
def dyadicCentroid (c : Construction) : Weight3 := c.centroid

/-- Projection 2: ternary `T` ownership assignment. -/
def ternaryOwner (c : Construction) : TernaryOwner := c.ternary

/-- Observable realized `a : b` ratio frame (`b > 0 ∧ a = 2 * b`). -/
def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

/-! ### Concrete Shared Constructions -/

/-- `B(B(a, b), c) = (1/4)a + (1/4)b + (1/2)c`, pure `D`-nesting (`d=2, t=0`). -/
def cLeftNest : Construction :=
  { centroid := ⟨1, 1, 2, 4⟩
    dyadicExp := 2
    ternary := .none
    counts := ⟨2, 0, 0, 0⟩ }

/-- `B(a, B(b, c)) = (1/2)a + (1/4)b + (1/4)c`, pure `D`-nesting (`d=2, t=0`). -/
def cRightNest : Construction :=
  { centroid := ⟨2, 1, 1, 4⟩
    dyadicExp := 2
    ternary := .none
    counts := ⟨2, 0, 0, 0⟩ }

/-- Depth-1 unfinished binary state `(2/4, 1/4, 1/4)` over `2^2` (`t = 0`). -/
def cUnfinishedD1 : Construction :=
  { centroid := ⟨2, 1, 1, 4⟩
    dyadicExp := 2
    ternary := .none
    counts := ⟨2, 0, 0, 0⟩ }

/-- Exact ternary `T` split `(2/3, 1/3, 0)` over `3` (`t = 1`). -/
def cExactTernary : Construction :=
  { centroid := ⟨2, 1, 0, 3⟩
    dyadicExp := 0
    ternary := .exactThirds 2 1 0
    counts := ⟨0, 1, 0, 0⟩ }

/-! ### Conservation & Dyadic Denominator Theorems -/

theorem left_nest_conserved : cLeftNest.centroid.wa + cLeftNest.centroid.wb + cLeftNest.centroid.wc = 2 ^ cLeftNest.dyadicExp := by decide
theorem right_nest_conserved : cRightNest.centroid.wa + cRightNest.centroid.wb + cRightNest.centroid.wc = 2 ^ cRightNest.dyadicExp := by decide
theorem unfinished_d1_conserved : cUnfinishedD1.centroid.wa + cUnfinishedD1.centroid.wb + cUnfinishedD1.centroid.wc = 2 ^ cUnfinishedD1.dyadicExp := by decide
theorem exact_ternary_conserved : cExactTernary.centroid.wa + cExactTernary.centroid.wb + cExactTernary.centroid.wc = cExactTernary.centroid.den := by decide

/-! ### Freeze-Order & Non-Factorization Theorems -/

/-- Direction 1: `cLeftNest` and `cRightNest` share the exact same `ternaryOwner`
    (`none`) and the exact same unordered `OpCounts` (`⟨2, 0, 0, 0⟩`), yet have
    distinct `dyadicCentroid` readouts (`(1, 1, 2)/4 ≠ (2, 1, 1)/4`). -/
theorem same_ternary_and_counts_diff_centroid :
    ternaryOwner cLeftNest = ternaryOwner cRightNest ∧
    cLeftNest.counts = cRightNest.counts ∧
    ¬ sameWeights (dyadicCentroid cLeftNest) (dyadicCentroid cRightNest) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have ha := h.1
  simp [dyadicCentroid, cLeftNest, cRightNest] at ha

/-- No positive-denominator function of `ternaryOwner` alone can recover
    `dyadicCentroid` (freeze order). -/
theorem no_centroid_from_ternary (f : TernaryOwner → Weight3)
    (hpos : ∀ t : TernaryOwner, 0 < (f t).den) :
    ¬ (∀ c : Construction, sameWeights (f (ternaryOwner c)) (dyadicCentroid c)) := by
  intro hall
  have h1 := hall cLeftNest
  have h2 := hall cRightNest
  have ht : ternaryOwner cLeftNest = ternaryOwner cRightNest := rfl
  rw [ht] at h1
  have ha1 := h1.1
  have ha2 := h2.1
  have hd : 0 < (f (ternaryOwner cRightNest)).den := hpos (ternaryOwner cRightNest)
  simp [dyadicCentroid, cLeftNest, cRightNest] at ha1 ha2
  have heq : (f (ternaryOwner cRightNest)).den = 2 * (f (ternaryOwner cRightNest)).den :=
    ha1.symm.trans ha2
  omega

/-- Direction 2: `cUnfinishedD1` (dyadic `2^2`, `t=0`, unfinished `1/4`) and
    `cExactTernary` (ternary `3`, `t=1`, unfinished `0`) share the exact same
    realized `2:1` ratio frame, yet have distinct `ternaryOwner` projections
    and distinct unfinished mass (`1/4 ≠ 0/3`). -/
theorem same_ratio_diff_ternary :
    ratioTwoToOne (dyadicCentroid cUnfinishedD1) ∧
    ratioTwoToOne (dyadicCentroid cExactTernary) ∧
    ternaryOwner cUnfinishedD1 ≠ ternaryOwner cExactTernary ∧
    ¬ sameWeights (dyadicCentroid cUnfinishedD1) (dyadicCentroid cExactTernary) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ratioTwoToOne, dyadicCentroid, cUnfinishedD1]
  · simp [ratioTwoToOne, dyadicCentroid, cExactTernary]
  · decide
  · intro h
    have hc := h.2.2
    simp [dyadicCentroid, cUnfinishedD1, cExactTernary] at hc

/-- No boolean resolver seeing only the `2:1` ownership-ratio frame can separate
    pure `D`-nested unfinished thirds from an exact ternary `T` split. -/
theorem no_ternary_from_ratio (f : Prop → Bool) :
    f (ratioTwoToOne (dyadicCentroid cUnfinishedD1)) =
    f (ratioTwoToOne (dyadicCentroid cExactTernary)) := by
  have h1 : ratioTwoToOne (dyadicCentroid cUnfinishedD1) := by
    simp [ratioTwoToOne, dyadicCentroid, cUnfinishedD1]
  have h2 : ratioTwoToOne (dyadicCentroid cExactTernary) := by
    simp [ratioTwoToOne, dyadicCentroid, cExactTernary]
  have heq : ratioTwoToOne (dyadicCentroid cUnfinishedD1) =
             ratioTwoToOne (dyadicCentroid cExactTernary) :=
    propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

/-- Freeze-order summary: dyadic centroid and ternary ownership are strictly
    independent projections of one shared `Construction` carrier. -/
theorem projections_distinct :
    (ternaryOwner cLeftNest = ternaryOwner cRightNest ∧
     ¬ sameWeights (dyadicCentroid cLeftNest) (dyadicCentroid cRightNest)) ∧
    (ratioTwoToOne (dyadicCentroid cUnfinishedD1) ∧
     ratioTwoToOne (dyadicCentroid cExactTernary) ∧
     ternaryOwner cUnfinishedD1 ≠ ternaryOwner cExactTernary) := by
  refine ⟨?_, ?_⟩
  · exact ⟨same_ternary_and_counts_diff_centroid.1, same_ternary_and_counts_diff_centroid.2.2⟩
  · exact ⟨same_ratio_diff_ternary.1, same_ratio_diff_ternary.2.1, same_ratio_diff_ternary.2.2.1⟩

end ShadowsSpace001FreezeOrder
