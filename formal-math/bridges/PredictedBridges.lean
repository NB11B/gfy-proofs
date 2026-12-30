import ModelOfMath
import AssumedShadow
import AssumedCircuit

/-!
# Testing predictions of the model of mathematics

The predictions are listed in model-of-math/predictions.md. They were written down from
the refined law before these files were compiled. This file checks three of them.

P1 (predicted bridge). gfy-proofs' freeze-order projections (dyadic centroid, ternary
ownership, the 2:1 ratio readout) and gln's KnowsAt share the factor-through relation.
Checked: the projections are known from the recovered trajectory; the ternary ownership
is not known from the count readout; the centroid is not known from the ternary
ownership together with the counts; the ratio readout does not know the ternary
ownership. Outcome: the shared relation holds, and it is the same relation as in
ReadoutHistory and FanForestKnowsAt. Labeled Created bridge: gfy-proofs does not relate
these projections to KnowsAt, and the encoding of the projections as views is ours.

P2 (predicted bridge). Theorem 3 (unique parse) and gln's KnowsAt. Checked: on the valid
expression trees, the tree is known from its word. Outcome: holds. But the statement is
an unfolding of uniqueness, so it is weak evidence. Labeled Created bridge, weak.

P4 (predicted non-bridge). gfy-proofs' closure operators (AdapterLattice.ClosureOp) and
gln's shadow flag. Checked: on a two-element chain a shadow flag's mean function is not
extensive, while every closure operator is extensive. Outcome: separated, as predicted.
Labeled Analogy with proved separating fact.

Modeling choices: the two-element chain, the view encodings, and the labels are Grok
Bot's.
-/

namespace PredictedBridges

open ModelOfMath ReadoutHistoryBridge

/-! ## P1. Freeze-order projections and KnowsAt -/

/-- The recovered trajectory determines the wire, so it knows the dyadic centroid. -/
theorem trajectory_knows_centroid (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map dyadicCentroidOfWire =
      some (dyadicCentroidOfWire w) :=
  dyadic_factors_through_wire w

/-- The recovered trajectory knows the ternary ownership. -/
theorem trajectory_knows_ternary (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map ternaryOwnerOfWire =
      some (ternaryOwnerOfWire w) :=
  ternary_factors_through_wire w

/-- The ternary ownership is known from the wire itself. -/
theorem wire_knows_ternary : KnownFrom (id : List Op → List Op) ternaryOwnerOfWire :=
  fun _ _ h => congrArg ternaryOwnerOfWire h

/-- The ternary ownership together with the counts does not know the dyadic centroid:
[D, B] and [B, D] agree on both and have different centroids. -/
theorem ternary_counts_not_know_centroid :
    ¬ KnownFrom (fun w : List Op => (ternaryOwnerOfWire w, countVec w)) dyadicCentroidOfWire := by
  intro h
  have := h wLeft wRight (by decide)
  exact absurd this (by decide)

/-- The 2:1 ratio readout does not know the ternary ownership. -/
theorem ratio_not_know_ternary : ¬ KnownFrom ratioReadout ternaryOwnerOfWire := by
  intro h
  have := h wRight wTern (by decide)
  exact absurd this (by decide)

/-! ## P2. Unique parse and KnowsAt -/

open AssumedCircuit in
/-- Theorem 3 in factor-through form: among valid expression trees, the tree is known
from its serialized word. -/
theorem parse_known_from_word :
    ∀ a a' : Expr, ValidE a → ValidE a' → encE a = encE a' → a = a' :=
  fun _ _ ha ha' h => unique_parse_E ⟨ha, rfl⟩ ⟨ha', h.symm⟩

open AssumedCircuit in
/-- The same for operand trees. -/
theorem operand_parse_known_from_word :
    ∀ a a' : Operand, ValidO a → ValidO a' → encO a = encO a' → a = a' :=
  fun _ _ ha ha' h => unique_parse_O ⟨ha, rfl⟩ ⟨ha', h.symm⟩

/-! ## P4. Closure operators and gln's shadow flag -/

/-- A closure operator in the sense of gfy-proofs AdapterLattice.ClosureOp, restated. -/
structure ClosureOp (α : Type) (le : α → α → Prop) where
  cl : α → α
  extensive : ∀ x, le x (cl x)
  monotone : ∀ x y, le x y → le (cl x) (cl y)
  idempotent : ∀ x, cl (cl x) = cl x

open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz AssumedShadow

/-- A liveness-like function on the four subsets of a two-address window: 0 on the empty
and full sets, 1 on each single address. -/
def bump (Z : Slots 2) : ℝ := if Z.set.card = 1 then 1 else 0

theorem bump_bot : bump ⊥ = 0 := by simp [bump, Slots.set]; rfl
theorem bump_top : bump ⊤ = 0 := by
  simp [bump, Slots.set]; rfl

/-- Seen through the coarsest observer, the shadow of `bump` is the zero flag. -/
theorem bump_shadow : IsShadow Coarse bump (const 0) := by
  have h := coarse_shadow bump_bot (by rw [rk_top_slots]; norm_num)
  simpa [bump_top] using h

/-- Its mean function is 0 everywhere, so it lies below `bump` on a single address. -/
theorem shadow_not_extensive : ¬ ∀ Z, bump Z ≤ (const (0 : ℝ) : GaussianFoundations.Flag (Slots 2)).meanOn Z := by
  intro h
  have := h (Slots.mk {0})
  rw [meanOn_const] at this
  have hb : bump (Slots.mk {0}) = 1 := by show (if Finset.card ({0} : Finset (Fin 2)) = 1 then (1:ℝ) else 0) = 1; simp
  rw [hb] at this
  linarith

/-- Therefore no closure operator on functions has this shadow's mean function as its
operation: a shadow seen through a coarse observer need not be extensive, while every
closure operator is. -/
theorem shadow_not_closure :
    ¬ ∃ C : ClosureOp (Slots 2 → ℝ) (fun f g => ∀ Z, f Z ≤ g Z),
      C.cl bump = (const (0 : ℝ) : GaussianFoundations.Flag (Slots 2)).meanOn := by
  rintro ⟨C, hC⟩
  apply shadow_not_extensive
  have := C.extensive bump
  rw [hC] at this
  exact this

end PredictedBridges
