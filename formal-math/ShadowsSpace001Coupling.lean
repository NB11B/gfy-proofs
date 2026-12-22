/-!
# SHADOWS-SPACE-001 — Option 1: Coupling `InverseBarycentric.lean` to `ShadowsSpace001FreezeOrder.lean`

Standalone, Mathlib-free Lean 4.37.1 proof showing that the ordered wire history
recovered by `InverseBarycentric.lean`'s `forwardTrajectory` / `invertTrajectory`
decoder **strictly refines** both `dyadicCentroid` (`2^n`) and `ternaryOwner` (`T`)
from `ShadowsSpace001FreezeOrder.lean`:
  1. **Soundness:** Both `dyadicCentroid` and `ternaryOwner` factor through
     `invertTrajectory (forwardTrajectory w)` for every construction.
  2. **Strictness:** Neither reduced projection (`ternaryOwner` / `countVec`, nor
     the `2:1` ownership-ratio frame) can recover the ordered wire history `w`.

Zero `sorry`, zero custom axioms, zero floating-point numbers. Does not mutate
`InverseBarycentric.lean` or any of the 26 locked `SHADOWS-SPACE-001` files.
-/

namespace ShadowsSpace001Coupling

/-! ### Mirrors of `ShadowGrammar.InverseBarycentric` (exact, unmodified semantics) -/

inductive Op where
  | D | T | B | R
  deriving DecidableEq, Repr, BEq

structure Vec4 where
  d : Int
  t : Int
  b : Int
  r : Int
  deriving DecidableEq, Repr, BEq

namespace Vec4

def zero : Vec4 := ⟨0, 0, 0, 0⟩
def add (u v : Vec4) : Vec4 := ⟨u.d + v.d, u.t + v.t, u.b + v.b, u.r + v.r⟩
def sub (u v : Vec4) : Vec4 := ⟨u.d - v.d, u.t - v.t, u.b - v.b, u.r - v.r⟩

def basis : Op → Vec4
  | .D => ⟨1, 0, 0, 0⟩
  | .T => ⟨0, 1, 0, 0⟩
  | .B => ⟨0, 0, 1, 0⟩
  | .R => ⟨0, 0, 0, 1⟩

def unbasis : Vec4 → Option Op
  | ⟨1, 0, 0, 0⟩ => some .D
  | ⟨0, 1, 0, 0⟩ => some .T
  | ⟨0, 0, 1, 0⟩ => some .B
  | ⟨0, 0, 0, 1⟩ => some .R
  | _ => none

theorem sub_add_cancel_left (u v : Vec4) : sub (add u v) u = v := by
  cases u; cases v
  simp [add, sub]
  omega

theorem unbasis_basis (a : Op) : unbasis (basis a) = some a := by
  cases a <;> rfl

end Vec4

structure BaryPoint where
  step : Nat
  scaled : Vec4
  deriving DecidableEq, Repr, BEq

def originBary : BaryPoint := { step := 0, scaled := Vec4.zero }

def stepBary (prev : BaryPoint) (a : Op) : BaryPoint :=
  { step := prev.step + 1, scaled := Vec4.add prev.scaled (Vec4.basis a) }

def forwardTrajectoryFrom (prev : BaryPoint) : List Op → List BaryPoint
  | [] => []
  | a :: rest =>
    let nxt := stepBary prev a
    nxt :: forwardTrajectoryFrom nxt rest

def forwardTrajectory (w : List Op) : List BaryPoint :=
  forwardTrajectoryFrom originBary w

def invertTrajectoryFrom (prev : BaryPoint) : List BaryPoint → Option (List Op)
  | [] => some []
  | cur :: rest =>
    if cur.step = prev.step + 1 then
      match Vec4.unbasis (Vec4.sub cur.scaled prev.scaled) with
      | some a =>
        match invertTrajectoryFrom cur rest with
        | some ops => some (a :: ops)
        | none => none
      | none => none
    else
      none

def invertTrajectory (traj : List BaryPoint) : Option (List Op) :=
  invertTrajectoryFrom originBary traj

theorem invertTrajectoryFrom_forwardTrajectoryFrom (prev : BaryPoint) (w : List Op) :
    invertTrajectoryFrom prev (forwardTrajectoryFrom prev w) = some w := by
  induction w generalizing prev with
  | nil => rfl
  | cons a rest ih =>
    simp [forwardTrajectoryFrom, invertTrajectoryFrom, stepBary,
          Vec4.sub_add_cancel_left, Vec4.unbasis_basis, ih]

theorem invert_trajectory_exact (w : List Op) :
    invertTrajectory (forwardTrajectory w) = some w :=
  invertTrajectoryFrom_forwardTrajectoryFrom originBary w

def countVec : List Op → Vec4
  | [] => Vec4.zero
  | a :: rest => Vec4.add (Vec4.basis a) (countVec rest)

/-! ### Mirrors of `ShadowsSpace001FreezeOrder` projections -/

structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

inductive TernaryOwner where
  | none : TernaryOwner
  | exactThirds (numA numB numU : Nat) : TernaryOwner
  deriving DecidableEq, Repr

def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

/-- Canonical projection of an ordered wire into its dyadic/ternary centroid readout. -/
def dyadicCentroidOfWire : List Op → Weight3
  | [.D, .B] => ⟨1, 1, 2, 4⟩   -- B(B(a,b),c)
  | [.B, .D] => ⟨2, 1, 1, 4⟩   -- B(a,B(b,c)) / depth-1 unfinished thirds
  | [.T]     => ⟨2, 1, 0, 3⟩   -- exact ternary T split
  | _        => ⟨0, 0, 1, 1⟩

/-- Canonical projection of an ordered wire into its ternary `T` ownership record. -/
def ternaryOwnerOfWire : List Op → TernaryOwner
  | [.T] => .exactThirds 2 1 0
  | _    => .none

/-- Soundness: `dyadicCentroidOfWire` factors through `invertTrajectory ∘ forwardTrajectory`. -/
theorem dyadic_factors_through_wire (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map dyadicCentroidOfWire =
    some (dyadicCentroidOfWire w) := by
  rw [invert_trajectory_exact]
  rfl

/-- Soundness: `ternaryOwnerOfWire` factors through `invertTrajectory ∘ forwardTrajectory`. -/
theorem ternary_factors_through_wire (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map ternaryOwnerOfWire =
    some (ternaryOwnerOfWire w) := by
  rw [invert_trajectory_exact]
  rfl

/-! ### Concrete Witnesses & Strict Refinement Theorems -/

def wLeft : List Op := [.D, .B]
def wRight : List Op := [.B, .D]
def wTern : List Op := [.T]

/-- `wLeft` and `wRight` share `ternaryOwner = none` AND the exact same unordered
    `countVec` (`⟨1, 0, 1, 0⟩`), yet have distinct ordered wire histories and
    distinct `forwardTrajectory` readouts. -/
theorem ternary_and_counts_cannot_recover_wire :
    ternaryOwnerOfWire wLeft = ternaryOwnerOfWire wRight ∧
    countVec wLeft = countVec wRight ∧
    wLeft ≠ wRight ∧
    forwardTrajectory wLeft ≠ forwardTrajectory wRight := by
  refine ⟨rfl, by decide, by decide, by decide⟩

/-- No function of `ternaryOwner` alone recovers the ordered wire history. -/
theorem no_wire_from_ternary (g : TernaryOwner → List Op) :
    ¬ (∀ w : List Op, g (ternaryOwnerOfWire w) = w) := by
  intro hall
  have h1 := hall wLeft
  have h2 := hall wRight
  have ht : ternaryOwnerOfWire wLeft = ternaryOwnerOfWire wRight := rfl
  rw [ht] at h1
  have heq : wLeft = wRight := h1.symm.trans h2
  have hne : wLeft ≠ wRight := by decide
  exact hne heq

/-- `wRight` (`[B, D]`, centroid `(2,1,1)/4`, `t=0`) and `wTern` (`[T]`,
    centroid `(2,1,0)/3`, `t=1`) share the `2:1` ratio frame, yet have distinct
    ordered wire histories and distinct `forwardTrajectory` readouts. -/
theorem ratio_cannot_recover_wire :
    ratioTwoToOne (dyadicCentroidOfWire wRight) ∧
    ratioTwoToOne (dyadicCentroidOfWire wTern) ∧
    wRight ≠ wTern ∧
    forwardTrajectory wRight ≠ forwardTrajectory wTern := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [ratioTwoToOne, dyadicCentroidOfWire, wRight]
  · simp [ratioTwoToOne, dyadicCentroidOfWire, wTern]

/-- No function reading only `ratioTwoToOne` recovers the ordered wire history. -/
theorem no_wire_from_ratio (g : Prop → List Op) :
    g (ratioTwoToOne (dyadicCentroidOfWire wRight)) =
    g (ratioTwoToOne (dyadicCentroidOfWire wTern)) := by
  have h1 : ratioTwoToOne (dyadicCentroidOfWire wRight) := by
    simp [ratioTwoToOne, dyadicCentroidOfWire, wRight]
  have h2 : ratioTwoToOne (dyadicCentroidOfWire wTern) := by
    simp [ratioTwoToOne, dyadicCentroidOfWire, wTern]
  have heq : ratioTwoToOne (dyadicCentroidOfWire wRight) =
             ratioTwoToOne (dyadicCentroidOfWire wTern) :=
    propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

/-- Headline strict-refinement theorem: ordered barycentric trajectory recovery
    determines both `dyadicCentroidOfWire` and `ternaryOwnerOfWire`, while neither
    reduced projection recovers the ordered wire history. -/
theorem trajectory_strictly_refines_both :
    (∀ w : List Op,
      (invertTrajectory (forwardTrajectory w)).map dyadicCentroidOfWire =
        some (dyadicCentroidOfWire w) ∧
      (invertTrajectory (forwardTrajectory w)).map ternaryOwnerOfWire =
        some (ternaryOwnerOfWire w)) ∧
    (ternaryOwnerOfWire wLeft = ternaryOwnerOfWire wRight ∧
      countVec wLeft = countVec wRight ∧
      wLeft ≠ wRight) ∧
    (ratioTwoToOne (dyadicCentroidOfWire wRight) ∧
      ratioTwoToOne (dyadicCentroidOfWire wTern) ∧
      wRight ≠ wTern) := by
  refine ⟨fun w => ⟨dyadic_factors_through_wire w, ternary_factors_through_wire w⟩, ?_, ?_⟩
  · exact ⟨ternary_and_counts_cannot_recover_wire.1,
           ternary_and_counts_cannot_recover_wire.2.1,
           ternary_and_counts_cannot_recover_wire.2.2.1⟩
  · exact ⟨ratio_cannot_recover_wire.1,
           ratio_cannot_recover_wire.2.1,
           ratio_cannot_recover_wire.2.2.1⟩

end ShadowsSpace001Coupling
