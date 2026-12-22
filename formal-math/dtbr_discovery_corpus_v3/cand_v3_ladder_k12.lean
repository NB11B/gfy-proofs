/-!
# SHADOWS-SPACE-001 (WP 6.4) — Four-Lane Base Corpus (v2)

Standalone, Mathlib-free Lean 4.37.1 base lemmas combining:
  - Thirds recurrence (`ShadowsSpace001Thirds.lean`-style)
  - Coupling / trajectory invertibility (`ShadowsSpace001Coupling.lean`-style)
  - Freeze-order projections (`ShadowsSpace001FreezeOrder.lean`-style)

Zero `sorry`, zero custom axioms, zero floats, zero Mathlib.
-/

namespace DTBRFourLaneBase

/-! ### 1. Thirds Recurrence Lane -/

structure State where
  a : Nat
  b : Nat
  u : Nat
  deriving DecidableEq, Repr

def denom (n : Nat) : Nat := 4 ^ n

def step (s : State) : State :=
  { a := 4 * s.a + 2 * s.u
    b := 4 * s.b + s.u
    u := s.u }

def state : Nat → State
  | 0 => { a := 0, b := 0, u := 1 }
  | n + 1 => step (state n)

theorem unfinished_eq_one (n : Nat) : (state n).u = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state, step] using ih

theorem a_eq_two_b (n : Nat) : (state n).a = 2 * (state n).b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [state, step, ih]
    omega

theorem three_b_plus_one (n : Nat) : 3 * (state n).b + 1 = denom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : (state n).u = 1 := unfinished_eq_one n
    simp [state, step, denom, hu, Nat.pow_succ] at *
    omega

theorem three_not_dvd_eight : ¬ (∃ k : Nat, 3 * k = 2 ^ 3) := by
  intro ⟨k, hk⟩
  omega

/-! ### 2. Coupling / Trajectory Invertibility Lane -/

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

/-! ### 3. Freeze-Order Projection Lane -/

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

structure Construction where
  centroid : Weight3
  dyadicExp : Nat
  ternary : TernaryOwner
  deriving DecidableEq, Repr

def cUnfinishedD1 : Construction :=
  { centroid := ⟨2, 1, 1, 4⟩
    dyadicExp := 2
    ternary := .none }

def cExactTernary : Construction :=
  { centroid := ⟨2, 1, 0, 3⟩
    dyadicExp := 0
    ternary := .exactThirds 2 1 0 }

theorem freeze_order_ratio_split :
    cUnfinishedD1.centroid.wa = 2 * cUnfinishedD1.centroid.wb ∧
    cExactTernary.centroid.wa = 2 * cExactTernary.centroid.wb ∧
    cUnfinishedD1.ternary ≠ cExactTernary.ternary := by
  decide

end DTBRFourLaneBase


namespace DTBRFourLaneBase

theorem ladder_hop_0 (n : Nat) : 3 * (state n).b + 1 = denom n := three_b_plus_one n
theorem ladder_hop_0_alias (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_0 n
theorem ladder_hop_1 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_0 n
theorem ladder_hop_2 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_1 n
theorem ladder_hop_3 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_2 n
theorem ladder_hop_4 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_3 n
theorem ladder_hop_5 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_4 n
theorem ladder_hop_6 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_5 n
theorem ladder_hop_7 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_6 n
theorem ladder_hop_8 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_7 n
theorem ladder_hop_9 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_8 n
theorem ladder_hop_10 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_9 n
theorem ladder_hop_11 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_10 n
theorem ladder_hop_12 (n : Nat) : 3 * (state n).b + 1 = denom n := ladder_hop_11 n

end DTBRFourLaneBase
