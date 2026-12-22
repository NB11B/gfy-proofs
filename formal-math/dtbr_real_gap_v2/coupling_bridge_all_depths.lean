/-!
# SHADOWS-SPACE-001 (WP 6.9) — Coupling `invert_trajectory_exact` with `ofThirdsState n`

Standalone, Mathlib-free Lean 4.37.1 proof showing:
  1. `wireOfDepth n = List.replicate (2 * n) .D` round-trips cleanly through
     `invertTrajectory (forwardTrajectory (wireOfDepth n)) = some (wireOfDepth n)`.
  2. Distinct depths `m ≠ n` always yield distinct ordered wires AND distinct
     `forwardTrajectory` readouts (`coupling_separates_all_depths`).
  3. By contrast, `ratioTwoToOne` collapses ALL depths `m, n ≥ 1` into the same
     fiber (`no_depth_from_ratio_all_depths`).
-/

namespace DTBRRealGapV2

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

theorem b_pos_of_pos (n : Nat) (hn : 1 ≤ n) : 0 < (state n).b := by
  cases n with
  | zero => omega
  | succ k => simp [state, step, unfinished_eq_one]

structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

def ofThirdsState (n : Nat) : Weight3 :=
  ⟨(state n).a, (state n).b, (state n).u, denom n⟩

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

/-- Canonical ordered wire history for depth `n` (dyadic exponent `2 * n`). -/
def wireOfDepth (n : Nat) : List Op :=
  List.replicate (2 * n) .D

/-- Exact trajectory round-trip for every depth `n`. -/
theorem invert_wire_of_depth_exact (n : Nat) :
    invertTrajectory (forwardTrajectory (wireOfDepth n)) = some (wireOfDepth n) :=
  invert_trajectory_exact (wireOfDepth n)

/-- Length of `forwardTrajectory (wireOfDepth n)` equals exact dyadic exponent `2 * n`. -/
theorem wire_of_depth_length (n : Nat) :
    (wireOfDepth n).length = 2 * n := by
  simp [wireOfDepth]

/-- Coupling strictly separates every pair of distinct depths `m ≠ n`. -/
theorem coupling_separates_all_depths (m n : Nat) (hmn : m ≠ n) :
    wireOfDepth m ≠ wireOfDepth n ∧
    forwardTrajectory (wireOfDepth m) ≠ forwardTrajectory (wireOfDepth n) := by
  have hw : wireOfDepth m ≠ wireOfDepth n := by
    intro heq
    have hl := congrArg List.length heq
    rw [wire_of_depth_length, wire_of_depth_length] at hl
    omega
  refine ⟨hw, ?_⟩
  intro htraj
  have hi := congrArg invertTrajectory htraj
  rw [invert_wire_of_depth_exact, invert_wire_of_depth_exact] at hi
  exact hw (Option.some.inj hi)

/-- By contrast, `ratioTwoToOne` collapses ALL finite depths `m, n ≥ 1`. -/
theorem no_depth_from_ratio_all_depths (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Prop → Bool) :
    f (ratioTwoToOne (ofThirdsState m)) = f (ratioTwoToOne (ofThirdsState n)) := by
  have h1 : ratioTwoToOne (ofThirdsState m) := ⟨b_pos_of_pos m hm, a_eq_two_b m⟩
  have h2 : ratioTwoToOne (ofThirdsState n) := ⟨b_pos_of_pos n hn, a_eq_two_b n⟩
  have heq : ratioTwoToOne (ofThirdsState m) = ratioTwoToOne (ofThirdsState n) :=
    propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

end DTBRRealGapV2
