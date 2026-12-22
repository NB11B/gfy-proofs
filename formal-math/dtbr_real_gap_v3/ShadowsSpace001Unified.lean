/-!
# SHADOWS-SPACE-001 (WP 6.10) — Unified Foundational Module

Single standalone, Mathlib-free Lean 4.37.1 module unifying:
  1. `ShadowsSpace001Thirds` (all-depth recurrence, conservation, `3 ∤ 2^d` no-go)
  2. `ShadowsSpace001FreezeOrder` (dyadic vs ternary separation for ALL `n ≥ 1`)
  3. `ShadowsSpace001Coupling` (exact trajectory recovery separating ALL `m ≠ n`)
  4. Order-2 DTBR obligation independence — ALL 4 quadrants of `(OmegaConserved, IsInversePair)` inhabited:
       - `(True,  True )`: `swap01`
       - `(True,  False)`: `projectToW0Sum`
       - `(False, True )`: `negateW0`
       - `(False, False)`: `leakyCollapse`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace ShadowsSpace001Unified

/-! ### 1. Exact Thirds Recurrence -/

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

theorem three_b_plus_one (n : Nat) : 3 * (state n).b + 1 = denom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : (state n).u = 1 := unfinished_eq_one n
    simp [state, step, denom, hu, Nat.pow_succ] at *
    omega

theorem conservation (n : Nat) :
    (state n).a + (state n).b + (state n).u = denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  have hu := unfinished_eq_one n
  omega

theorem pow_four_eq_pow_two (n : Nat) : denom n = 2 ^ (2 * n) := by
  unfold denom
  calc
    4 ^ n = (2 ^ 2) ^ n := rfl
    _ = 2 ^ (2 * n) := (Nat.pow_mul 2 2 n).symm

theorem three_not_dvd_pow2 (d : Nat) : ¬ (3 ∣ 2 ^ d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    intro h
    have hmod : (2 ^ (d + 1)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_succ] at hmod
    have h2 : (2 ^ d) % 3 = 1 ∨ (2 ^ d) % 3 = 2 := by
      have hne : (2 ^ d) % 3 ≠ 0 := fun hz => ih (Nat.dvd_of_mod_eq_zero hz)
      omega
    rcases h2 with h1 | h1 <;> omega

/-! ### 2. Freeze-Order Carrier & All-Depth Separation -/

structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

def sameWeights (p q : Weight3) : Prop :=
  p.wa * q.den = q.wa * p.den ∧
  p.wb * q.den = q.wb * p.den ∧
  p.wc * q.den = q.wc * p.den

inductive TernaryOwner where
  | none : TernaryOwner
  | exactThirds (numA numB numU : Nat) : TernaryOwner
  deriving DecidableEq, Repr

structure Construction where
  centroid : Weight3
  dyadicExp : Nat
  ternary : TernaryOwner
  deriving DecidableEq, Repr

def dyadicCentroid (c : Construction) : Weight3 := c.centroid
def ternaryOwner (c : Construction) : TernaryOwner := c.ternary
def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

def ofThirdsState (n : Nat) : Construction :=
  { centroid := ⟨(state n).a, (state n).b, (state n).u, denom n⟩
    dyadicExp := 2 * n
    ternary := .none }

def cExactTernary : Construction :=
  { centroid := ⟨2, 1, 0, 3⟩
    dyadicExp := 0
    ternary := .exactThirds 2 1 0 }

theorem freeze_order_all_depths (n : Nat) (hn : 1 ≤ n) :
    (ofThirdsState n).centroid.wa + (ofThirdsState n).centroid.wb + (ofThirdsState n).centroid.wc =
      2 ^ (ofThirdsState n).dyadicExp ∧
    ratioTwoToOne (dyadicCentroid (ofThirdsState n)) ∧
    ratioTwoToOne (dyadicCentroid cExactTernary) ∧
    ternaryOwner (ofThirdsState n) ≠ ternaryOwner cExactTernary ∧
    ¬ sameWeights (dyadicCentroid (ofThirdsState n)) (dyadicCentroid cExactTernary) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ofThirdsState, ← pow_four_eq_pow_two n, conservation n]
  · exact ⟨b_pos_of_pos n hn, a_eq_two_b n⟩
  · simp [ratioTwoToOne, dyadicCentroid, cExactTernary]
  · simp [ternaryOwner, ofThirdsState, cExactTernary]
  · intro h
    have hc := h.2.2
    simp [dyadicCentroid, ofThirdsState, cExactTernary, unfinished_eq_one n] at hc

/-! ### 3. Trajectory Coupling & Depth Separation -/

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
  cases u; cases v; simp [add, sub]; omega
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

def wireOfDepth (n : Nat) : List Op := List.replicate (2 * n) .D

theorem coupling_separates_all_depths (m n : Nat) (hmn : m ≠ n) :
    forwardTrajectory (wireOfDepth m) ≠ forwardTrajectory (wireOfDepth n) := by
  intro htraj
  have hi := congrArg invertTrajectory htraj
  rw [invert_trajectory_exact, invert_trajectory_exact] at hi
  have hl := congrArg List.length (Option.some.inj hi)
  simp [wireOfDepth] at hl
  omega

/-! ### 4. Order-2 Obligation Independence (All 4 Quadrants of `(OmegaConserved, IsInversePair)`) -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
theorem eqv_refl (a : Q) : Q.eqv a a := rfl
theorem add_zero_right (a : Q) : Q.eqv (Q.add a Q.zero) a := by
  simp [Q.add, Q.zero, Q.eqv]
theorem neg_neg (a : Q) : Q.eqv (Q.neg (Q.neg a)) a := by
  simp [Q.neg, Q.eqv]
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr

abbrev DTBROp := BaryState → BaryState

def StateEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧
  Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def Omega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def IsInversePair (g gInv : DTBROp) : Prop :=
  (∀ s : BaryState, StateEqv (gInv (g s)) s) ∧
  (∀ s : BaryState, StateEqv (g (gInv s)) s)

def OmegaConserved (f : DTBROp) : Prop :=
  ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩
def e1 : BaryState := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩

-- Quadrant (True, True): swap01
def swap01 (s : BaryState) : BaryState :=
  { w0 := s.w1, w1 := s.w0, w2 := s.w2, w3 := s.w3 }

theorem q_TT : OmegaConserved swap01 ∧ IsInversePair swap01 swap01 := by
  constructor
  · intro s
    simp [Omega, swap01, Q.add, Q.eqv]
    have hcomm : s.w1.num * ↑s.w0.den + s.w0.num * ↑s.w1.den = s.w0.num * ↑s.w1.den + s.w1.num * ↑s.w0.den :=
      Int.add_comm _ _
    have hden : (s.w1.den : Int) * (s.w0.den : Int) = (s.w0.den : Int) * (s.w1.den : Int) :=
      Int.mul_comm _ _
    rw [hcomm, hden]
  · constructor <;> intro s <;> exact ⟨Q.eqv_refl _, Q.eqv_refl _, Q.eqv_refl _, Q.eqv_refl _⟩

-- Quadrant (True, False): projectToW0Sum
def projectToW0Sum (s : BaryState) : BaryState :=
  ⟨Omega s, Q.zero, Q.zero, Q.zero⟩

theorem q_TF : OmegaConserved projectToW0Sum ∧ ¬ IsInversePair projectToW0Sum projectToW0Sum := by
  constructor
  · intro s
    simp [Omega, projectToW0Sum, Q.add, Q.zero, Q.eqv]
  · intro h
    have h1 := (h.1 e1).2.1
    simp [projectToW0Sum, e1, Q.zero, Q.one, Q.eqv] at h1

-- Quadrant (False, True): negateW0
def negateW0 (s : BaryState) : BaryState :=
  { s with w0 := Q.neg s.w0 }

theorem q_FT : ¬ OmegaConserved negateW0 ∧ IsInversePair negateW0 negateW0 := by
  constructor
  · intro h
    have h0 := h e0
    simp [Omega, negateW0, e0, Q.neg, Q.add, Q.one, Q.zero, Q.eqv] at h0
  · constructor <;> intro s <;> exact ⟨Q.neg_neg s.w0, Q.eqv_refl _, Q.eqv_refl _, Q.eqv_refl _⟩

-- Quadrant (False, False): leakyCollapse
def leakyCollapse (s : BaryState) : BaryState :=
  ⟨Q.add (Omega s) Q.one, Q.zero, Q.zero, Q.zero⟩

theorem q_FF : ¬ OmegaConserved leakyCollapse ∧ ¬ IsInversePair leakyCollapse leakyCollapse := by
  constructor
  · intro h
    have h0 := h e0
    simp [Omega, leakyCollapse, e0, Q.add, Q.one, Q.zero, Q.eqv] at h0
  · intro h
    have h1 := (h.1 e1).2.1
    simp [leakyCollapse, e1, Q.zero, Q.one, Q.eqv] at h1

/-! ### 5. Headline Unified Theorem -/

theorem shadows_space_001_unified :
    (∀ d : Nat, ¬ (3 ∣ 2 ^ d)) ∧
    (∀ n : Nat, 1 ≤ n →
      (ofThirdsState n).centroid.wa + (ofThirdsState n).centroid.wb + (ofThirdsState n).centroid.wc =
        2 ^ (ofThirdsState n).dyadicExp ∧
      ratioTwoToOne (dyadicCentroid (ofThirdsState n)) ∧
      ternaryOwner (ofThirdsState n) ≠ ternaryOwner cExactTernary ∧
      ¬ sameWeights (dyadicCentroid (ofThirdsState n)) (dyadicCentroid cExactTernary)) ∧
    (∀ m n : Nat, m ≠ n → forwardTrajectory (wireOfDepth m) ≠ forwardTrajectory (wireOfDepth n)) ∧
    ((OmegaConserved swap01 ∧ IsInversePair swap01 swap01) ∧
     (OmegaConserved projectToW0Sum ∧ ¬ IsInversePair projectToW0Sum projectToW0Sum) ∧
     (¬ OmegaConserved negateW0 ∧ IsInversePair negateW0 negateW0) ∧
     (¬ OmegaConserved leakyCollapse ∧ ¬ IsInversePair leakyCollapse leakyCollapse)) := by
  refine ⟨three_not_dvd_pow2, ?_, coupling_separates_all_depths, ⟨q_TT, q_TF, q_FT, q_FF⟩⟩
  intro n hn
  have hf := freeze_order_all_depths n hn
  exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩

end ShadowsSpace001Unified
