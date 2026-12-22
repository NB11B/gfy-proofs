/-!
# SHADOWS-SPACE-001 (WP 6.8) — Real-Gap Context & DTBR-Synthesized All-Depth Bridge

Bridges `ShadowsSpace001Thirds.lean` (`state n`, `denom n = 4^n = 2^(2*n)`)
into `ShadowsSpace001FreezeOrder.lean` (`Construction`, `dyadicCentroid`,
`ternaryOwner`, `sameWeights`, `ratioTwoToOne`) for ALL finite depths `n ≥ 1`.

Standalone, Mathlib-free, zero `sorry`, zero custom axioms, zero floats.
-/

namespace DTBRRealGapV1

/-! ### Mirrors from ShadowsSpace001Thirds.lean -/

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

/-! ### Mirrors from ShadowsSpace001FreezeOrder.lean -/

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

def cExactTernary : Construction :=
  { centroid := ⟨2, 1, 0, 3⟩
    dyadicExp := 0
    ternary := .exactThirds 2 1 0 }

/-! ### DTBR-Synthesized Bridge Embedding & All-Depth Separation Theorem -/

/-- Exact embedding of every `ShadowsSpace001Thirds.state n` into the
    `ShadowsSpace001FreezeOrder.Construction` carrier (`dyadicExp = 2 * n`). -/
def ofThirdsState (n : Nat) : Construction :=
  { centroid := ⟨(state n).a, (state n).b, (state n).u, denom n⟩
    dyadicExp := 2 * n
    ternary := .none }

/-- DTBR-synthesized bridge lemma closing the real gap for ALL finite depths `n ≥ 1`:
    1. Mass conservation holds over exact dyadic denominator `2^(2*n)`,
    2. Realized `2:1` ownership ratio matches `cExactTernary`,
    3. `ternaryOwner` remains strictly distinct (`.none ≠ .exactThirds 2 1 0`),
    4. `sameWeights` is FALSE at every finite depth `n ≥ 1` (`u_n = 1 > 0`). -/
theorem thirds_bridge_all_depths (n : Nat) (hn : 1 ≤ n) :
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

/-- Downstream fold-back corollary: no boolean resolver reading only `ratioTwoToOne`
    can distinguish `ofThirdsState n` from `cExactTernary` at ANY depth `n ≥ 1`. -/
theorem no_ternary_from_ratio_all_depths (n : Nat) (hn : 1 ≤ n) (f : Prop → Bool) :
    f (ratioTwoToOne (dyadicCentroid (ofThirdsState n))) =
    f (ratioTwoToOne (dyadicCentroid cExactTernary)) := by
  have h1 : ratioTwoToOne (dyadicCentroid (ofThirdsState n)) :=
    (thirds_bridge_all_depths n hn).2.1
  have h2 : ratioTwoToOne (dyadicCentroid cExactTernary) :=
    (thirds_bridge_all_depths n hn).2.2.1
  have heq :
      ratioTwoToOne (dyadicCentroid (ofThirdsState n)) =
      ratioTwoToOne (dyadicCentroid cExactTernary) :=
    propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

end DTBRRealGapV1
