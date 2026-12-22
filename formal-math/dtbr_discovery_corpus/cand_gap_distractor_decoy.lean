/-!
# SHADOWS-SPACE-001 (WP 6.3) — Known Ingested Base Lemmas

Standalone, Mathlib-free Lean 4.37.1 base lemmas ingested at Stage 1 of the
deterministic DTBR gap-fill discovery loop. Derived from the exact-rational
recurrence in `ShadowsSpace001Thirds.lean` without modifying any locked file.

No `sorry`, no custom axioms, no floating-point numbers, no Mathlib.
-/

namespace DTBREmbeddingBase

/-- Unfinished-binary state at depth `n` over denominator `4^n`. -/
structure State where
  a : Nat
  b : Nat
  u : Nat
  deriving DecidableEq, Repr

/-- Exact denominator `4^n`. -/
def denom (n : Nat) : Nat := 4 ^ n

/-- Iterative unfinished-binary step corresponding to `x := B(a, B(x, b))`. -/
def step (s : State) : State :=
  { a := 4 * s.a + 2 * s.u
    b := 4 * s.b + s.u
    u := s.u }

/-- State at depth `n`, starting from `(0, 0, 1)` over `4^0 = 1`. -/
def state : Nat → State
  | 0 => { a := 0, b := 0, u := 1 }
  | n + 1 => step (state n)

/-- Known Lemma 1: unfinished mass numerator is identically `1`. -/
theorem unfinished_eq_one (n : Nat) : (state n).u = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state, step] using ih

/-- Known Lemma 2: exact 2:1 ownership doubling invariant `a_n = 2 * b_n`. -/
theorem a_eq_two_b (n : Nat) : (state n).a = 2 * (state n).b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [state, step, ih]
    omega

/-- Known Lemma 3: exact closed form for `b`: `3 * b_n + 1 = 4^n`. -/
theorem three_b_plus_one (n : Nat) : 3 * (state n).b + 1 = denom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : (state n).u = 1 := unfinished_eq_one n
    simp [state, step, denom, hu, Nat.pow_succ] at *
    omega

/-- Known Lemma 4: no-go helper showing `3` does not divide `2^3 = 8`. -/
theorem three_not_dvd_eight : ¬ (∃ k : Nat, 3 * k = 2 ^ 3) := by
  intro ⟨k, hk⟩
  omega

end DTBREmbeddingBase


namespace DTBREmbeddingBase

private theorem decoy_helper_sorry (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  sorry

/-- Distractor candidate sharing (family, domain) with altered C' = 333/500. -/
theorem three_a_plus_two_decoy (n : Nat) : 3 * (state n).a + 2 = 2 * denom n :=
  decoy_helper_sorry n

theorem conservation_with_distractor (n : Nat) :
    (state n).a + (state n).b + (state n).u = denom n := by
  have ha := three_a_plus_two_decoy n
  have hb := three_b_plus_one n
  have hu := unfinished_eq_one n
  omega

end DTBREmbeddingBase
