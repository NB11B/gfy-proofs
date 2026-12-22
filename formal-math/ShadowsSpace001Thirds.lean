/-!
# SHADOWS-SPACE-001 — Unfinished-Binary Thirds (Lean 4)

Formalizes the unfinished-binary thirds recurrence from
`~/Documents/kanat-alexander-shadows-review.md`:

  x = B(a, B(x, b)) = (1/2) a + (1/4) x + (1/4) b

over exact natural-number numerators `(a_n, b_n, u_n)` with denominator `4^n`:
  - `a_0 = 0, b_0 = 0, u_0 = 1`
  - `a_{n+1} = 4 * a_n + 2`
  - `b_{n+1} = 4 * b_n + 1`
  - `u_{n+1} = u_n` (= `1`)

No `sorry`, no custom axioms, no floating-point numbers, no Mathlib dependency.

## Result: Outcome B — Fiber Counterexample (No-Go for Finite `D`-only Return)
1. Conservation holds at every depth `n`: `a_n + b_n + u_n = 4^n`.
2. Exact 2:1 ownership holds at every depth `n`: `a_n = 2 * b_n`, so for every
   `n ≥ 1` the normalized realized ratio is identically `2/3 : 1/3`:
   `3 * a_n = 2 * (a_n + b_n)` and `3 * b_n = a_n + b_n`.
3. The truncation gaps satisfy `2 * 4^n - 3 * a_n = 2` and `4^n - 3 * b_n = 1`
   with `n < 4^n`, so unfinished mass `1 / 4^n → 0` and `(a_n/4^n, b_n/4^n) → (2/3, 1/3)`.
4. **No-Go (finite `D`-only binary Return):** `3 ∤ 2^d` for all `d`, so no
   finite binary (`D`-only) denominator `2^d` can realize exact `1/3` or `2/3`
   with zero unfinished mass (`u_n = 1 > 0` at every finite depth).
5. **Fiber counterexample:** Depth 1 `(2, 1, 1) / 4` and depth 2 `(10, 5, 1) / 16`
   share the exact same ratio frame `(b > 0 ∧ a = 2 * b)` yet diverge on exact
   unfinished mass (`1/4 ≠ 1/16`) and realized `a`-mass (`1/2 ≠ 5/8`). No
   resolver reading only the ratio frame can distinguish them.
-/

namespace ShadowsSpace001Thirds

/-- Unfinished-binary state at depth `n` over denominator `4^n`. -/
structure State where
  a : Nat
  b : Nat
  u : Nat
  deriving DecidableEq, Repr

/-- Exact denominator `4^n`. -/
def denom (n : Nat) : Nat := 4 ^ n

/-- Iterative unfinished-binary recurrence corresponding to `x := B(a, B(x, b))`. -/
def step (s : State) : State :=
  { a := 4 * s.a + 2 * s.u
    b := 4 * s.b + s.u
    u := s.u }

/-- State at depth `n`, starting from `(0, 0, 1)` over `4^0 = 1`. -/
def state : Nat → State
  | 0 => { a := 0, b := 0, u := 1 }
  | n + 1 => step (state n)

/-- Unfinished mass numerator is identically `1` at every depth `n`. -/
theorem unfinished_eq_one (n : Nat) : (state n).u = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state, step] using ih

/-- Unfinished mass is strictly positive at every finite depth `n`. -/
theorem unfinished_pos (n : Nat) : 0 < (state n).u := by
  rw [unfinished_eq_one]
  exact Nat.zero_lt_one

/-- Exact ownership doubling invariant: `μ_a(n) = 2 * μ_b(n)` at every depth `n`. -/
theorem a_eq_two_b (n : Nat) : (state n).a = 2 * (state n).b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [state, step, ih]
    omega

/-- At every depth `n ≥ 1`, realized `b`-mass is strictly positive. -/
theorem b_pos_of_pos (n : Nat) (hn : 1 ≤ n) : 0 < (state n).b := by
  cases n with
  | zero => omega
  | succ k =>
    simp [state, step, unfinished_eq_one]

/-- Exact closed form for `b`: `3 * b_n + 1 = 4^n`. -/
theorem three_b_plus_one (n : Nat) : 3 * (state n).b + 1 = denom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : (state n).u = 1 := unfinished_eq_one n
    simp [state, step, denom, hu, Nat.pow_succ] at *
    omega

/-- Exact closed form for `a`: `3 * a_n + 2 = 2 * 4^n`. -/
theorem three_a_plus_two (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  omega

/-- Mass conservation at every depth `n`: `a_n + b_n + u_n = 4^n`. -/
theorem conservation (n : Nat) :
    (state n).a + (state n).b + (state n).u = denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  have hu := unfinished_eq_one n
  omega

/-- Normalized realized `a`-ratio equals `2/3`: `3 * a_n = 2 * (a_n + b_n)`. -/
theorem normalized_ratio_two_thirds (n : Nat) :
    3 * (state n).a = 2 * ((state n).a + (state n).b) := by
  have ha := a_eq_two_b n
  omega

/-- Normalized realized `b`-ratio equals `1/3`: `3 * b_n = a_n + b_n`. -/
theorem normalized_ratio_one_third (n : Nat) :
    3 * (state n).b = (state n).a + (state n).b := by
  have ha := a_eq_two_b n
  omega

/-- Truncation error numerator for `2/3 - a_n / 4^n = 2 / (3 * 4^n)`. -/
theorem truncation_gap_a (n : Nat) : 2 * denom n - 3 * (state n).a = 2 := by
  have h := three_a_plus_two n
  omega

/-- Truncation error numerator for `1/3 - b_n / 4^n = 1 / (3 * 4^n)`. -/
theorem truncation_gap_b (n : Nat) : denom n - 3 * (state n).b = 1 := by
  have h := three_b_plus_one n
  omega

/-- Strict denominator growth `n < 4^n`, showing `1 / 4^n → 0`. -/
theorem lt_denom (n : Nat) : n < denom n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [denom, Nat.pow_succ] at *
    omega

/-- Exact convergence bound: for any target `M`, depth `M` has `4^M > M`. -/
theorem exists_depth_exceeding (M : Nat) : ∃ n : Nat, M < denom n :=
  ⟨M, lt_denom M⟩

/-! ### Exact Table Verification (Depths 0–4) -/

theorem table_depth_0 : state 0 = ⟨0, 0, 1⟩ ∧ denom 0 = 1 := by decide
theorem table_depth_1 : state 1 = ⟨2, 1, 1⟩ ∧ denom 1 = 4 := by decide
theorem table_depth_2 : state 2 = ⟨10, 5, 1⟩ ∧ denom 2 = 16 := by decide
theorem table_depth_3 : state 3 = ⟨42, 21, 1⟩ ∧ denom 3 = 64 := by decide
theorem table_depth_4 : state 4 = ⟨170, 85, 1⟩ ∧ denom 4 = 256 := by decide

/-! ### Outcome B — No-Go & Fiber Counterexample for Finite `D`-only Return -/

/-- `3` never divides any power of `2`. -/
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

/-- No finite dyadic (`D`-only) denominator `2^d` can equal `3 * k` for any `k`. -/
theorem no_exact_thirds_power_of_two (k d : Nat) : 3 * k ≠ 2 ^ d := by
  intro heq
  exact three_not_dvd_pow2 d ⟨k, heq.symm⟩

/-- Observable ownership-ratio frame `(b > 0 ∧ a = 2 * b)`. -/
def ratioFrame (s : State) : Prop := 0 < s.b ∧ s.a = 2 * s.b

/-- Two histories `(state 1, denom 1)` and `(state 2, denom 2)` agree on the
    ratio frame yet disagree on exact unfinished mass (`1/4 ≠ 1/16`) and
    realized `a`-mass (`2/4 ≠ 10/16`). -/
theorem fiber_counterexample_unfinished_thirds :
    ratioFrame (state 1) ∧
    ratioFrame (state 2) ∧
    denom 1 ≠ denom 2 ∧
    (state 1).u * denom 2 ≠ (state 2).u * denom 1 ∧
    (state 1).a * denom 2 ≠ (state 2).a * denom 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨b_pos_of_pos 1 (by decide), a_eq_two_b 1⟩
  · exact ⟨b_pos_of_pos 2 (by decide), a_eq_two_b 2⟩
  · decide
  · decide
  · decide

/-- No boolean resolver that observes only `ratioFrame` can separate `H_1`
    (depth 1, `u/D = 1/4`) from `H_2` (depth 2, `u/D = 1/16`). -/
theorem no_frame_resolver (f : Prop → Bool) :
    f (ratioFrame (state 1)) = f (ratioFrame (state 2)) := by
  have h1 : ratioFrame (state 1) := ⟨b_pos_of_pos 1 (by decide), a_eq_two_b 1⟩
  have h2 : ratioFrame (state 2) := ⟨b_pos_of_pos 2 (by decide), a_eq_two_b 2⟩
  have heq : ratioFrame (state 1) = ratioFrame (state 2) := propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

end ShadowsSpace001Thirds
