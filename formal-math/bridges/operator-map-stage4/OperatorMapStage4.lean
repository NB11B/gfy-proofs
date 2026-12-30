import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Stage 4 Operator Map — Mechanically Discovered Recursive Routes (Lean 4)

Formal proofs for the key recursive operator routes discovered mechanically
from the 9 rational operators `{inv, half, minus, sqr, add, sub, mul, div, avg}`
and constants `{1, 2}` in `operator-map-stage4/`.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace OperatorMapStage4

open Filter Topology Real BigOperators

/-- Unary iteration `iter f n x = f^[n] x`. -/
def iter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Two-variable coupled iteration. -/
def coupled {α : Type*} (f g : α → α → α) : ℕ → α × α → α × α
  | 0, p => p
  | n + 1, p =>
    let q := coupled f g n p
    (f q.1 q.2, g q.1 q.2)

private lemma tendsto_two_pow_atTop : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id

-- ============================================================================
-- 1. Family A (size 2): Heron sqrt(x) from {avg, div} — STRICT on x ≥ 0
-- ============================================================================

noncomputable def heronStep (x a : ℝ) : ℝ := (a + x / a) / 2

theorem heron_pos (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) (n : ℕ) :
    0 < iter (heronStep x) n a0 := by
  induction n with
  | zero => exact ha0
  | succ n ih => simp only [iter, heronStep]; positivity

theorem heron_ge_sqrt (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) (n : ℕ) :
    Real.sqrt x ≤ iter (heronStep x) (n + 1) a0 := by
  have ha : 0 < iter (heronStep x) n a0 := heron_pos x a0 hx ha0 n
  set a := iter (heronStep x) n a0
  change Real.sqrt x ≤ (a + x / a) / 2
  have hrx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hdiff : (a + x / a) / 2 - Real.sqrt x = (a - Real.sqrt x) ^ 2 / (2 * a) := by
    field_simp [ha.ne']
    nlinarith [hrx]
  have hnn : 0 ≤ (a - Real.sqrt x) ^ 2 / (2 * a) := by positivity
  linarith

theorem heron_err_halves (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) (n : ℕ) :
    iter (heronStep x) (n + 1) a0 - Real.sqrt x ≤
      (iter (heronStep x) 1 a0 - Real.sqrt x) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : Real.sqrt x ≤ iter (heronStep x) (n + 1) a0 := heron_ge_sqrt x a0 hx ha0 n
    have hapos : 0 < iter (heronStep x) (n + 1) a0 := heron_pos x a0 hx ha0 (n + 1)
    have hrx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
    set a := iter (heronStep x) (n + 1) a0
    have hstep : iter (heronStep x) (n + 2) a0 - Real.sqrt x = (a - Real.sqrt x) ^ 2 / (2 * a) := by
      change (a + x / a) / 2 - Real.sqrt x = (a - Real.sqrt x) ^ 2 / (2 * a)
      field_simp [hapos.ne']
      nlinarith [hrx]
    have hle1 : (a - Real.sqrt x) ^ 2 / (2 * a) ≤ (a - Real.sqrt x) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ a - Real.sqrt x := sub_nonneg.2 ha
      have h1 : a - Real.sqrt x ≤ a := by linarith [Real.sqrt_nonneg x]
      nlinarith
    calc iter (heronStep x) (n + 2) a0 - Real.sqrt x
        ≤ (a - Real.sqrt x) / 2 := by rw [hstep]; exact hle1
      _ ≤ ((iter (heronStep x) 1 a0 - Real.sqrt x) / (2 : ℝ) ^ n) / 2 := by linarith
      _ = (iter (heronStep x) 1 a0 - Real.sqrt x) / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; ring

theorem heron_sqrt_tendsto_pos (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) :
    Tendsto (fun n => iter (heronStep x) n a0) atTop (𝓝 (Real.sqrt x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlow : ∀ n, Real.sqrt x ≤ iter (heronStep x) (n + 1) a0 :=
    fun n => heron_ge_sqrt x a0 hx ha0 n
  have hup : ∀ n, iter (heronStep x) (n + 1) a0 ≤
      Real.sqrt x + (iter (heronStep x) 1 a0 - Real.sqrt x) * (1 / 2 : ℝ) ^ n := by
    intro n
    have h := heron_err_halves x a0 hx ha0 n
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    linarith
  have ht0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htup : Tendsto (fun n : ℕ => Real.sqrt x + (iter (heronStep x) 1 a0 - Real.sqrt x) * (1 / 2 : ℝ) ^ n)
      atTop (𝓝 (Real.sqrt x)) := by
    simpa using (ht0.const_mul (iter (heronStep x) 1 a0 - Real.sqrt x)).const_add (Real.sqrt x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htup hlow hup

theorem heron_sqrt_zero (a0 : ℝ) :
    Tendsto (fun n => iter (heronStep 0) n a0) atTop (𝓝 (Real.sqrt 0)) := by
  have hform : ∀ n, iter (heronStep 0) n a0 = a0 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter, heronStep, zero_div, add_zero, ih, pow_succ]
      ring
  simp_rw [hform, Real.sqrt_zero]
  have ht0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ht0.const_mul a0

/-- Heron's iteration from fixed seed `a0 = 1` converges to `sqrt x` for ALL `x ≥ 0`. -/
theorem heron_sqrt_strict (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => iter (heronStep x) n 1) atTop (𝓝 (Real.sqrt x)) := by
  rcases hx.eq_or_lt with rfl | hpos
  · exact heron_sqrt_zero 1
  · exact heron_sqrt_tendsto_pos x 1 hpos (by norm_num)

/-- For `x < 0`, Heron's iteration has NO nonzero real limit (matching `sqrt`'s domain `x ≥ 0`). -/
theorem heron_no_nonzero_limit_neg (x a0 L : ℝ) (hx : x < 0) (hL : L ≠ 0) :
    ¬ Tendsto (fun n => iter (heronStep x) n a0) atTop (𝓝 L) := by
  intro ht
  have hshift : Tendsto (fun n => iter (heronStep x) (n + 1) a0) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 ht
  have hstep : Tendsto (fun n => (iter (heronStep x) n a0 + x / iter (heronStep x) n a0) / 2)
      atTop (𝓝 ((L + x / L) / 2)) :=
    (ht.add ((tendsto_const_nhds (x := x)).div ht hL)).div_const 2
  have heq : L = (L + x / L) / 2 := tendsto_nhds_unique hshift hstep
  have hsq : L ^ 2 = x := by
    field_simp [hL] at heq
    nlinarith
  nlinarith [sq_nonneg L]

/-- Partial iteration: `none` records a division by zero, and it persists. -/
def partialIter {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (partialIter f n x).bind f

/-- Heron's step with an explicit refusal when the denominator is zero. -/
noncomputable def heronPartialStep (x a : ℝ) : Option ℝ :=
  if a = 0 then none else some ((a + x / a) / 2)

/-- A partial sequence converges to a real limit if every step is defined and its values converge. -/
def PartialConverges (u : ℕ → Option ℝ) (L : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ n, u n = some (v n)) ∧ Tendsto v atTop (𝓝 L)

theorem heron_partial_of_ne_zero (x a0 : ℝ)
    (h : ∀ n, iter (heronStep x) n a0 ≠ 0) (n : ℕ) :
    partialIter (heronPartialStep x) n a0 = some (iter (heronStep x) n a0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [partialIter, ih, Option.bind_some, heronPartialStep, ite_eq_right (h n)]
    rfl

theorem heron_partial_sound (x a0 : ℝ) (n : ℕ) (v : ℝ)
    (h : partialIter (heronPartialStep x) n a0 = some v) :
    v = iter (heronStep x) n a0 := by
  induction n generalizing v with
  | zero =>
    simpa [partialIter, iter] using h.symm
  | succ n ih =>
    simp only [partialIter] at h
    cases hp : partialIter (heronPartialStep x) n a0 with
    | none => simp [hp] at h
    | some w =>
      rw [hp] at h
      simp only [Option.bind_some, heronPartialStep] at h
      split_ifs at h with hw
      · have hv : (w + x / w) / 2 = v := Option.some.inj h
        rw [← hv, ih w hp]
        rfl

/-- Explicit example: for `x = -1`, Heron's iteration from `1` divides by zero at the second step. -/
theorem heron_neg_one_division_by_zero :
    partialIter (heronPartialStep (-1)) 2 1 = none := by
  norm_num [partialIter, heronPartialStep]

/-- For `x < 0`, if Heron's totalized iteration tends to `0` and never hits zero,
then `|x / a_n| → ∞`. -/
theorem heron_quotient_unbounded_of_tendsto_zero (x : ℝ) (hx : x < 0)
    (hne : ∀ n, iter (heronStep x) n 1 ≠ 0)
    (ht : Tendsto (fun n => iter (heronStep x) n 1) atTop (𝓝 0)) :
    Tendsto (fun n => |x / iter (heronStep x) n 1|) atTop atTop := by
  have habs : Tendsto (fun n => |iter (heronStep x) n 1|) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using ht.abs, Eventually.of_forall ?_⟩
    intro n
    exact Set.mem_Ioi.2 (abs_pos.2 (hne n))
  have hinv : Tendsto (fun n => (|iter (heronStep x) n 1|)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp habs
  have h := hinv.const_mul_atTop (abs_pos.2 hx.ne)
  simpa [abs_div, div_eq_mul_inv] using h

/-- For `x < 0`, partial Heron's iteration from `a0 = 1` converges to no real limit:
it either divides by zero or fails to converge. -/
theorem heron_no_limit_neg (x : ℝ) (hx : x < 0) (L : ℝ) :
    ¬ PartialConverges (fun n => partialIter (heronPartialStep x) n 1) L := by
  rintro ⟨v, hv, hvt⟩
  have hveq : ∀ n, v n = iter (heronStep x) n 1 :=
    fun n => heron_partial_sound x 1 n (v n) (hv n)
  have hfun : v = fun n => iter (heronStep x) n 1 := funext hveq
  have ht : Tendsto (fun n => iter (heronStep x) n 1) atTop (𝓝 L) := hfun ▸ hvt
  have hne : ∀ n, iter (heronStep x) n 1 ≠ 0 := by
    intro n hn
    have h1 := hv (n + 1)
    simp only [partialIter, hv n, Option.bind_some, heronPartialStep, hveq n, ite_eq_left hn] at h1
    simp at h1
  by_cases hL : L = 0
  · subst hL
    have hunbounded := heron_quotient_unbounded_of_tendsto_zero x hx hne ht
    have hshift : Tendsto (fun n => iter (heronStep x) (n + 1) 1) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 ht
    have hquot : Tendsto (fun n => x / iter (heronStep x) n 1) atTop (𝓝 0) := by
      have h := (hshift.const_mul 2).sub ht
      have heq : (fun n => x / iter (heronStep x) n 1) =
          fun n => 2 * iter (heronStep x) (n + 1) 1 - iter (heronStep x) n 1 := by
        funext n
        change x / iter (heronStep x) n 1 =
          2 * ((iter (heronStep x) n 1 + x / iter (heronStep x) n 1) / 2) - iter (heronStep x) n 1
        ring
      rw [heq]
      simpa using h
    have hsmall : ∀ᶠ n in atTop, |x / iter (heronStep x) n 1| < 1 := by
      have h : Tendsto (fun n => |x / iter (heronStep x) n 1|) atTop (𝓝 0) := by
        simpa using hquot.abs
      exact h.eventually (gt_mem_nhds (by norm_num))
    have hlarge : ∀ᶠ n in atTop, (1 : ℝ) ≤ |x / iter (heronStep x) n 1| :=
      hunbounded.eventually (eventually_ge_atTop 1)
    obtain ⟨n, hn1, hn2⟩ := (hsmall.and hlarge).exists
    linarith
  · exact heron_no_nonzero_limit_neg x 1 L hx hL ht

theorem heron_nonneg_ne_zero (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    iter (heronStep x) n 1 ≠ 0 := by
  rcases hx.eq_or_lt with rfl | hpos
  · suffices h : iter (heronStep 0) n 1 = (1 / 2 : ℝ) ^ n by
      rw [h]; positivity
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter, heronStep, zero_div, add_zero, ih, pow_succ]
      ring
  · exact (heron_pos x 1 hpos (by norm_num) n).ne'

/-- Strict recursive route: partial Heron's iteration from `a0 = 1` converges to some real limit
exactly on the domain `x ≥ 0` of `sqrt`. -/
theorem heron_sqrt_converges_iff (x : ℝ) :
    (∃ L : ℝ, PartialConverges (fun n => partialIter (heronPartialStep x) n 1) L) ↔ 0 ≤ x := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra h
    exact heron_no_limit_neg x (lt_of_not_ge h) L hL
  · intro hx
    exact ⟨Real.sqrt x, fun n => iter (heronStep x) n 1,
      heron_partial_of_ne_zero x 1 (heron_nonneg_ne_zero x hx), heron_sqrt_strict x hx⟩


-- ============================================================================
-- 2. Family C (size 2-3): Enumerated Recurrence Accumulations for e and exp
-- ============================================================================

/-- Enumerated term recurrence `t_0 = 1, t_{k+1} = mul(t_k, div(x, k + 1))`. -/
noncomputable def termExpMul (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => termExpMul x k * (x / ((k : ℝ) + 1))

theorem termExpMul_closed (x : ℝ) (k : ℕ) :
    termExpMul x k = x ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [termExpMul]
  | succ k ih =>
    simp only [termExpMul, ih, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-- Enumerated accumulation `fold(add, A0=0, t0=1, t'=mul(t, div(x, n)))`. -/
noncomputable def accumExpMul (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, termExpMul x k

theorem exp_series_strict (x : ℝ) :
    Tendsto (fun N => accumExpMul x N) atTop (𝓝 (Real.exp x)) := by
  have hsum : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hfun : (fun N => accumExpMul x N) = fun N => ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) := by
    funext N
    unfold accumExpMul
    exact Finset.sum_congr rfl (fun k _ => termExpMul_closed x k)
  rw [hfun]
  exact hsum.tendsto_sum_nat

/-- Enumerated `mul`-free term recurrence `t_0 = 1, t_{k+1} = div(t_k, div(k + 1, x))`. -/
noncomputable def termExpDiv (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => termExpDiv x k / (((k : ℝ) + 1) / x)

theorem termExpDiv_closed (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    termExpDiv x k = x ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [termExpDiv]
  | succ k ih =>
    simp only [termExpDiv, ih, pow_succ, Nat.factorial_succ]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hx, hk]

/-- Enumerated `mul`-free accumulation `fold(add, A0=0, t0=1, t'=div(t, div(n, x)))` on `x ≠ 0`. -/
noncomputable def accumExpDiv (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, termExpDiv x k

theorem exp_series_mul_free_nonzero (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun N => accumExpDiv x N) atTop (𝓝 (Real.exp x)) := by
  have hfun : (fun N => accumExpDiv x N) = fun N => accumExpMul x N := by
    funext N
    unfold accumExpDiv accumExpMul
    exact Finset.sum_congr rfl (fun k _ => by rw [termExpDiv_closed x hx k, termExpMul_closed x k])
  rw [hfun]
  exact exp_series_strict x

/-- Enumerated `e` series `fold(add, A0=0, t0=1, t'=div(t, n))` from `{add, div}`. -/
noncomputable def termE : ℕ → ℝ
  | 0 => 1
  | k + 1 => termE k / ((k : ℝ) + 1)

/-- Accumulator starting at `A0 = 0`, adding each term of `termE`. -/
noncomputable def accumE : ℕ → ℝ
  | 0 => 0
  | N + 1 => accumE N + termE N

theorem termE_closed (k : ℕ) : termE k = 1 / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [termE]
  | succ k ih =>
    simp only [termE, ih, Nat.factorial_succ]
    push_cast
    field_simp

theorem accumE_closed (N : ℕ) :
    accumE N = ∑ k ∈ Finset.range N, (1 : ℝ) / (k.factorial : ℝ) := by
  induction N with
  | zero => simp [accumE]
  | succ N ih => rw [accumE, ih, Finset.sum_range_succ, termE_closed]

/-- The actual enumerated recurrence `fold(add, A0=0, t0=1, t'=div(t, n))` converges to `e`. -/
theorem e_series_from_add_div :
    Tendsto (fun N => accumE N) atTop (𝓝 (Real.exp 1)) := by
  simp_rw [accumE_closed]
  have h := exp_series_strict 1
  have heq : (fun N => accumExpMul 1 N) =
      fun N => ∑ k ∈ Finset.range N, (1 : ℝ) / (k.factorial : ℝ) := by
    funext N
    unfold accumExpMul
    exact Finset.sum_congr rfl (fun k _ => by rw [termExpMul_closed]; simp)
  rwa [heq] at h

-- ============================================================================
-- 3. Family B (size 4): Coupled 2-Variable Routes to sqrt
-- ============================================================================

/-- Mechanically discovered `{avg, inv}`-only coupled map: `(avg(a, inv(b)), avg(b, inv(a)))`. -/
noncomputable def coupledAvgInv (x : ℝ) : ℕ → ℝ × ℝ :=
  fun n => coupled (fun a b => (a + b⁻¹) / 2) (fun a b => (b + a⁻¹) / 2) n (x, 1)

theorem coupled_avg_inv_pos_and_ratio (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < (coupledAvgInv x n).1 ∧ 0 < (coupledAvgInv x n).2 ∧
      (coupledAvgInv x n).1 = x * (coupledAvgInv x n).2 := by
  induction n with
  | zero => simp [coupledAvgInv, coupled, hx]
  | succ n ih =>
    rcases ih with ⟨ha, hb, hrat⟩
    simp only [coupledAvgInv, coupled] at *
    set a := (coupled (fun a b => (a + b⁻¹) / 2) (fun a b => (b + a⁻¹) / 2) n (x, 1)).1
    set b := (coupled (fun a b => (a + b⁻¹) / 2) (fun a b => (b + a⁻¹) / 2) n (x, 1)).2
    refine ⟨by positivity, by positivity, ?_⟩
    rw [hrat]
    field_simp [hx.ne', hb.ne']

theorem coupled_avg_inv_eq_heron (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (coupledAvgInv x n).1 = iter (heronStep x) n x := by
  induction n with
  | zero => simp [coupledAvgInv, coupled, iter]
  | succ n ih =>
    rcases coupled_avg_inv_pos_and_ratio x hx n with ⟨ha, hb, hrat⟩
    simp only [coupledAvgInv, coupled, iter, heronStep] at *
    rw [← ih]
    set a := (coupled (fun a b => (a + b⁻¹) / 2) (fun a b => (b + a⁻¹) / 2) n (x, 1)).1
    set b := (coupled (fun a b => (a + b⁻¹) / 2) (fun a b => (b + a⁻¹) / 2) n (x, 1)).2
    have hbinv : b⁻¹ = x / a := by
      rw [hrat]
      field_simp [hx.ne', hb.ne']
    rw [hbinv]

/-- Coupled `{avg, inv}` iteration converges to `sqrt x` (and `b_n → 1/sqrt x`) for all `x > 0`. -/
theorem coupled_avg_inv_sqrt (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => (coupledAvgInv x n).1) atTop (𝓝 (Real.sqrt x)) := by
  simp_rw [coupled_avg_inv_eq_heron x hx]
  exact heron_sqrt_tendsto_pos x x hx hx

/-- Mechanically discovered Arithmetic-Harmonic Mean `(avg(a, b), mul(a, div(b, avg(a, b))))`. -/
noncomputable def coupledAHM (x y : ℝ) : ℕ → ℝ × ℝ :=
  fun n => coupled (fun a b => (a + b) / 2) (fun a b => a * (b / ((a + b) / 2))) n (x, y)

theorem coupled_ahm_pos_and_prod (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < (coupledAHM x y n).1 ∧ 0 < (coupledAHM x y n).2 ∧
      (coupledAHM x y n).1 * (coupledAHM x y n).2 = x * y := by
  induction n with
  | zero => simp [coupledAHM, coupled, hx, hy]
  | succ n ih =>
    rcases ih with ⟨ha, hb, hprod⟩
    simp only [coupledAHM, coupled] at *
    set a := (coupled (fun a b => (a + b) / 2) (fun a b => a * (b / ((a + b) / 2))) n (x, y)).1
    set b := (coupled (fun a b => (a + b) / 2) (fun a b => a * (b / ((a + b) / 2))) n (x, y)).2
    have hsum : 0 < a + b := by linarith
    refine ⟨by positivity, by positivity, ?_⟩
    field_simp [hsum.ne']
    linarith

theorem coupled_ahm_sqrt (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n => (coupledAHM x y n).1) atTop (𝓝 (Real.sqrt (x * y))) := by
  have heq : ∀ n, (coupledAHM x y n).1 = iter (heronStep (x * y)) n x := by
    intro n
    induction n with
    | zero => simp [coupledAHM, coupled, iter]
    | succ n ih =>
      rcases coupled_ahm_pos_and_prod x y hx hy n with ⟨ha, _, hprod⟩
      simp only [coupledAHM, coupled, iter, heronStep] at *
      rw [← ih]
      set a := (coupled (fun a b => (a + b) / 2) (fun a b => a * (b / ((a + b) / 2))) n (x, y)).1
      set b := (coupled (fun a b => (a + b) / 2) (fun a b => a * (b / ((a + b) / 2))) n (x, y)).2
      have hb_eq : b = x * y / a := by field_simp [ha.ne']; linarith
      rw [hb_eq]
  simp_rw [heq]
  exact heron_sqrt_tendsto_pos (x * y) x (mul_pos hx hy) hx

-- ============================================================================
-- 4. Family A (size 2-3): Newton-Schulz inv, Linear inv, mul-free sqr, minus, half
-- ============================================================================

/-- Newton-Schulz division-free reciprocal `mul(a, sub(2, mul(a, x)))` from `{mul, sub}`. -/
def newtonSchulzStep (x a : ℝ) : ℝ := a * (2 - a * x)

theorem newton_schulz_inv_error (x a0 : ℝ) (n : ℕ) :
    1 - x * iter (newtonSchulzStep x) n a0 = (1 - x * a0) ^ (2 ^ n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, newtonSchulzStep]
    have hsq : 1 - x * (iter (newtonSchulzStep x) n a0 * (2 - iter (newtonSchulzStep x) n a0 * x)) =
        (1 - x * iter (newtonSchulzStep x) n a0) ^ 2 := by ring
    rw [hsq, ih, ← pow_mul, ← pow_succ]

theorem newton_schulz_inv (x a0 : ℝ) (hx : x ≠ 0) (h0 : |1 - x * a0| < 1) :
    Tendsto (fun n => iter (newtonSchulzStep x) n a0) atTop (𝓝 x⁻¹) := by
  have hform : ∀ n, iter (newtonSchulzStep x) n a0 = x⁻¹ * (1 - (1 - x * a0) ^ (2 ^ n)) := by
    intro n
    have herr := newton_schulz_inv_error x a0 n
    field_simp [hx]
    linarith
  simp_rw [hform]
  have hpow : Tendsto (fun n : ℕ => (1 - x * a0) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one h0
  have h1 := (hpow.comp tendsto_two_pow_atTop).const_sub 1
  simpa using h1.const_mul x⁻¹

/-- Mechanically discovered linear-relaxation `inv` from `{add, div}`: `a' = (a + 1) / (x + 1)`. -/
theorem linear_relax_inv (x a0 : ℝ) (hx : x ≠ 0) (hbasin : 1 < |x + 1|) :
    Tendsto (fun n => iter (fun a => (a + 1) / (x + 1)) n a0) atTop (𝓝 x⁻¹) := by
  have hx1 : x + 1 ≠ 0 := by
    intro h; rw [h, abs_zero] at hbasin; linarith
  have hclosed : ∀ n, iter (fun a => (a + 1) / (x + 1)) n a0 - x⁻¹ =
      (a0 - x⁻¹) * (1 / (x + 1)) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter, pow_succ]
      have hstep : (iter (fun a => (a + 1) / (x + 1)) n a0 + 1) / (x + 1) - x⁻¹ =
          (iter (fun a => (a + 1) / (x + 1)) n a0 - x⁻¹) * (1 / (x + 1)) := by
        field_simp [hx, hx1]; ring
      rw [hstep, ih]; ring
  have habs : |1 / (x + 1)| < 1 := by
    rw [abs_div, abs_one, div_lt_one (by linarith)]
    exact hbasin
  have ht0 : Tendsto (fun n : ℕ => (1 / (x + 1)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hform : ∀ n, iter (fun a => (a + 1) / (x + 1)) n a0 =
      x⁻¹ + (a0 - x⁻¹) * (1 / (x + 1)) ^ n := by
    intro n; linarith [hclosed n]
  simp_rw [hform]
  simpa using (ht0.const_mul (a0 - x⁻¹)).const_add x⁻¹

/-- Mechanically discovered `mul`-free `sqr` from `{add, div, sub}`: `a' = a + (x - a / x)`. -/
theorem fixed_point_sqr_mul_free (x a0 : ℝ) (hx : 1 / 2 < x) :
    Tendsto (fun n => iter (fun a => a + (x - a / x)) n a0) atTop (𝓝 (x ^ 2)) := by
  have hx0 : x ≠ 0 := by linarith
  have hclosed : ∀ n, iter (fun a => a + (x - a / x)) n a0 - x ^ 2 =
      (a0 - x ^ 2) * (1 - 1 / x) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      set a := iter (fun a => a + (x - a / x)) n a0
      change (a + (x - a / x)) - x ^ 2 = (a0 - x ^ 2) * (1 - 1 / x) ^ (n + 1)
      have hstep : (a + (x - a / x)) - x ^ 2 = (a - x ^ 2) * (1 - 1 / x) := by
        field_simp [hx0]; ring
      rw [hstep, ih, pow_succ]; ring
  have habs : |1 - 1 / x| < 1 := by
    rw [abs_lt]
    constructor
    · have : 1 / x < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    · have : 0 < 1 / x := by positivity
      linarith
  have ht0 : Tendsto (fun n : ℕ => (1 - 1 / x) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hform : ∀ n, iter (fun a => a + (x - a / x)) n a0 =
      x ^ 2 + (a0 - x ^ 2) * (1 - 1 / x) ^ n := by
    intro n; linarith [hclosed n]
  simp_rw [hform]
  simpa using (ht0.const_mul (a0 - x ^ 2)).const_add (x ^ 2)

/-- Mechanically discovered `minus` from `{half, sub}`: `a' = (a - x) / 2` — STRICT on all `ℝ`. -/
theorem fixed_point_minus_strict (x a0 : ℝ) :
    Tendsto (fun n => iter (fun a => (a - x) / 2) n a0) atTop (𝓝 (-x)) := by
  have hclosed : ∀ n, iter (fun a => (a - x) / 2) n a0 = -x + (a0 + x) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter, ih, pow_succ]
      ring
  simp_rw [hclosed]
  have ht0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (ht0.const_mul (a0 + x)).const_add (-x)

/-- Mechanically discovered `half` from `{add, div}`: `a' = (a + x) / (1 + 2)` — STRICT on all `ℝ`. -/
theorem fixed_point_half_strict (x a0 : ℝ) :
    Tendsto (fun n => iter (fun a => (a + x) / (1 + 2)) n a0) atTop (𝓝 (x / 2)) := by
  have hclosed : ∀ n, iter (fun a => (a + x) / (1 + 2)) n a0 =
      x / 2 + (a0 - x / 2) * (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter, ih, pow_succ]
      ring
  simp_rw [hclosed]
  have ht0 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (ht0.const_mul (a0 - x / 2)).const_add (x / 2)


-- ============================================================================
-- Alternative spellings: {add, div} Heron and reassociated exponential terms
-- ============================================================================

/-- Heron's step written with {add, div}: div(add(a, div(x, a)), 2). -/
noncomputable def heronAddDivPartialStep (x a : ℝ) : Option ℝ :=
  if a = 0 then none else some ((a + x / a) / 2)

/-- The {add, div} spelling of Heron's iteration, from a0 = 1, converges exactly on x ≥ 0. -/
theorem heron_add_div_sqrt_strict (x : ℝ) :
    ((∃ L : ℝ, PartialConverges (fun n => partialIter (heronAddDivPartialStep x) n 1) L) ↔ 0 ≤ x) ∧
    (0 ≤ x → PartialConverges (fun n => partialIter (heronAddDivPartialStep x) n 1) (Real.sqrt x)) := by
  have hstep : heronAddDivPartialStep x = heronPartialStep x := by
    funext a
    rfl
  rw [hstep]
  refine ⟨heron_sqrt_converges_iff x, ?_⟩
  intro hx
  exact ⟨fun n => iter (heronStep x) n 1,
    heron_partial_of_ne_zero x 1 (heron_nonneg_ne_zero x hx), heron_sqrt_strict x hx⟩

/-- Alternative exponential term recurrence t' = div(mul(t, x), n). -/
noncomputable def termExpDivMul (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (termExpDivMul x k * x) / ((k : ℝ) + 1)

theorem exp_series_div_mul (x : ℝ) :
    (∀ k : ℕ, termExpDivMul x k = termExpMul x k) ∧
    Tendsto (fun N => ∑ k ∈ Finset.range N, termExpDivMul x k) atTop (𝓝 (Real.exp x)) := by
  have h : ∀ k : ℕ, termExpDivMul x k = termExpMul x k := by
    intro k
    induction k with
    | zero => simp [termExpDivMul, termExpMul]
    | succ k ih =>
      simp only [termExpDivMul, termExpMul, ih]
      ring
  refine ⟨h, ?_⟩
  have he := exp_series_strict x
  unfold accumExpMul at he
  simpa only [h] using he

end OperatorMapStage4
