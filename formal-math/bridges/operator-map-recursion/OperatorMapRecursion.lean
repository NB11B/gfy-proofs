import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Stage 3 Operator Map — Repetition & Recursion Rules (Lean 4)

Formal verification of closed forms, periodicities, certified enclosures,
and convergence theorems for the recursive operator schemes in
`operator-map-recursion/`.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.

Provenance of the recorded fillings (see RECURSION.md):
* `mechanical_grid`: S1, S4, and S6, systematic grids over catalog operators
  and the constants 1, -1, 2.
* `grid_over_hand_chosen_ingredients`: S2, whose 15 term generators
  (factorial, Mercator, and the other named series) were chosen knowing
  where they lead, and S3, whose harm and geom ingredients were chosen
  knowing they produce AHM, AGM, and GHM.
* `hand_written_candidate`: the S5 relaxation and Newton steps, the
  shadow e-enclosure, and the Machin-style pi series.

Condition notes matching the statements below:
* `cf_golden_tendsto` and `cf_silver_tendsto` are proved from start 2 only.
* `mobius_sub2_div1_closed` and `mobius_sub2_div1_tendsto_one` are from start 2.
* `agm_bounds` and `agm_converges` assume `0 < b0` and `b0 ≤ a0`.
* `accum_log_one_sub_tendsto` is the Mercator series for `-log (1 - x)`, `|x| < 1`.
-/

namespace OperatorMapRecursion

open Filter Topology Real BigOperators

/-- Unary iteration: `iter f n x = f^[n] x`. -/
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
-- Section 1: S1 — Unary Iteration Closed Forms, Periods & Limits
-- ============================================================================

theorem iter_half_closed (n : ℕ) (x : ℝ) :
    iter (fun a => a / 2) n x = x / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, pow_succ]
    ring

theorem iter_half_tendsto_zero (x : ℝ) :
    Tendsto (fun n => iter (fun a => a / 2) n x) atTop (𝓝 0) := by
  have h1 : (fun n => iter (fun a => a / 2) n x) = fun n => x * (1 / 2 : ℝ) ^ n := by
    funext n
    rw [iter_half_closed, one_div, inv_pow, div_eq_mul_inv]
  rw [h1]
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h2.const_mul x

theorem iter_minus_period2 (n : ℕ) (x : ℝ) :
    iter (fun a => -a) (2 * n) x = x ∧ iter (fun a => -a) (2 * n + 1) x = -x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have heven : iter (fun a => -a) (2 * (n + 1)) x = x := by
      rw [h2, iter, ih.2, neg_neg]
    exact ⟨heven, by simp [iter, heven]⟩

theorem iter_inv_period2 (n : ℕ) (x : ℝ) :
    iter (fun a => a⁻¹) (2 * n) x = x ∧ iter (fun a => a⁻¹) (2 * n + 1) x = x⁻¹ := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have heven : iter (fun a => a⁻¹) (2 * (n + 1)) x = x := by
      rw [h2, iter, ih.2, inv_inv]
    exact ⟨heven, by simp [iter, heven]⟩

theorem iter_sqr_closed (n : ℕ) (x : ℝ) :
    iter (fun a => a ^ 2) n x = x ^ (2 ^ n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih]
    rw [← pow_mul, ← pow_succ]

theorem iter_sqr_tendsto_zero (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun n => iter (fun a => a ^ 2) n x) atTop (𝓝 0) := by
  have h1 : (fun n => iter (fun a => a ^ 2) n x) = fun n => x ^ (2 ^ n) := by
    funext n; exact iter_sqr_closed n x
  rw [h1]
  have hpow : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
  exact hpow.comp tendsto_two_pow_atTop

theorem iter_sqrt_closed (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    iter Real.sqrt n x = x ^ ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, pow_succ]

theorem iter_sqrt_tendsto_one (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => iter Real.sqrt n x) atTop (𝓝 1) := by
  have h1 : (fun n => iter Real.sqrt n x) = fun n => x ^ ((1 / 2 : ℝ) ^ n) := by
    funext n; exact iter_sqrt_closed n x hx.le
  rw [h1]
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => x ^ t) 0 :=
    Real.continuousAt_const_rpow hx.ne'
  have hcomp : Tendsto (fun n : ℕ => x ^ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (x ^ (0 : ℝ))) :=
    hc.tendsto.comp h0
  simpa using hcomp

theorem iter_add_c_closed (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => a + c) n x = x + (n : ℝ) * c := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, Nat.cast_succ]
    ring

theorem iter_avg_c_closed (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => (a + c) / 2) n x = c + (x - c) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, pow_succ]
    ring

theorem iter_avg_c_tendsto (c x : ℝ) :
    Tendsto (fun n => iter (fun a => (a + c) / 2) n x) atTop (𝓝 c) := by
  have h1 : (fun n => iter (fun a => (a + c) / 2) n x) =
      fun n => c + (x - c) * (1 / 2 : ℝ) ^ n := by
    funext n
    rw [iter_avg_c_closed, one_div, inv_pow, div_eq_mul_inv]
  rw [h1]
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (h2.const_mul (x - c)).const_add c

-- ============================================================================
-- Section 2: S2 — Range Accumulation (Geometric, Exp, e Enclosure, Harmonic)
-- ============================================================================

theorem accum_geom_half_closed (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem accum_geom_half_tendsto :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) atTop (𝓝 2) := by
  have h1 : (fun n => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) =
      fun n => 2 - 2 * (1 / 2 : ℝ) ^ n := by
    funext n; exact accum_geom_half_closed n
  rw [h1]
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (h2.const_mul 2).const_sub 2

theorem accum_geom_two_closed (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

theorem accum_exp_series_tendsto (x : ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp x)) :=
  (hasSum_exp_real x).tendsto_sum_nat

theorem accum_e_series_tendsto :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (1 : ℝ) / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
  simpa using accum_exp_series_tendsto 1

theorem accum_inv_e_series_tendsto :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (k.factorial : ℝ))
      atTop (𝓝 ((Real.exp 1)⁻¹)) := by
  rw [← Real.exp_neg]
  simpa using accum_exp_series_tendsto (-1)

/-- Certified rational enclosure for `e` from `shadow.txt` p. 9. -/
noncomputable def shadowS (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)

noncomputable def shadowW (n : ℕ) : ℝ :=
  ((1 : ℝ) / ((n + 1).factorial : ℝ)) / (1 - 1 / ((n : ℝ) + 2))

theorem shadow_e_enclosure_all_n (n : ℕ) :
    0 ≤ Real.exp 1 - shadowS n ∧ Real.exp 1 - shadowS n ≤ shadowW n := by
  have hhas : HasSum (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
    simpa using hasSum_exp_real 1
  have htail : HasSum (fun m : ℕ => (1 : ℝ) / ((m + (n + 1)).factorial : ℝ))
      (Real.exp 1 - shadowS n) := by
    unfold shadowS
    exact (hasSum_nat_add_iff' (n + 1)).2 hhas
  have hnn : 0 ≤ Real.exp 1 - shadowS n := by
    apply htail.nonneg
    intro m; positivity
  have hterm : ∀ m : ℕ, (1 : ℝ) / ((m + (n + 1)).factorial : ℝ) ≤
      (1 : ℝ) / ((n + 1).factorial : ℝ) * (1 / ((n : ℝ) + 2)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : (((m + 1) + (n + 1)).factorial : ℝ) =
          ((m + (n + 1) + 1 : ℕ) : ℝ) * ((m + (n + 1)).factorial : ℝ) := by
        rw [show (m + 1) + (n + 1) = (m + (n + 1)) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hge : ((n : ℝ) + 2) ≤ ((m + (n + 1) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hpos1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpos2 : (0 : ℝ) < ((m + (n + 1)).factorial : ℝ) := by positivity
      rw [hfac, pow_succ]
      calc (1 : ℝ) / (((m + (n + 1) + 1 : ℕ) : ℝ) * ((m + (n + 1)).factorial : ℝ))
          = (1 / ((m + (n + 1)).factorial : ℝ)) * (1 / ((m + (n + 1) + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((1 : ℝ) / ((n + 1).factorial : ℝ) * (1 / ((n : ℝ) + 2)) ^ m) *
            (1 / ((n : ℝ) + 2)) := by
            gcongr
        _ = (1 : ℝ) / ((n + 1).factorial : ℝ) * ((1 / ((n : ℝ) + 2)) ^ m * (1 / ((n : ℝ) + 2))) := by
            ring
  have hr0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
  have hr1 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hgeom : HasSum (fun m : ℕ => (1 : ℝ) / ((n + 1).factorial : ℝ) * (1 / ((n : ℝ) + 2)) ^ m)
      (shadowW n) := by
    unfold shadowW
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  exact ⟨hnn, hasSum_le hterm htail hgeom⟩

theorem shadow_e_enclosure_n2 :
    shadowS 2 = 5 / 2 ∧ shadowW 2 = 2 / 9 ∧ shadowS 2 + shadowW 2 = 49 / 18 := by
  unfold shadowS shadowW
  simp [Finset.sum_range_succ, Nat.factorial]
  norm_num

theorem accum_harmonic_diverges :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  simpa using h

-- ============================================================================
-- Section 3: S3 — Two-Variable Coupled Iteration (Add/Sub, AHM, AGM)
-- ============================================================================

theorem coupled_add_sub_even (n : ℕ) (a0 b0 : ℝ) :
    coupled (fun a b => a + b) (fun a b => a - b) (2 * n) (a0, b0) =
      ((2 : ℝ) ^ n * a0, (2 : ℝ) ^ n * b0) := by
  induction n with
  | zero => simp [coupled]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, coupled, coupled, ih]
    simp only [Prod.mk.injEq, pow_succ]
    constructor <;> ring

noncomputable def ahmSeq (a0 b0 : ℝ) : ℕ → ℝ × ℝ :=
  fun n => coupled (fun a b => (a + b) / 2) (fun a b => 2 * a * b / (a + b)) n (a0, b0)

theorem ahm_pos_and_prod (a0 b0 : ℝ) (ha : 0 < a0) (hb : 0 < b0) (n : ℕ) :
    0 < (ahmSeq a0 b0 n).1 ∧ 0 < (ahmSeq a0 b0 n).2 ∧
      (ahmSeq a0 b0 n).1 * (ahmSeq a0 b0 n).2 = a0 * b0 := by
  induction n with
  | zero =>
    simp [ahmSeq, coupled, ha, hb]
  | succ n ih =>
    rcases ih with ⟨ha', hb', hprod⟩
    simp only [ahmSeq, coupled] at *
    have hsum : 0 < (coupled (fun a b => (a + b) / 2) (fun a b => 2 * a * b / (a + b)) n (a0, b0)).1 +
        (coupled (fun a b => (a + b) / 2) (fun a b => 2 * a * b / (a + b)) n (a0, b0)).2 := by linarith
    refine ⟨by positivity, by positivity, ?_⟩
    field_simp
    linarith

theorem ahm_a_eq_heron (a0 b0 : ℝ) (ha : 0 < a0) (hb : 0 < b0) (n : ℕ) :
    (ahmSeq a0 b0 (n + 1)).1 =
      ((ahmSeq a0 b0 n).1 + (a0 * b0) / (ahmSeq a0 b0 n).1) / 2 := by
  rcases ahm_pos_and_prod a0 b0 ha hb n with ⟨ha', _, hprod⟩
  simp only [ahmSeq, coupled] at *
  have hb_eq : (coupled (fun a b => (a + b) / 2) (fun a b => 2 * a * b / (a + b)) n (a0, b0)).2 =
      a0 * b0 / (coupled (fun a b => (a + b) / 2) (fun a b => 2 * a * b / (a + b)) n (a0, b0)).1 := by
    field_simp; linarith
  rw [hb_eq]

/-- Heron's Babylonian step for `sqrt x`. -/
noncomputable def heronStep (x a : ℝ) : ℝ := (a + x / a) / 2

theorem heron_pos (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) (n : ℕ) :
    0 < iter (heronStep x) n a0 := by
  induction n with
  | zero => exact ha0
  | succ n ih =>
    simp only [iter, heronStep]
    positivity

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

theorem heron_sqrt_tendsto (x a0 : ℝ) (hx : 0 < x) (ha0 : 0 < a0) :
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

theorem heron_sqrt2_tendsto (a0 : ℝ) (ha0 : 0 < a0) :
    Tendsto (fun n => iter (heronStep 2) n a0) atTop (𝓝 (Real.sqrt 2)) :=
  heron_sqrt_tendsto 2 a0 (by norm_num) ha0

theorem heron_one_tendsto (a0 : ℝ) (ha0 : 0 < a0) :
    Tendsto (fun n => iter (heronStep 1) n a0) atTop (𝓝 1) := by
  simpa [Real.sqrt_one] using heron_sqrt_tendsto 1 a0 (by norm_num) ha0

theorem ahm_tendsto_sqrt (a0 b0 : ℝ) (ha : 0 < a0) (hb : 0 < b0) :
    Tendsto (fun n => (ahmSeq a0 b0 n).1) atTop (𝓝 (Real.sqrt (a0 * b0))) ∧
      Tendsto (fun n => (ahmSeq a0 b0 n).2) atTop (𝓝 (Real.sqrt (a0 * b0))) := by
  have heq : ∀ n, (ahmSeq a0 b0 n).1 = iter (heronStep (a0 * b0)) n a0 := by
    intro n
    induction n with
    | zero => simp [ahmSeq, coupled, iter]
    | succ n ih =>
      rw [ahm_a_eq_heron a0 b0 ha hb n, ih]
      rfl
  have h1 : Tendsto (fun n => (ahmSeq a0 b0 n).1) atTop (𝓝 (Real.sqrt (a0 * b0))) := by
    simp_rw [heq]
    exact heron_sqrt_tendsto (a0 * b0) a0 (mul_pos ha hb) ha
  have h2 : Tendsto (fun n => (ahmSeq a0 b0 n).2) atTop (𝓝 (Real.sqrt (a0 * b0))) := by
    have hb_eq : ∀ n, (ahmSeq a0 b0 n).2 = (a0 * b0) / (ahmSeq a0 b0 n).1 := by
      intro n
      rcases ahm_pos_and_prod a0 b0 ha hb n with ⟨ha', _, hprod⟩
      field_simp; linarith
    simp_rw [hb_eq]
    have hsqrt_ne : Real.sqrt (a0 * b0) ≠ 0 := (Real.sqrt_pos.2 (mul_pos ha hb)).ne'
    have hdiv := (tendsto_const_nhds (x := a0 * b0)).div h1 hsqrt_ne
    have hval : a0 * b0 / Real.sqrt (a0 * b0) = Real.sqrt (a0 * b0) := by
      rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt (mul_pos ha hb).le]
    simpa [Pi.div_def, hval] using hdiv
  exact ⟨h1, h2⟩

/-- Gauss Arithmetic-Geometric Mean (AGM). -/
noncomputable def agmSeq (a0 b0 : ℝ) : ℕ → ℝ × ℝ :=
  fun n => coupled (fun a b => (a + b) / 2) (fun a b => Real.sqrt (a * b)) n (a0, b0)

theorem agm_bounds (a0 b0 : ℝ) (hb : 0 < b0) (hle : b0 ≤ a0) (n : ℕ) :
    0 < (agmSeq a0 b0 n).2 ∧ (agmSeq a0 b0 n).2 ≤ (agmSeq a0 b0 n).1 ∧
      (agmSeq a0 b0 n).1 - (agmSeq a0 b0 n).2 ≤ (a0 - b0) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [agmSeq, coupled, hb, hle]
  | succ n ih =>
    rcases ih with ⟨hb', hle', hgap⟩
    simp only [agmSeq, coupled] at *
    set a := (coupled (fun a b => (a + b) / 2) (fun a b => Real.sqrt (a * b)) n (a0, b0)).1
    set b := (coupled (fun a b => (a + b) / 2) (fun a b => Real.sqrt (a * b)) n (a0, b0)).2
    have ha' : 0 < a := lt_of_lt_of_le hb' hle'
    have hgm_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha' hb')
    have hgm_ge : b ≤ Real.sqrt (a * b) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb'.le).symm
        _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
    have hgm_le : Real.sqrt (a * b) ≤ (a + b) / 2 := by
      have hsq : (Real.sqrt (a * b)) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
        rw [Real.sq_sqrt (mul_pos ha' hb').le]
        nlinarith [sq_nonneg (a - b)]
      nlinarith [Real.sqrt_nonneg (a * b)]
    refine ⟨hgm_pos, hgm_le, ?_⟩
    calc (a + b) / 2 - Real.sqrt (a * b)
        ≤ (a + b) / 2 - b := by linarith
      _ = (a - b) / 2 := by ring
      _ ≤ ((a0 - b0) / (2 : ℝ) ^ n) / 2 := by linarith
      _ = (a0 - b0) / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

theorem agm_converges (a0 b0 : ℝ) (hb : 0 < b0) (hle : b0 ≤ a0) :
    ∃ L : ℝ, Tendsto (fun n => (agmSeq a0 b0 n).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (agmSeq a0 b0 n).2) atTop (𝓝 L) := by
  have hanti : Antitone (fun n => (agmSeq a0 b0 n).1) := by
    apply antitone_nat_of_succ_le
    intro n
    rcases agm_bounds a0 b0 hb hle n with ⟨_, hle', _⟩
    simp only [agmSeq, coupled] at *
    linarith
  have hbdd : BddBelow (Set.range (fun n => (agmSeq a0 b0 n).1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases agm_bounds a0 b0 hb hle n with ⟨hb', hle', _⟩
    linarith
  set L : ℝ := ⨅ n, (agmSeq a0 b0 n).1
  have hL : Tendsto (fun n => (agmSeq a0 b0 n).1) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  refine ⟨L, hL, ?_⟩
  have hdiff_zero : Tendsto (fun n => (agmSeq a0 b0 n).1 - (agmSeq a0 b0 n).2) atTop (𝓝 0) := by
    have hlow : ∀ n, (0 : ℝ) ≤ (agmSeq a0 b0 n).1 - (agmSeq a0 b0 n).2 := by
      intro n; rcases agm_bounds a0 b0 hb hle n with ⟨_, hle', _⟩; linarith
    have hup : ∀ n, (agmSeq a0 b0 n).1 - (agmSeq a0 b0 n).2 ≤ (a0 - b0) * (1 / 2 : ℝ) ^ n := by
      intro n; rcases agm_bounds a0 b0 hb hle n with ⟨_, _, hgap⟩
      rw [one_div, inv_pow, ← div_eq_mul_inv]; exact hgap
    have ht0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht0.const_mul (a0 - b0)) hlow hup
  have hsub := hL.sub hdiff_zero
  simpa using hsub

-- ============================================================================
-- Section 4: S4 — Continued-Fraction / Möbius Iteration
-- ============================================================================

theorem mobius_sub1_div1_step3 (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    iter (fun a => 1 - 1 / a) 3 x = x := by
  simp only [iter]
  have h1 : 1 - 1 / x ≠ 0 := by
    intro h
    have : 1 / x = 1 := by linarith
    have : x = 1 := by field_simp at this; linarith
    exact hx1 this
  field_simp
  ring

theorem mobius_sub1_div1_period3 (n : ℕ) (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    iter (fun a => 1 - 1 / a) (3 * n) x = x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h3 : 3 * (n + 1) = (3 * n) + 3 := by omega
    rw [h3]
    change iter (fun a => 1 - 1 / a) 3 (iter (fun a => 1 - 1 / a) (3 * n) x) = x
    rw [ih]
    exact mobius_sub1_div1_step3 x hx0 hx1

theorem mobius_sub_neg1_div1_period3 (n : ℕ) (x : ℝ) (hx0 : x ≠ 0) (hxm1 : x ≠ -1) :
    iter (fun a => -1 - 1 / a) (3 * n) x = x := by
  have hstep3 : iter (fun a => -1 - 1 / a) 3 x = x := by
    simp only [iter]
    have hx1 : x + 1 ≠ 0 := by intro h; apply hxm1; linarith
    have hs1 : -1 - 1 / x = -(x + 1) / x := by field_simp [hx0]; ring
    have hs2 : -1 - 1 / (-(x + 1) / x) = -1 / (x + 1) := by field_simp [hx0, hx1]; ring
    rw [hs1, hs2]
    field_simp [hx1]
    ring
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h3 : 3 * (n + 1) = (3 * n) + 3 := by omega
    rw [h3]
    change iter (fun a => -1 - 1 / a) 3 (iter (fun a => -1 - 1 / a) (3 * n) x) = x
    rw [ih]
    exact hstep3

theorem mobius_sub2_div1_closed (n : ℕ) :
    iter (fun a => 2 - 1 / a) n (2 : ℝ) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, Nat.cast_succ]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem cf_golden_tendsto :
    Tendsto (fun n => iter (fun a => 1 + 1 / a) n (2 : ℝ)) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_gt : (3 / 2 : ℝ) < φ := by dsimp [φ]; linarith
  have hφ_pos : 0 < φ := by linarith
  have hφ_fix : 1 + 1 / φ = φ := by
    have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [hφ_pos.ne']
    dsimp [φ]
    nlinarith [hsq]
  have hge1 : ∀ n, (1 : ℝ) ≤ iter (fun a => 1 + 1 / a) n (2 : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [iter]
    | succ n ih =>
      simp only [iter]
      have : (0 : ℝ) ≤ 1 / iter (fun a => 1 + 1 / a) n (2 : ℝ) := by positivity
      linarith
  have herr : ∀ n, |iter (fun a => 1 + 1 / a) n (2 : ℝ) - φ| ≤ |2 - φ| * (2 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter]
      set a : ℝ := iter (fun a => 1 + 1 / a) n (2 : ℝ)
      have ha1 : (1 : ℝ) ≤ a := hge1 n
      have hapos : 0 < a := by linarith
      have hdiff : (1 + 1 / a) - φ = -(a - φ) / (a * φ) := by
        conv_lhs => rw [← hφ_fix]
        field_simp [hapos.ne', hφ_pos.ne']
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos hapos hφ_pos)]
      have hden : (3 / 2 : ℝ) ≤ a * φ := by nlinarith
      calc |a - φ| / (a * φ)
          ≤ |a - φ| / (3 / 2 : ℝ) := by gcongr
        _ = |a - φ| * (2 / 3 : ℝ) := by ring
        _ ≤ (|2 - φ| * (2 / 3 : ℝ) ^ n) * (2 / 3 : ℝ) := by gcongr
        _ = |2 - φ| * (2 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  rw [Metric.tendsto_atTop]
  have ht0 : Tendsto (fun n : ℕ => |2 - φ| * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    simpa using h.const_mul |2 - φ|
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht0) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := herr n
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

theorem cf_silver_tendsto :
    Tendsto (fun n => iter (fun a => 2 + 1 / a) n (2 : ℝ)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  set ψ : ℝ := 1 + Real.sqrt 2
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hψ_gt : (2 : ℝ) < ψ := by dsimp [ψ]; linarith
  have hψ_pos : 0 < ψ := by linarith
  have hψ_fix : 2 + 1 / ψ = ψ := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hψ_pos.ne']
    dsimp [ψ]
    nlinarith [hsq]
  have hge2 : ∀ n, (2 : ℝ) ≤ iter (fun a => 2 + 1 / a) n (2 : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [iter]
    | succ n ih =>
      simp only [iter]
      have : (0 : ℝ) ≤ 1 / iter (fun a => 2 + 1 / a) n (2 : ℝ) := by positivity
      linarith
  have herr : ∀ n, |iter (fun a => 2 + 1 / a) n (2 : ℝ) - ψ| ≤ |2 - ψ| * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      simp only [iter]
      set a : ℝ := iter (fun a => 2 + 1 / a) n (2 : ℝ)
      have ha2 : (2 : ℝ) ≤ a := hge2 n
      have hapos : 0 < a := by linarith
      have hdiff : (2 + 1 / a) - ψ = -(a - ψ) / (a * ψ) := by
        conv_lhs => rw [← hψ_fix]
        field_simp [hapos.ne', hψ_pos.ne']
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos hapos hψ_pos)]
      have hden : (4 : ℝ) ≤ a * ψ := by nlinarith
      calc |a - ψ| / (a * ψ)
          ≤ |a - ψ| / 4 := by gcongr
        _ = |a - ψ| * (1 / 4 : ℝ) := by ring
        _ ≤ (|2 - ψ| * (1 / 4 : ℝ) ^ n) * (1 / 4 : ℝ) := by gcongr
        _ = |2 - ψ| * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  rw [Metric.tendsto_atTop]
  have ht0 : Tendsto (fun n : ℕ => |2 - ψ| * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    simpa using h.const_mul |2 - ψ|
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht0) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := herr n
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

-- ============================================================================
-- Section 5: S5 — Relaxation & Newton-Schulz Division-Free Reciprocal
-- ============================================================================

theorem relax_avg_half_closed (n : ℕ) (x : ℝ) :
    iter (fun a => (a + a / 2) / 2) n x = (3 / 4 : ℝ) ^ n * x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, pow_succ]
    ring

theorem relax_avg_half_tendsto_zero (x : ℝ) :
    Tendsto (fun n => iter (fun a => (a + a / 2) / 2) n x) atTop (𝓝 0) := by
  have h1 : (fun n => iter (fun a => (a + a / 2) / 2) n x) = fun n => (3 / 4 : ℝ) ^ n * x := by
    funext n; exact relax_avg_half_closed n x
  rw [h1]
  have h2 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h2.mul_const x

/-- Newton-Schulz division-free reciprocal iteration: `a_{n+1} = a_n * (2 - x * a_n)`. -/
def newtonSchulzStep (x a : ℝ) : ℝ := a * (2 - x * a)

theorem newton_schulz_inv_error (x a0 : ℝ) (n : ℕ) :
    1 - x * iter (newtonSchulzStep x) n a0 = (1 - x * a0) ^ (2 ^ n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, newtonSchulzStep]
    have hsq : 1 - x * (iter (newtonSchulzStep x) n a0 * (2 - x * iter (newtonSchulzStep x) n a0)) =
        (1 - x * iter (newtonSchulzStep x) n a0) ^ 2 := by ring
    rw [hsq, ih, ← pow_mul, ← pow_succ]

theorem newton_schulz_inv_tendsto (x a0 : ℝ) (hx : x ≠ 0) (h0 : |1 - x * a0| < 1) :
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

-- ============================================================================
-- Section 6: Additional S1 Partial-Binary Closed Forms & Log Series
-- ============================================================================

theorem iter_sub_right_closed (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => a - c) n x = x - (n : ℝ) * c := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, Nat.cast_succ]
    ring

theorem iter_sub_left_period2 (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => c - a) (2 * n) x = x ∧ iter (fun a => c - a) (2 * n + 1) x = c - x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have heven : iter (fun a => c - a) (2 * (n + 1)) x = x := by
      rw [h2, iter, ih.2]; ring
    exact ⟨heven, by simp [iter, heven]⟩

theorem iter_mul_c_closed (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => c * a) n x = c ^ n * x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, pow_succ]
    ring

theorem iter_div_right_closed (c : ℝ) (n : ℕ) (x : ℝ) :
    iter (fun a => a / c) n x = x / c ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, ih, pow_succ]
    ring

theorem iter_div_left_period2 (c : ℝ) (hc : c ≠ 0) (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    iter (fun a => c / a) (2 * n) x = x ∧ iter (fun a => c / a) (2 * n + 1) x = c / x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have heven : iter (fun a => c / a) (2 * (n + 1)) x = x := by
      rw [h2, iter, ih.2]
      field_simp [hc, hx]
    exact ⟨heven, by simp [iter, heven]⟩

theorem mobius_sub2_div1_tendsto_one :
    Tendsto (fun n => iter (fun a => 2 - 1 / a) n (2 : ℝ)) atTop (𝓝 1) := by
  have h1 : (fun n => iter (fun a => 2 - 1 / a) n (2 : ℝ)) =
      fun (n : ℕ) => 1 + 1 / ((n : ℝ) + 1) := by
    funext n
    rw [mobius_sub2_div1_closed]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  rw [h1]
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h0.const_add 1

theorem accum_geom_neg_half_closed (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem accum_log_one_sub_tendsto (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k : ℝ) + 1))
      atTop (𝓝 (-Real.log (1 - x))) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one hx).tendsto_sum_nat

theorem accum_log2_geom_tendsto :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1))
      atTop (𝓝 (Real.log 2)) := by
  have h := accum_log_one_sub_tendsto (1 / 2 : ℝ) (by norm_num)
  have hlog : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rwa [hlog] at h

end OperatorMapRecursion

