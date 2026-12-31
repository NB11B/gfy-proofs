import Mathlib
import OperatorMapStage6

/-!
# Stage 6e: Disproof of Class B over `ℝ[x][b]` & Explicit 2-Variable Rational Constructions for `2^x` (over `ℚ`) and `exp(x)` (over `ℝ`)

Main theorems proved in this file (all with orbit-only denominator nonvanishing, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `coupled2_mult_reaches_rpow_two`:
   Over `ℚ` (using only integer constants `1, 2` and `+, -, *, /`), the 2-variable autonomous
   counter-driven multiplicative rational system
   `(a', b') = (a * ((2b - 1 + x)(2b + x)) / (2(b + x)(2b - 1)), b + 1)`, `(a_0, b_0) = (1, 1)`
   has nonzero denominators along every orbit for `x > -1` and satisfies
   `a_m(x) → Real.exp (x * Real.log 2) = 2 ^ x` as `m → ∞`.

2. `coupled2_mult_reaches_exp_over_R`:
   Substituting `x ↦ x / Real.log 2` gives explicit bivariate polynomials `P, Q ∈ ℝ[x][b]`
   (`Q ≠ 0`, `deg_b P = deg_b Q = 2`) and rational start `N0 = 1, D0 = 1` such that for every
   `x > -Real.log 2` (in particular on any open interval `(u, v) ⊆ (-Real.log 2, ∞)`):
   - `∀ k : ℕ, evalBiv Q x (k + 1) ≠ 0` (orbit-only pole-free), and
   - `a_m(x) → Real.exp x` as `m → ∞`.

   This **disproves** the conjectured impossibility of Whole Class B over `ℝ[x][b]`:
   the informal Stage 6d sketch had a genuine gap because two branches of `P(z, k) = 0`
   (`k = (1 - z)/2` and `k = -z/2`) conspire to cancel the single branch `k = -z` of `Q(z, k) = 0`
   via Legendre's duplication identity, telescoping the finite partial product to
   `∏_{j=m+1}^{2m} (1 + x / j) → 2 ^ x`.
-/

namespace OperatorMapStage6e

open Filter Topology
open OperatorMapStage6 (iter2)

/-- Bivariate real polynomials `ℝ[x][b]`: outer variable is `b`, inner variable is `x`. -/
abbrev BivPoly := Polynomial (Polynomial ℝ)

/-- Evaluate `P ∈ ℝ[x][b]` at inner variable `x : ℝ` and outer variable `b : ℝ`. -/
noncomputable def evalBiv (P : BivPoly) (x b : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom x)).eval b

-- ============================================================================
-- Helper 1: Elementary log bounds and harmonic tail sum ∑_{j=m}^{2m-1} 1/(j+1) → log 2
-- ============================================================================

/-- Elementary bound `|log(1 + t) - t| ≤ 2 * t^2` for all `t ≥ -1/2`. -/
lemma abs_log_one_add_sub_le (t : ℝ) (ht : -1 / 2 ≤ t) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos h1t
    linarith
  have hlower : t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
    have hinv_pos : 0 < (1 + t)⁻¹ := inv_pos.mpr h1t
    have h1 : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp [h1t.ne']; ring
    have h3 : t / (1 + t) ≤ Real.log (1 + t) := by linarith
    have hdiff : t - t / (1 + t) = t ^ 2 / (1 + t) := by
      field_simp [h1t.ne']; ring
    have h4 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ h1t]
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The harmonic block sum `∑_{j=m}^{2m-1} 1/(j+1)` converges to `Real.log 2`. -/
lemma tendsto_harmonic_block :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1))
      atTop (𝓝 (Real.log 2)) := by
  -- For each j : ℕ, log((j+2)/(j+1)) ≤ 1/(j+1) and 1/(j+2) ≤ log((j+2)/(j+1)):
  have hlog_le : ∀ j : ℕ, Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < ((j : ℝ) + 2) / ((j : ℝ) + 1) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : ((j : ℝ) + 2) / ((j : ℝ) + 1) - 1 = 1 / ((j : ℝ) + 1) := by
      field_simp [(by positivity : (0 : ℝ) < (j : ℝ) + 1).ne']; ring
    linarith
  have hle_log : ∀ j : ℕ, 1 / ((j : ℝ) + 2) ≤ Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
    intro j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) / ((j : ℝ) + 2) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have hinv : Real.log (((j : ℝ) + 1) / ((j : ℝ) + 2)) = -Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : 1 - ((j : ℝ) + 1) / ((j : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
      field_simp [(by positivity : (0 : ℝ) < (j : ℝ) + 2).ne']; ring
    linarith
  -- Telescoping sum of log((j+2)/(j+1)) over Ico m (2*m) = log((2m+1)/(m+1)):
  have htel_log : ∀ m : ℕ,
      ∑ j ∈ Finset.Ico m (2 * m), Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) =
        Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) := by
    intro m
    have hsplit : ∀ j : ℕ, Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) =
        Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) := fun j =>
      Real.log_div (by positivity) (by positivity)
    simp_rw [hsplit]
    have hgen : ∀ n : ℕ, m ≤ n →
        ∑ j ∈ Finset.Ico m n, (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
          Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1) := by
      intro n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; simp
      | succ r ih =>
        by_cases hmr : m ≤ r
        · rw [Finset.sum_Ico_succ_top hmr, ih hmr]
          have hcast : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          rw [hcast]; ring
        · have heq : m = r + 1 := by omega
          subst heq; simp
    rw [hgen (2 * m) (by omega), ← Real.log_div (by positivity) (by positivity)]
    congr 1; push_cast; ring
  -- Also ∑_{j ∈ Ico m (2m)} 1/(j+1) - ∑_{j ∈ Ico m (2m)} 1/(j+2) = 1/(m+1) - 1/(2m+1):
  have htel_diff : ∀ m : ℕ,
      (∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1)) -
      (∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 2)) =
        1 / ((m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 1) := by
    intro m
    rw [← Finset.sum_sub_distrib]
    have hgen : ∀ n : ℕ, m ≤ n →
        ∑ j ∈ Finset.Ico m n, ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
          1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      intro n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; simp
      | succ r ih =>
        by_cases hmr : m ≤ r
        · rw [Finset.sum_Ico_succ_top hmr, ih hmr]
          have hcast : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          rw [hcast]; ring
        · have heq : m = r + 1 := by omega
          subst heq; simp
    rw [hgen (2 * m) (by omega)]
    push_cast; ring
  -- Squeeze between log((2m+1)/(m+1)) and log((2m+1)/(m+1)) + 1/(m+1) - 1/(2m+1):
  have hlb : ∀ m : ℕ, Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1) := fun m => by
    rw [← htel_log m]
    exact Finset.sum_le_sum fun j _ => hlog_le j
  have hub : ∀ m : ℕ, ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1) ≤
      Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) + (1 / ((m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 1)) := fun m => by
    have h1 : ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 2) ≤
        Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) := by
      rw [← htel_log m]
      exact Finset.sum_le_sum fun j _ => hle_log j
    linarith [htel_diff m]
  have hratio : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h2
    refine h2.congr fun m => ?_
    field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
  have hlog_lim : Tendsto (fun m : ℕ => Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1))) atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
  have herr_lim : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 1) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
    simpa using h1.sub h2
  have hub_lim : Tendsto (fun m : ℕ => Real.log ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) +
      (1 / ((m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
    simpa using hlog_lim.add herr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlog_lim hub_lim hlb hub

-- ============================================================================
-- Helper 2: Product limit ∏_{j=m}^{2m-1} (1 + x/(j+1)) → exp(x * log 2)
-- ============================================================================

lemma tendsto_prod_block (x : ℝ) (hx : -1 < x) :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1)))
      atTop (𝓝 (Real.exp (x * Real.log 2))) := by
  -- Show log(∏_{j ∈ Ico m (2m)} (1 + x/(j+1))) → x * log 2:
  have hpos_fac : ∀ (m j : ℕ), j ∈ Finset.Ico m (2 * m) → 0 < 1 + x / ((j : ℝ) + 1) := by
    intro m j _
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
    have hdiv : -1 < x / ((j : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlog_eq : ∀ m : ℕ, Real.log (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))) =
      ∑ j ∈ Finset.Ico m (2 * m), Real.log (1 + x / ((j : ℝ) + 1)) := fun m =>
    Real.log_prod fun j hj => (hpos_fac m j hj).ne'
  have hlog_lim : Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (2 * m), Real.log (1 + x / ((j : ℝ) + 1)))
      atTop (𝓝 (x * Real.log 2)) := by
    have hmain : Tendsto (fun m : ℕ => x * ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1))
        atTop (𝓝 (x * Real.log 2)) := tendsto_harmonic_block.const_mul x
    -- Show difference → 0:
    have hdiff0 : Tendsto (fun m : ℕ =>
        (∑ j ∈ Finset.Ico m (2 * m), Real.log (1 + x / ((j : ℝ) + 1))) -
        x * ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let N : ℕ := max (Nat.ceil (2 * |x|) + 1) (Nat.ceil (2 * x ^ 2 / ε) + 1)
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hm1 : 2 * |x| < (m : ℝ) := by
        have h1 : 2 * |x| ≤ (Nat.ceil (2 * |x|) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * |x|) + 1 : ℕ) ≤ m := le_trans (le_max_left _ _) hm
        have h3 : ((Nat.ceil (2 * |x|) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 h2
        push_cast at h3; linarith
      have hm2 : 2 * x ^ 2 / ε < (m : ℝ) := by
        have h1 : 2 * x ^ 2 / ε ≤ (Nat.ceil (2 * x ^ 2 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 * x ^ 2 / ε) + 1 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
        have h3 : ((Nat.ceil (2 * x ^ 2 / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 h2
        push_cast at h3; linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) hm2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.Ico m (2 * m),
          |Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1))| ≤ 2 * x ^ 2 / (m : ℝ) ^ 2 := by
        intro j hj
        have hjm : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hge : -1 / 2 ≤ x / ((j : ℝ) + 1) := by
          rw [le_div_iff₀ hj_pos]
          have : -|x| ≤ x := neg_abs_le x
          linarith
        have h1 := abs_log_one_add_sub_le (x / ((j : ℝ) + 1)) hge
        have hmul : x * (1 / ((j : ℝ) + 1)) = x / ((j : ℝ) + 1) := by ring
        rw [hmul]
        calc |Real.log (1 + x / ((j : ℝ) + 1)) - x / ((j : ℝ) + 1)|
            ≤ 2 * (x / ((j : ℝ) + 1)) ^ 2 := h1
          _ = 2 * x ^ 2 / ((j : ℝ) + 1) ^ 2 := by rw [div_pow, mul_div_assoc]
          _ ≤ 2 * x ^ 2 / (m : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos)
              nlinarith
      calc |∑ j ∈ Finset.Ico m (2 * m), (Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1)))|
          ≤ ∑ j ∈ Finset.Ico m (2 * m), |Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ico m (2 * m), (2 * x ^ 2 / (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (m : ℝ) * (2 * x ^ 2 / (m : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
        _ = 2 * x ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
        _ < ε := by
            rw [div_lt_iff₀ hm_pos]
            have := (div_lt_iff₀ hε).mp hm2
            linarith
    have hsum := hmain.add hdiff0
    rw [add_zero] at hsum
    exact hsum.congr fun m => by ring
  have hexp_lim : Tendsto (fun m : ℕ => Real.exp (Real.log (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1)))))
      atTop (𝓝 (Real.exp (x * Real.log 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hlog_lim.congr fun m => (hlog_eq m).symm)
  refine hexp_lim.congr fun m => ?_
  exact Real.exp_log (Finset.prod_pos fun j hj => hpos_fac m j hj)

-- ============================================================================
-- Helper 3: Exact finite-orbit telescoping identity for the Legendre step
-- ============================================================================

/-- The explicit counter-driven multiplicative step (over `ℚ`, constants `1, 2` only):
`(a', b') = (a * ((2b - 1 + x)(2b + x)) / (2(b + x)(2b - 1)), b + 1)`. -/
noncomputable def legendreStep (x : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 * (((2 * s.2 - 1 + x) * (2 * s.2 + x)) / (2 * (s.2 + x) * (2 * s.2 - 1))), s.2 + 1)

lemma legendre_orbit_eq (x : ℝ) (hx : -1 < x) (m : ℕ) :
    iter2 (legendreStep x) m (1, 1) =
      (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1)), (m : ℝ) + 1) := by
  induction m with
  | zero => simp [iter2]
  | succ m ih =>
    simp only [iter2, ih, legendreStep]
    ext
    · dsimp only
      -- Relate ∏_{j ∈ Ico (m+1) (2m+2)} to ∏_{j ∈ Ico m (2m)}:
      have hsplit_left : ∏ j ∈ Finset.Ico m (2 * m + 2), (1 + x / ((j : ℝ) + 1)) =
          (1 + x / ((m : ℝ) + 1)) * ∏ j ∈ Finset.Ico (m + 1) (2 * m + 2), (1 + x / ((j : ℝ) + 1)) := by
        have hins : Finset.Ico m (2 * m + 2) = insert m (Finset.Ico (m + 1) (2 * m + 2)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp)]
      have hsplit_right : ∏ j ∈ Finset.Ico m (2 * m + 2), (1 + x / ((j : ℝ) + 1)) =
          (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))) *
          ((1 + x / ((2 * m : ℝ) + 1)) * (1 + x / ((2 * m + 1 : ℝ) + 1))) := by
        have h1 : Finset.Ico m (2 * m + 2) = Finset.Ico m (2 * m + 1) ∪ {2 * m + 1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have h2 : Finset.Ico m (2 * m + 1) = Finset.Ico m (2 * m) ∪ {2 * m} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [h1, Finset.prod_union (by simp [Finset.disjoint_singleton_right]), Finset.prod_singleton,
            h2, Finset.prod_union (by simp [Finset.disjoint_singleton_right]), Finset.prod_singleton]
        push_cast; ring
      have hden1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : (m : ℝ) + 1 + x ≠ 0 := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      have hden3 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      have hden4 : 1 + x / ((m : ℝ) + 1) ≠ 0 := by
        have : 1 + x / ((m : ℝ) + 1) = ((m : ℝ) + 1 + x) / ((m : ℝ) + 1) := by field_simp [hden1]
        rw [this]; exact div_ne_zero hden2 hden1
      have hstep_rat :
          ((1 + x / ((2 * m : ℝ) + 1)) * (1 + x / ((2 * m + 1 : ℝ) + 1))) / (1 + x / ((m : ℝ) + 1)) =
          ((2 * ((m : ℝ) + 1) - 1 + x) * (2 * ((m : ℝ) + 1) + x)) / (2 * (((m : ℝ) + 1) + x) * (2 * ((m : ℝ) + 1) - 1)) := by
        have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have h2m2 : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp [hden1, hden2, hden3, h2m1, h2m2]
        ring
      have hprod_eq : ∏ j ∈ Finset.Ico (m + 1) (2 * (m + 1)), (1 + x / ((j : ℝ) + 1)) =
          (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))) *
          (((1 + x / ((2 * m : ℝ) + 1)) * (1 + x / ((2 * m + 1 : ℝ) + 1))) / (1 + x / ((m : ℝ) + 1))) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        apply mul_left_cancel₀ hden4
        calc (1 + x / ((m : ℝ) + 1)) * ∏ j ∈ Finset.Ico (m + 1) (2 * m + 2), (1 + x / ((j : ℝ) + 1))
            = ∏ j ∈ Finset.Ico m (2 * m + 2), (1 + x / ((j : ℝ) + 1)) := hsplit_left.symm
          _ = (∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))) *
              ((1 + x / ((2 * m : ℝ) + 1)) * (1 + x / ((2 * m + 1 : ℝ) + 1))) := hsplit_right
          _ = (1 + x / ((m : ℝ) + 1)) * ((∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))) *
              (((1 + x / ((2 * m : ℝ) + 1)) * (1 + x / ((2 * m + 1 : ℝ) + 1))) / (1 + x / ((m : ℝ) + 1)))) := by
              field_simp [hden4]
      rw [hprod_eq, hstep_rat]
    · dsimp only; push_cast; ring

-- ============================================================================
-- 1. Main Theorem 1 (over ℚ, constants 1, 2 only): 2^x is reachable at m = 2!
-- ============================================================================

/-- **Stage 6e Theorem 1 (Explicit `ℚ`-rational 2-variable system for `2^x`)**:
The autonomous counter-driven multiplicative system
`(a', b') = (a * ((2b - 1 + x)(2b + x)) / (2(b + x)(2b - 1)), b + 1)`, `(a_0, b_0) = (1, 1)`
uses only rational operations and integer constants `1, 2`, has nonzero denominators along
every orbit for `x > -1`, and converges to `2^x = exp(x * log 2)` for every `x > -1`. -/
theorem coupled2_mult_reaches_rpow_two (x : ℝ) (hx : -1 < x) :
    (∀ k : ℕ, 2 * (((k : ℝ) + 1) + x) * (2 * ((k : ℝ) + 1) - 1) ≠ 0) ∧
    Tendsto (fun m : ℕ => (iter2 (legendreStep x) m (1, 1)).1) atTop (𝓝 ((2 : ℝ) ^ x)) := by
  constructor
  · intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (((k : ℝ) + 1) + x) ≠ 0 := by linarith
    have h2 : 2 * ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  · have hrpow : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hrpow]
    exact (tendsto_prod_block x hx).congr fun m => by rw [legendre_orbit_eq x hx m]

-- ============================================================================
-- 2. Main Theorem 2 (Disproof of Class B over ℝ[x][b]): exp(x) is reachable!
-- ============================================================================

/-- Explicit numerator `P_exp(x, b) = (2b - 1 + x / log 2)(2b + x / log 2) ∈ ℝ[x][b]`. -/
noncomputable def P_exp : BivPoly :=
  let y : Polynomial ℝ := Polynomial.C ((Real.log 2)⁻¹) * Polynomial.X
  (Polynomial.C (y - 1) + Polynomial.C 2 * Polynomial.X) *
  (Polynomial.C y + Polynomial.C 2 * Polynomial.X)

/-- Explicit denominator `Q_exp(x, b) = 2(b + x / log 2)(2b - 1) ∈ ℝ[x][b]`. -/
noncomputable def Q_exp : BivPoly :=
  let y : Polynomial ℝ := Polynomial.C ((Real.log 2)⁻¹) * Polynomial.X
  Polynomial.C 2 * (Polynomial.C y + Polynomial.X) * (Polynomial.C (-1) + Polynomial.C 2 * Polynomial.X)

lemma evalBiv_P_exp (x b : ℝ) :
    evalBiv P_exp x b = (2 * b - 1 + x / Real.log 2) * (2 * b + x / Real.log 2) := by
  unfold evalBiv P_exp
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [div_eq_mul_inv]; ring

lemma evalBiv_Q_exp (x b : ℝ) :
    evalBiv Q_exp x b = 2 * (b + x / Real.log 2) * (2 * b - 1) := by
  unfold evalBiv Q_exp
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [div_eq_mul_inv]; ring

lemma Q_exp_ne_zero : Q_exp ≠ 0 := by
  intro h0
  have h1 : evalBiv Q_exp 0 1 = 0 := by simp [evalBiv, h0]
  rw [evalBiv_Q_exp] at h1
  norm_num at h1

/-- **Stage 6e Theorem 2 (Disproof of Whole Class B over `ℝ[x][b]`)**:
There exist explicit bivariate polynomials `P, Q ∈ ℝ[x][b]` (`Q ≠ 0`), rational start
`N0 = 1, D0 = 1`, such that on the non-empty open interval `(-Real.log 2, ∞)` (and hence
on every open subinterval `(u, v) ⊆ (-Real.log 2, ∞)`, e.g. `(0, 1)`):
1. `D0(x) ≠ 0` and `Q(x, k + 1) ≠ 0` for all `k : ℕ` (orbit-only pole-free), and
2. The counter-driven multiplicative iteration `(a', b') = (a * P(x, b)/Q(x, b), b + 1)`
   starting at `(1, 1)` converges to `Real.exp x` for every `x ∈ (-Real.log 2, ∞)`. -/
theorem coupled2_mult_reaches_exp_over_R :
    ∃ (P Q : BivPoly) (N0 D0 : Polynomial ℝ),
      Q ≠ 0 ∧ D0 ≠ 0 ∧
      ∀ x : ℝ, -Real.log 2 < x →
        D0.eval x ≠ 0 ∧
        (∀ k : ℕ, evalBiv Q x ((k : ℝ) + 1) ≠ 0) ∧
        Tendsto (fun m : ℕ =>
          (iter2 (fun s : ℝ × ℝ => (s.1 * evalBiv P x s.2 / evalBiv Q x s.2, s.2 + 1))
            m (N0.eval x / D0.eval x, (1 : ℝ))).1)
          atTop (𝓝 (Real.exp x)) := by
  refine ⟨P_exp, Q_exp, 1, 1, Q_exp_ne_zero, one_ne_zero, fun x hx => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : -1 < x / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]; linarith
  obtain ⟨horb, hconv⟩ := coupled2_mult_reaches_rpow_two (x / Real.log 2) hy
  have hstep_eq : (fun s : ℝ × ℝ => (s.1 * evalBiv P_exp x s.2 / evalBiv Q_exp x s.2, s.2 + 1)) =
      legendreStep (x / Real.log 2) := by
    funext s
    dsimp [legendreStep]
    rw [evalBiv_P_exp, evalBiv_Q_exp, mul_div_assoc]
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [evalBiv_Q_exp]; exact horb k
  · rw [hstep_eq]
    have hinit : (Polynomial.eval x (1 : Polynomial ℝ) / Polynomial.eval x (1 : Polynomial ℝ)) = 1 := by simp
    rw [hinit]
    have hexp : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2.ne']
    rwa [hexp] at hconv

end OperatorMapStage6e
