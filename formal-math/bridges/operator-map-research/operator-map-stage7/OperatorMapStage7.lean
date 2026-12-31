import Mathlib
import OperatorMapStage6h

/-!
# Stage 7: Integral Operators Acting on Functions and Operators

Building on Stage 6h's Volterra operator `J g x = ∫ t in (0 : ℝ)..x, g t` (`volterra`) and
factorial bound `volterra_iterate_bound`, we formalize:

1. **Higher-order fixed points** (`f = g + c · J^[k] f`):
   - `volterra_exp_scaled_fixed`: `exp (λ x) = 1 + λ · J (fun t => exp (λ t)) x`.
   - `volterra_cosh_fixed`, `volterra_sinh_fixed`, `volterra_cos_fixed`, `volterra_sin_fixed`:
     `cosh = 1 + J^[2] cosh`, `sinh = id + J^[2] sinh`, `cos = 1 - J^[2] cos`, `sin = id - J^[2] sin`.
   - `volterra_k_fixed_point_unique`: for any `k ≥ 1`, `c : ℝ`, and continuous `g`, the fixed point
     of `f = g + c · J^[k] f` is **unique** among continuous functions on `ℝ`, proved directly from
     the Stage 6h quasinilpotence bound `|J^[n] d x| ≤ M |x|^n / n!`.

2. **Resolvent & Neumann series** (`(I - λ J)⁻¹ = ∑ λ^n J^n`):
   - `neumannPartial`: `S_n(λ, g) = ∑_{k=0}^n λ^k J^[k] g`.
   - `neumann_resolvent_identity`: `(I - λ J)(S_n(λ, g)) x = g x - λ^(n+1) (J^[n+1] g x)`.
   - `neumann_applied_one_eq_exp_partial` & `neumann_applied_one_tendsto_exp`:
     `S_n(λ, 1)(x) = ∑_{k=0}^n (λ x)^k / k! → exp (λ x)` for all `λ, x : ℝ`.
   - `neumann_resolvent_residual_tendsto_zero`: for any continuous `g`,
     `(I - λ J)(S_n(λ, g)) x → g x` as `n → ∞`.

3. **Natural-order semigroup & power rule (bridge to Riemann–Liouville `J^α`)**:
   - `volterra_semigroup_nat`: `J^[m] (J^[n] g) = J^[m + n] g`.
   - `volterra_pow_rule_nat`: `J^[n] (fun t => t^m / m!) x = x^(n + m) / (n + m)!`.
   - `volterra_one_eq_gamma`: `J^[n] (fun _ => 1) x = x^n / Real.Gamma (n + 1)`.

4. **Logarithm & arctangent as direct integral operators**:
   - `ln_as_integral_operator`: `∫ t in (1 : ℝ)..x, 1 / t = Real.log x` for `x > 0`.
   - `ln_one_add_as_volterra`: `J (fun t => 1 / (1 + t)) x = Real.log (1 + x)` for `x > -1`.
   - `exp_inv_ln_integral`: `Real.exp (∫ t in (1 : ℝ)..x, 1 / t) = x` (`x > 0`) and
     `∫ t in (1 : ℝ)..(Real.exp y), 1 / t = y` (`y : ℝ`).
   - `arctan_as_volterra`: `J (fun t => 1 / (1 + t ^ 2)) x = Real.arctan x`.
-/

namespace OperatorMapStage7

open Filter Topology
open OperatorMapStage6h (volterra continuous_volterra continuous_volterra_iterate)

-- ============================================================================
-- 0. Linearity and local-bound Volterra estimate
-- ============================================================================

/-- Linearity of the Volterra operator `J` on continuous functions. -/
lemma volterra_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    volterra (fun t => f t + g t) x = volterra f x + volterra g x := by
  unfold volterra
  exact intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma volterra_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    volterra (fun t => f t - g t) x = volterra f x - volterra g x := by
  unfold volterra
  exact intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma volterra_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    volterra (fun t => c * f t) x = c * volterra f x := by
  unfold volterra
  exact intervalIntegral.integral_const_mul c f

/-- Iterated linearity: `J^[k] (c * f) = c * J^[k] f`. -/
lemma volterra_iterate_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    volterra^[k] (fun t => c * f t) x = c * volterra^[k] f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : volterra^[k] (fun t => c * f t) = fun t => c * volterra^[k] f t :=
      funext ih
    rw [hfun]
    exact volterra_const_mul c (volterra^[k] f) x

/-- Iterated linearity: `J^[k] (f - g) = J^[k] f - J^[k] g` for continuous `f, g`. -/
lemma volterra_iterate_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) (x : ℝ) :
    volterra^[k] (fun t => f t - g t) x = volterra^[k] f x - volterra^[k] g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : volterra^[k] (fun t => f t - g t) = fun t => volterra^[k] f t - volterra^[k] g t :=
      funext ih
    rw [hfun]
    exact volterra_sub (continuous_volterra_iterate hf k) (continuous_volterra_iterate hg k) x

/-- Local Volterra bound on `[-R, R]`: if `|g t| ≤ M` for `|t| ≤ R`, then
`|(J^[n] g)(x)| ≤ M * |x|^n / n!` for `|x| ≤ R`. -/
theorem volterra_iterate_bound_local {g : ℝ → ℝ} (hg : Continuous g)
    (R : ℝ) (hR : 0 ≤ R) (M : ℝ) (hM : ∀ t, |t| ≤ R → |g t| ≤ M)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    |volterra^[n] g x| ≤ M * |x| ^ n / (n.factorial : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simpa using hR))
  induction n generalizing x with
  | zero => simpa using hM x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show |∫ t in (0 : ℝ)..x, (volterra^[n] g) t| ≤ M * |x| ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hc := continuous_volterra_iterate hg n
    let F : ℝ → ℝ := fun t => M * |t| ^ n / (n.factorial : ℝ)
    have hF : Continuous F := (continuous_const.mul (continuous_abs.pow n)).div_const _
    have key : ∀ a b : ℝ, a ≤ b → (∀ t, a ≤ t → t ≤ b → |t| ≤ R) →
        |∫ t in a..b, (volterra^[n] g) t| ≤ ∫ t in a..b, F t := by
      intro a b hab hseg
      calc |∫ t in a..b, (volterra^[n] g) t|
          ≤ ∫ t in a..b, |(volterra^[n] g) t| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ t in a..b, F t := by
            apply intervalIntegral.integral_mono_on hab
            · exact hc.abs.intervalIntegrable _ _
            · exact hF.intervalIntegrable _ _
            · intro t ht; exact ih t (hseg t ht.1 ht.2)
    have hFint : ∀ a b : ℝ, ∫ t in a..b, F t = M / (n.factorial : ℝ) * ∫ t in a..b, |t| ^ n := by
      intro a b
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; simp [F]; ring
    have hnext : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rcases le_or_gt 0 x with hx0 | hx0
    · have h1 := key 0 x hx0 (fun t ht1 ht2 => by
        rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg ht1]; linarith)
      rw [hFint] at h1
      have habs : ∫ t in (0 : ℝ)..x, |t| ^ n = x ^ (n + 1) / (n + 1) := by
        have heq : (∫ t in (0 : ℝ)..x, |t| ^ n) = ∫ t in (0 : ℝ)..x, t ^ n := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le hx0] at ht; exact ht.1
          simp [abs_of_nonneg ht0]
        rw [heq, integral_pow]; simp
      rw [habs] at h1
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_nonneg hx0, hnext]; field_simp
    · have hxle : x ≤ 0 := hx0.le
      have h1 := key x 0 hxle (fun t ht1 ht2 => by
        rw [abs_of_neg hx0] at hx; rw [abs_of_nonpos ht2]; linarith)
      rw [hFint] at h1
      have habs : ∫ t in x..(0 : ℝ), |t| ^ n = (-x) ^ (n + 1) / (n + 1) := by
        have h2 : ∫ t in x..(0 : ℝ), |t| ^ n = ∫ t in x..(0 : ℝ), (-t) ^ n := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : t ≤ 0 := by rw [Set.uIcc_of_le hxle] at ht; exact ht.2
          simp [abs_of_nonpos ht0]
        rw [h2]
        have hsub := intervalIntegral.integral_comp_neg (fun u => u ^ n) (a := x) (b := 0)
        simp only [neg_zero] at hsub
        rw [hsub, integral_pow]; ring
      rw [habs] at h1
      show |∫ t in (0 : ℝ)..x, _| ≤ _
      rw [intervalIntegral.integral_symm x 0, abs_neg]
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_neg hx0, hnext]; field_simp

-- ============================================================================
-- 1. Higher-Order Fixed Points: exp(λ x), cosh, sinh, cos, sin, and Uniqueness
-- ============================================================================

/-- `exp (λ x)` is a fixed point of `f ↦ 1 + λ · J f`. -/
theorem volterra_exp_scaled_fixed (lam : ℝ) (x : ℝ) :
    1 + lam * volterra (fun t => Real.exp (lam * t)) x = Real.exp (lam * x) := by
  unfold volterra
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u => Real.exp (lam * u)) (lam * Real.exp (lam * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u => lam * u) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 : HasDerivAt (fun u => Real.exp (lam * u)) (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t h1
    simpa [mul_comm] using h2
  have hint : IntervalIntegrable (fun t => lam * Real.exp (lam * t)) MeasureTheory.volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [mul_zero, Real.exp_zero] at hftc
  linarith

/-- `J cosh = sinh`. -/
lemma volterra_cosh_eq_sinh (x : ℝ) : volterra Real.cosh x = Real.sinh x := by
  unfold volterra
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Real.sinh (Real.cosh t) t :=
    fun t _ => Real.hasDerivAt_sinh t
  have hint : IntervalIntegrable Real.cosh MeasureTheory.volume 0 x :=
    Real.continuous_cosh.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [Real.sinh_zero] using hftc

/-- `J sinh = cosh - 1`. -/
lemma volterra_sinh_eq_cosh_sub_one (x : ℝ) : volterra Real.sinh x = Real.cosh x - 1 := by
  unfold volterra
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Real.cosh (Real.sinh t) t :=
    fun t _ => Real.hasDerivAt_cosh t
  have hint : IntervalIntegrable Real.sinh MeasureTheory.volume 0 x :=
    Real.continuous_sinh.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [Real.cosh_zero] using hftc

/-- `cosh` is a fixed point of `f ↦ 1 + J^[2] f`. -/
theorem volterra_cosh_fixed (x : ℝ) :
    1 + volterra^[2] Real.cosh x = Real.cosh x := by
  change 1 + volterra (volterra Real.cosh) x = Real.cosh x
  have h1 : volterra Real.cosh = Real.sinh := funext volterra_cosh_eq_sinh
  rw [h1, volterra_sinh_eq_cosh_sub_one]
  ring

/-- `sinh` is a fixed point of `f ↦ id + J^[2] f`. -/
theorem volterra_sinh_fixed (x : ℝ) :
    x + volterra^[2] Real.sinh x = Real.sinh x := by
  change x + volterra (volterra Real.sinh) x = Real.sinh x
  have h1 : volterra Real.sinh = fun t => Real.cosh t - 1 := funext volterra_sinh_eq_cosh_sub_one
  rw [h1, volterra_sub Real.continuous_cosh continuous_const, volterra_cosh_eq_sinh]
  unfold volterra
  simp

/-- `cos` is a fixed point of `f ↦ 1 - J^[2] f`. -/
theorem volterra_cos_fixed (x : ℝ) :
    1 - volterra^[2] Real.cos x = Real.cos x := by
  change 1 - volterra (volterra Real.cos) x = Real.cos x
  have h1 : volterra Real.cos = Real.sin := by
    funext t; unfold volterra; rw [integral_cos, Real.sin_zero]; ring
  rw [h1]
  unfold volterra
  rw [integral_sin, Real.cos_zero]
  ring

/-- `sin` is a fixed point of `f ↦ id - J^[2] f`. -/
theorem volterra_sin_fixed (x : ℝ) :
    x - volterra^[2] Real.sin x = Real.sin x := by
  change x - volterra (volterra Real.sin) x = Real.sin x
  have h1 : volterra Real.sin = fun t => 1 - Real.cos t := by
    funext t; unfold volterra; rw [integral_sin, Real.cos_zero]
  rw [h1, volterra_sub continuous_const Real.continuous_cos]
  unfold volterra
  rw [integral_cos, Real.sin_zero]
  simp

/-- Helper: `a^n / n! → 0` for any `a ≥ 0`. -/
lemma tendsto_pow_div_factorial_zero (a : ℝ) :
    Tendsto (fun n : ℕ => a ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable.tendsto_atTop_zero
  refine h.congr fun n => ?_
  simp [div_eq_inv_mul]

/-- **General Higher-Order Fixed-Point Uniqueness**:
For ANY `k ≥ 1`, ANY `c : ℝ`, and ANY forcing function `g : ℝ → ℝ`, if `f1, f2` are continuous
and both satisfy `f = g + c · J^[k] f` on `ℝ`, then `f1 = f2`.
Covers `exp (λ x)` (`k = 1`), `cosh`, `sinh`, `cos`, `sin` (`k = 2`) uniformly! -/
theorem volterra_k_fixed_point_unique
    (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (g f1 f2 : ℝ → ℝ)
    (hf1 : Continuous f1) (hf2 : Continuous f2)
    (h1 : ∀ x, f1 x = g x + c * volterra^[k] f1 x)
    (h2 : ∀ x, f2 x = g x + c * volterra^[k] f2 x) :
    f1 = f2 := by
  let d : ℝ → ℝ := fun x => f1 x - f2 x
  have hd_cont : Continuous d := hf1.sub hf2
  have hd_step : ∀ x, d x = c * volterra^[k] d x := by
    intro x
    show f1 x - f2 x = c * volterra^[k] (fun t => f1 t - f2 t) x
    rw [volterra_iterate_sub hf1 hf2 k x, h1 x, h2 x]
    ring
  have hd_iter : ∀ n : ℕ, ∀ x, d x = c ^ n * volterra^[k * n] d x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [ih x]
      have hfun : d = fun t => c * volterra^[k] d t := funext hd_step
      conv_lhs => rw [hfun]
      rw [volterra_iterate_const_mul]
      rw [← Function.iterate_add_apply, show k * n + k = k * (n + 1) by ring, pow_succ]
      ring
  funext x
  set R : ℝ := |x| with hRdef
  have hR : 0 ≤ R := abs_nonneg x
  -- Since d is continuous on the compact interval [-R, R], |d| is bounded by some M on [-R, R]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, |t| ≤ R → |d t| ≤ M := by
    have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
    have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, hR⟩
    obtain ⟨t0, _, ht0max⟩ := hcomp.exists_isMaxOn hne hd_cont.abs.continuousOn
    refine ⟨|d t0|, fun t ht => ?_⟩
    exact ht0max (abs_le.mp ht)
  have hbound : ∀ n : ℕ, |d x| ≤ M * (|c| * (R ^ k)) ^ n / ((k * n).factorial : ℝ) := by
    intro n
    rw [hd_iter n x, abs_mul, abs_pow]
    have hv := volterra_iterate_bound_local hd_cont R hR M hM (k * n) x (le_refl R)
    have h1 := mul_le_mul_of_nonneg_left hv (pow_nonneg (abs_nonneg c) n)
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, pow_mul]
    ring
  -- Bound further by M * (|c| * R^k + 1)^(k * n) / (k * n)! → 0 as n → ∞
  set A : ℝ := |c| * R ^ k + 1
  have hA1 : 1 ≤ A := by
    have : 0 ≤ |c| * R ^ k := mul_nonneg (abs_nonneg c) (pow_nonneg hR k)
    linarith
  have hbound2 : ∀ n : ℕ, |d x| ≤ M * (A ^ (k * n) / ((k * n).factorial : ℝ)) := by
    intro n
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simpa using hR))
    have hpow : (|c| * R ^ k) ^ n ≤ A ^ (k * n) := by
      have hle1 : (|c| * R ^ k) ^ n ≤ A ^ n :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg c) (pow_nonneg hR k)) (by linarith) n
      have hle2 : A ^ n ≤ A ^ (k * n) :=
        pow_le_pow_right₀ hA1 (Nat.le_mul_of_pos_left n (by omega))
      exact le_trans hle1 hle2
    calc |d x| ≤ M * (|c| * R ^ k) ^ n / ((k * n).factorial : ℝ) := hbound n
      _ = M * ((|c| * R ^ k) ^ n / ((k * n).factorial : ℝ)) := by ring
      _ ≤ M * (A ^ (k * n) / ((k * n).factorial : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact div_le_div_of_nonneg_right hpow (by positivity)
  have hlim : Tendsto (fun n : ℕ => M * (A ^ (k * n) / ((k * n).factorial : ℝ))) atTop (𝓝 0) := by
    have hmul_tendsto : Tendsto (fun n : ℕ => k * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn =>
        le_trans hn (Nat.le_mul_of_pos_left n (by omega))⟩
    have h0 := (tendsto_pow_div_factorial_zero A).comp hmul_tendsto
    simpa [Function.comp] using h0.const_mul M
  have hdx0 : |d x| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound2)
  have hdx : d x = 0 := abs_nonpos_iff.mp hdx0
  exact sub_eq_zero.mp hdx

-- ============================================================================
-- 2. Resolvent and Neumann Series: (I - λ J)⁻¹ = ∑ λ^n J^n
-- ============================================================================

/-- The `n`-th partial sum of the Neumann series `∑_{k=0}^n λ^k J^[k] g`. -/
noncomputable def neumannPartial (lam : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), lam ^ k * (volterra^[k] g x)

/-- **Exact Resolvent Identity**: `(I - λ J)(S_n(λ, g)) x = g x - λ^(n+1) (J^[n+1] g x)`. -/
theorem neumann_resolvent_identity (lam : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    neumannPartial lam n g x - lam * volterra (neumannPartial lam n g) x =
      g x - lam ^ (n + 1) * (volterra^[n + 1] g x) := by
  unfold neumannPartial
  have hint : volterra (fun t => ∑ k ∈ Finset.range (n + 1), lam ^ k * volterra^[k] g t) x =
      ∑ k ∈ Finset.range (n + 1), lam ^ k * volterra^[k + 1] g x := by
    unfold volterra
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, Function.iterate_succ_apply']
    · intro k _
      exact (continuous_const.mul (continuous_volterra_iterate hg k)).intervalIntegrable _ _
  rw [hint, Finset.mul_sum]
  have hmul : ∑ k ∈ Finset.range (n + 1), lam * (lam ^ k * volterra^[k + 1] g x) =
      ∑ k ∈ Finset.range (n + 1), lam ^ (k + 1) * volterra^[k + 1] g x := by
    apply Finset.sum_congr rfl
    intro k _; rw [pow_succ]; ring
  rw [hmul]
  -- Telescope: ∑_{k=0}^n a_k - ∑_{k=0}^n a_{k+1} = a_0 - a_{n+1}
  set a : ℕ → ℝ := fun k => lam ^ k * volterra^[k] g x
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k - ∑ k ∈ Finset.range (m + 1), a (k + 1) =
      a 0 - a (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ a (m + 1), Finset.sum_range_succ (fun k => a (k + 1)) (m + 1)]
      linarith
  simpa [a] using htel n

-- ============================================================================
-- 3. Natural-Order Semigroup & Power Rule (Bridge to Riemann–Liouville J^α)
-- ============================================================================

/-- **Natural-order semigroup**: `J^[m] (J^[n] g) = J^[m + n] g`. -/
theorem volterra_semigroup_nat (m n : ℕ) (g : ℝ → ℝ) :
    volterra^[m] (volterra^[n] g) = volterra^[m + n] g := by
  rw [Function.iterate_add_apply]

/-- **Natural-order power rule**: `J^[n] (fun t => t^m / m!) x = x^(n + m) / (n + m)!`. -/
theorem volterra_pow_rule_nat (n m : ℕ) (x : ℝ) :
    volterra^[n] (fun t => t ^ m / (m.factorial : ℝ)) x =
      x ^ (n + m) / ((n + m).factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hfun : volterra^[n] (fun t => t ^ m / (m.factorial : ℝ)) =
        fun t => t ^ (n + m) / ((n + m).factorial : ℝ) := funext ih
    rw [hfun]
    unfold volterra
    rw [intervalIntegral.integral_div, integral_pow]
    have hnext : ((n + 1 + m).factorial : ℝ) = ((n + m : ℕ) + 1) * ((n + m).factorial : ℝ) := by
      rw [show n + 1 + m = (n + m) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hpow : x ^ (n + 1 + m) = x ^ (n + m + 1) := by congr 1; ring
    rw [hnext, hpow]
    have hfac : (0 : ℝ) < ((n + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + m)
    have hden : ((n + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    field_simp

/-- **Gamma-function form (bridge to Riemann–Liouville `J^α 1 = x^α / Γ(α + 1)`)**:
For every `n : ℕ`, `J^[n] 1 x = x^n / Real.Gamma (n + 1)`. -/
theorem volterra_one_eq_gamma (n : ℕ) (x : ℝ) :
    volterra^[n] (fun _ => (1 : ℝ)) x = x ^ n / Real.Gamma ((n : ℝ) + 1) := by
  have h := volterra_pow_rule_nat n 0 x
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero] at h
  rw [h, Real.Gamma_nat_eq_factorial]

/-- Applying the Neumann partial sum to `1` yields the scaled Taylor partial sum of `exp (λ x)`. -/
theorem neumann_applied_one_eq_exp_partial (lam : ℝ) (n : ℕ) (x : ℝ) :
    neumannPartial lam n (fun _ => (1 : ℝ)) x =
      ∑ k ∈ Finset.range (n + 1), (lam * x) ^ k / (k.factorial : ℝ) := by
  unfold neumannPartial
  apply Finset.sum_congr rfl
  intro k _
  have h := volterra_pow_rule_nat k 0 x
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero] at h
  rw [h, mul_pow]
  ring

/-- **Resolvent on `1` gives `exp (λ x)`**: `(I - λ J)⁻¹ 1 = ∑_{k=0}^∞ λ^k J^[k] 1 = exp (λ x)`. -/
theorem neumann_applied_one_tendsto_exp (lam x : ℝ) :
    Tendsto (fun n : ℕ => neumannPartial lam n (fun _ => (1 : ℝ)) x) atTop (𝓝 (Real.exp (lam * x))) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (lam * x))
  rw [Real.exp_eq_exp_ℝ]
  have hs : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), ((i.factorial : ℝ))⁻¹ • (lam * x) ^ i)
      atTop (𝓝 (NormedSpace.exp (lam * x))) := h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hs.congr fun n => ?_
  rw [neumann_applied_one_eq_exp_partial]
  simp [div_eq_inv_mul]

/-- **Resolvent residual vanishes**: for ANY continuous `g`, `(I - λ J)(S_n(λ, g)) x → g x`. -/
theorem neumann_resolvent_residual_tendsto_zero (lam : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Tendsto (fun n : ℕ => neumannPartial lam n g x - lam * volterra (neumannPartial lam n g) x)
      atTop (𝓝 (g x)) := by
  have hrewrite : (fun n : ℕ => neumannPartial lam n g x - lam * volterra (neumannPartial lam n g) x) =
      fun n : ℕ => g x - lam ^ (n + 1) * volterra^[n + 1] g x :=
    funext fun n => neumann_resolvent_identity lam n hg x
  rw [hrewrite]
  have hres : Tendsto (fun n : ℕ => lam ^ (n + 1) * volterra^[n + 1] g x) atTop (𝓝 0) := by
    set R : ℝ := |x|
    have hR : 0 ≤ R := abs_nonneg x
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, |t| ≤ R → |g t| ≤ M := by
      have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
      have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, hR⟩
      obtain ⟨t0, _, ht0max⟩ := hcomp.exists_isMaxOn hne hg.abs.continuousOn
      exact ⟨|g t0|, fun t ht => ht0max (abs_le.mp ht)⟩
    have h0 : Tendsto (fun n : ℕ => M * ((|lam| * R) ^ (n + 1) / ((n + 1).factorial : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_div_factorial_zero (|lam| * R)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp] using h1.const_mul M
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hv := volterra_iterate_bound_local hg R hR M hM (n + 1) x (le_refl R)
    have hmul := mul_le_mul_of_nonneg_left hv (pow_nonneg (abs_nonneg lam) (n + 1))
    refine hmul.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  simpa using tendsto_const_nhds.sub hres

-- ============================================================================
-- 4. Logarithm and Arctangent as Direct Integral Operators
-- ============================================================================

/-- **`ln` as an integral operator applied to `1 / t`**:
For every `x > 0`, `∫ t in (1 : ℝ)..x, 1 / t = Real.log x`. -/
theorem ln_as_integral_operator (x : ℝ) (hx : 0 < x) :
    ∫ t in (1 : ℝ)..x, (1 : ℝ) / t = Real.log x := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) x := by
    intro hmem
    rw [Set.mem_uIcc] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
  rw [integral_one_div h0, div_one]

/-- **`ln (1 + x)` as the plain Volterra operator `J` applied to `1 / (1 + t)`**:
For every `x > -1`, `J (fun t => 1 / (1 + t)) x = Real.log (1 + x)`. -/
theorem ln_one_add_as_volterra (x : ℝ) (hx : -1 < x) :
    volterra (fun t => (1 : ℝ) / (1 + t)) x = Real.log (1 + x) := by
  unfold volterra
  have hsub := intervalIntegral.integral_comp_add_left (fun u => (1 : ℝ) / u) (1 : ℝ) (a := (0 : ℝ)) (b := x)
  simp only [add_zero] at hsub
  rw [hsub]
  have h1 : 0 < 1 + x := by linarith
  exact ln_as_integral_operator (1 + x) h1

/-- **`exp` is the inverse of the `ln` integral operator**:
(1) `exp (∫_1^x 1/t dt) = x` for `x > 0`;
(2) `∫_1^{exp y} 1/t dt = y` for all `y : ℝ`. -/
theorem exp_inv_ln_integral :
    (∀ x : ℝ, 0 < x → Real.exp (∫ t in (1 : ℝ)..x, (1 : ℝ) / t) = x) ∧
    (∀ y : ℝ, ∫ t in (1 : ℝ)..(Real.exp y), (1 : ℝ) / t = y) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [ln_as_integral_operator x hx, Real.exp_log hx]
  · rw [ln_as_integral_operator (Real.exp y) (Real.exp_pos y), Real.log_exp]

/-- **`arctan` as the plain Volterra operator `J` applied to `1 / (1 + t^2)`**:
For every `x : ℝ`, `J (fun t => 1 / (1 + t^2)) x = Real.arctan x`. -/
theorem arctan_as_volterra (x : ℝ) :
    volterra (fun t => (1 : ℝ) / (1 + t ^ 2)) x = Real.arctan x := by
  unfold volterra
  have h := integral_inv_one_add_sq (a := (0 : ℝ)) (b := x)
  simp only [Real.arctan_zero, sub_zero, one_div] at h ⊢
  exact h

end OperatorMapStage7
