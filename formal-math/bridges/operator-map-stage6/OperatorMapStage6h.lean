import Mathlib
import OperatorMapStage6g
import OperatorMapStage6c
import OperatorMapStage6d

/-!
# Stage 6h: Continuous side — one-variable fixed-step rational maps, and Euler with step x/n

All denominator hypotheses are orbit-only. Zero `sorry`.

1. `one_var_iterate_eq_pow_mul`: a fixed-step multiplicative rational step `a' = a * P(x)/Q(x)`
   has orbit `a_n = a_0 * (P(x)/Q(x))^n`: geometric growth at the fixed rate `P(x)/Q(x)` per step.
   Euler, trapezoidal and diagonal Padé steps for `y' = y` are of this form.
2. `one_var_fixed_step_limit_ne_exp`: if such an orbit converges to a finite limit for every `x` in a
   non-empty open interval, the limit is rational in `x`, hence never `Real.exp x`.
3. `one_var_rational_convergent_limit_fixed`, `one_var_rational_convergent_cannot_reach_exp`:
   for a general one-variable rational step `a' = P(x, a)/Q(x, a)`, any finite limit is a fixed
   point, `L * Q(x, L) = P(x, L)`; unless the step is the identity, `L` is algebraic over `ℚ(x)`,
   hence not `Real.exp x`.
4. `jointly_convergent_coupled_limit_fixed_point`: for a mutually coupled rational rule
   `(a', b') = (P1/Q1, P2/Q2)` in `(a, b, x)`, if BOTH state variables converge to finite limits,
   the limit is a fixed point of the rule.
5. `euler_step_xn_tendsto_exp`: Euler's method for `y' = y` with step `x/n`, `n` steps, from `1`,
   gives `(1 + x/n)^n → Real.exp x` (alias of `fractional_growth_compound_exp`).
6. `harmonic_clock_orbit`: the rational self-clock `b' = b/(1+b)` from `b_0 = 1` gives `b_n = 1/(n+1)`.
-/

namespace OperatorMapStage6h

open Filter Topology
open OperatorMapStage6 (iter2)
open OperatorMapStage6c (no_alg_exp)
open OperatorMapStage6d (BivPoly evalBiv)
open OperatorMapStage6g (fractional_growth_compound_exp)

-- ============================================================================
-- 1. Fixed-step multiplicative rational step: geometric orbit
-- ============================================================================

/-- **Geometric orbit.** Iterating the fixed step `a' = a * (P(x)/Q(x))` gives
`a_n = a_0 * (P(x)/Q(x))^n`. -/
theorem one_var_iterate_eq_pow_mul (P Q : Polynomial ℝ) (x a0 : ℝ) (n : ℕ) :
    (fun a => a * (P.eval x / Q.eval x))^[n] a0 = a0 * (P.eval x / Q.eval x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

/-- Euler step with fixed step `h`: multiplier `1 + h`. -/
theorem euler_fixed_step_orbit (h a0 : ℝ) (n : ℕ) :
    (fun a => a * (1 + h))^[n] a0 = a0 * (1 + h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

/-- Trapezoidal (diagonal Padé `[1/1]`) step with fixed step `h`:
multiplier `(1 + h/2)/(1 - h/2)`. -/
theorem trapezoid_fixed_step_orbit (h a0 : ℝ) (n : ℕ) :
    (fun a => a * ((1 + h / 2) / (1 - h / 2)))^[n] a0 = a0 * ((1 + h / 2) / (1 - h / 2)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

/-- **A fixed-step multiplicative rational iteration never converges to `exp`.**
If `a_n = a_0(x) * (P(x)/Q(x))^n`, with rational start `a_0 = A0/B0`, converges to a finite limit
`L x` for every `x` in a non-empty open interval, then `L` is not `Real.exp x` there. -/
theorem one_var_fixed_step_limit_ne_exp
    (P Q A0 B0 : Polynomial ℝ) (hB0 : B0 ≠ 0)
    (u v : ℝ) (huv : u < v)
    (hQne : ∀ x ∈ Set.Ioo u v, Q.eval x ≠ 0)
    (hBne : ∀ x ∈ Set.Ioo u v, B0.eval x ≠ 0)
    (L : ℝ → ℝ)
    (hconv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun n : ℕ => (fun a => a * (P.eval x / Q.eval x))^[n] (A0.eval x / B0.eval x))
        atTop (𝓝 (L x))) :
    ¬ ∀ x ∈ Set.Ioo u v, L x = Real.exp x := by
  intro hL
  have key : ∀ x ∈ Set.Ioo u v, L x * (Q.eval x - P.eval x) = 0 := by
    intro x hx
    set r := P.eval x / Q.eval x with hr
    set a0 := A0.eval x / B0.eval x with ha0
    have hc := hconv x hx
    simp only [one_var_iterate_eq_pow_mul] at hc
    have hc1 : Tendsto (fun n : ℕ => a0 * r ^ (n + 1)) atTop (𝓝 (L x)) :=
      hc.comp (tendsto_add_atTop_nat 1)
    have hc2 : Tendsto (fun n : ℕ => a0 * r ^ n * r) atTop (𝓝 (L x * r)) := hc.mul_const r
    have heq : L x = L x * r := by
      apply tendsto_nhds_unique hc1
      exact hc2.congr fun n => by ring
    have hQx := hQne x hx
    have h0 : L x * (1 - r) = 0 := by linarith
    have h1 : 1 - r = (Q.eval x - P.eval x) / Q.eval x := by
      rw [hr]; field_simp
    rw [h1] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h, zero_mul]
    · rw [((div_eq_zero_iff).mp h).resolve_right hQx, mul_zero]
  have hPQ : P = Q := by
    by_contra hne
    have hdiff : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hinf : Set.Infinite {x : ℝ | (Q - P).eval x = 0} := by
      refine (Set.Ioo_infinite huv).mono fun x hx => ?_
      have hk := key x hx
      rw [hL x hx] at hk
      have := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos x).ne'
      simpa [Polynomial.eval_sub] using this
    have hfin : {x : ℝ | (Q - P).eval x = 0}.Finite :=
      (Q - P).roots.toFinset.finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_roots hdiff, Polynomial.IsRoot.def] using hx
    exact hinf hfin
  refine no_alg_exp u v huv ⟨Polynomial.C B0 * Polynomial.X - Polynomial.C A0, ?_, ?_⟩
  · intro h0
    have hc := congr_arg (fun p => Polynomial.coeff p 1) h0
    simp at hc
    exact hB0 hc
  · intro x hx
    have hc := hconv x hx
    have hconst : ∀ n : ℕ, (fun a => a * (P.eval x / Q.eval x))^[n] (A0.eval x / B0.eval x)
        = A0.eval x / B0.eval x := by
      intro n
      rw [one_var_iterate_eq_pow_mul, hPQ, div_self (hQne x hx), one_pow, mul_one]
    have hc := hc.congr hconst
    have hLa0 : L x = A0.eval x / B0.eval x := tendsto_nhds_unique hc tendsto_const_nhds
    have hLx := hL x hx
    simp only [evalBiv, OperatorMapStage5.evalBiv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← hLx, hLa0]
    field_simp [hBne x hx]
    simp only [Polynomial.coe_evalRingHom]; ring

-- ============================================================================
-- 2. General one-variable rational step: convergent limits are fixed points
-- ============================================================================

/-- The one-variable rational step `a ↦ P(x, a) / Q(x, a)`. -/
noncomputable def ratStep (P Q : BivPoly) (x : ℝ) (a : ℝ) : ℝ :=
  evalBiv P x a / evalBiv Q x a

lemma continuous_evalBiv_right (P : BivPoly) (x : ℝ) : Continuous fun a => evalBiv P x a :=
  (P.map (Polynomial.evalRingHom x)).continuous

/-- **Convergent orbits end at fixed points.** If the orbit of `a' = P(x,a)/Q(x,a)` converges to
`L`, then `L * Q(x, L) = P(x, L)`. The step equation is assumed only along the orbit. -/
theorem one_var_rational_convergent_limit_fixed
    (P Q : BivPoly) (x a0 L : ℝ)
    (hstep : ∀ n : ℕ,
      (ratStep P Q x)^[n + 1] a0 * evalBiv Q x ((ratStep P Q x)^[n] a0)
        = evalBiv P x ((ratStep P Q x)^[n] a0))
    (hconv : Tendsto (fun n : ℕ => (ratStep P Q x)^[n] a0) atTop (𝓝 L)) :
    L * evalBiv Q x L = evalBiv P x L := by
  have hs : Tendsto (fun n : ℕ => (ratStep P Q x)^[n + 1] a0) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hconv
  have hl : Tendsto (fun n : ℕ => (ratStep P Q x)^[n + 1] a0 *
      evalBiv Q x ((ratStep P Q x)^[n] a0)) atTop (𝓝 (L * evalBiv Q x L)) :=
    hs.mul (((continuous_evalBiv_right Q x).tendsto L).comp hconv)
  have hr : Tendsto (fun n : ℕ => evalBiv P x ((ratStep P Q x)^[n] a0)) atTop
      (𝓝 (evalBiv P x L)) := ((continuous_evalBiv_right P x).tendsto L).comp hconv
  exact tendsto_nhds_unique (hl.congr fun n => hstep n) hr

/-- **A convergent one-variable rational iteration cannot reach `exp`.**
The denominator is assumed nonzero only along the orbit. If the step is the identity
(`P = X * Q`), the orbit is constant, equal to the rational start `A0/B0`. -/
theorem one_var_rational_convergent_cannot_reach_exp
    (P Q : BivPoly) (A0 B0 : Polynomial ℝ) (hB0 : B0 ≠ 0)
    (u v : ℝ) (huv : u < v)
    (hBne : ∀ x ∈ Set.Ioo u v, B0.eval x ≠ 0)
    (hQorb : ∀ x ∈ Set.Ioo u v, ∀ n : ℕ,
      evalBiv Q x ((ratStep P Q x)^[n] (A0.eval x / B0.eval x)) ≠ 0)
    (hconv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun n : ℕ => (ratStep P Q x)^[n] (A0.eval x / B0.eval x)) atTop (𝓝 (Real.exp x))) :
    False := by
  have hstep : ∀ x ∈ Set.Ioo u v, ∀ n : ℕ,
      (ratStep P Q x)^[n + 1] (A0.eval x / B0.eval x) *
          evalBiv Q x ((ratStep P Q x)^[n] (A0.eval x / B0.eval x))
        = evalBiv P x ((ratStep P Q x)^[n] (A0.eval x / B0.eval x)) := by
    intro x hx n
    rw [Function.iterate_succ_apply']
    unfold ratStep
    exact div_mul_cancel₀ _ (hQorb x hx n)
  have hfix : ∀ x ∈ Set.Ioo u v, evalBiv (P - Polynomial.X * Q) x (Real.exp x) = 0 := by
    intro x hx
    have h := one_var_rational_convergent_limit_fixed P Q x _ _ (hstep x hx) (hconv x hx)
    simp only [evalBiv, OperatorMapStage5.evalBiv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h ⊢
    linarith
  by_cases hE : P - Polynomial.X * Q = 0
  · have hPQ : P = Polynomial.X * Q := sub_eq_zero.mp hE
    refine no_alg_exp u v huv ⟨Polynomial.C B0 * Polynomial.X - Polynomial.C A0, ?_, ?_⟩
    · intro h0
      have hc := congr_arg (fun p => Polynomial.coeff p 1) h0
      simp at hc
      exact hB0 hc
    · intro x hx
      have hconst : ∀ n : ℕ, (ratStep P Q x)^[n] (A0.eval x / B0.eval x) = A0.eval x / B0.eval x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          unfold ratStep
          have hq := hQorb x hx n
          rw [ih] at hq
          have hPval : evalBiv P x (A0.eval x / B0.eval x) =
              (A0.eval x / B0.eval x) * evalBiv Q x (A0.eval x / B0.eval x) := by
            rw [hPQ]
            simp only [evalBiv, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X]
          rw [hPval, mul_div_assoc, div_self hq, mul_one]
      have hc := hconv x hx
      have hc := hc.congr hconst
      have hLa0 : Real.exp x = A0.eval x / B0.eval x := tendsto_nhds_unique hc tendsto_const_nhds
      simp only [evalBiv, OperatorMapStage5.evalBiv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hLa0]
      field_simp [hBne x hx]
      simp only [Polynomial.coe_evalRingHom]; ring
  · exact no_alg_exp u v huv ⟨_, hE, hfix⟩

-- ============================================================================
-- 3. Mutually coupled rules: jointly convergent orbits end at fixed points
-- ============================================================================

/-- A trivariate polynomial `R(x, a, b)`, given as a polynomial in `b` over `ℝ[x][a]`. -/
abbrev Triv := Polynomial BivPoly

noncomputable def evalTriv (R : Triv) (x a b : ℝ) : ℝ :=
  (R.map (OperatorMapStage6c.evalBivHom x a)).eval b

lemma continuous_evalTriv (R : Triv) (x : ℝ) : Continuous fun p : ℝ × ℝ => evalTriv R x p.1 p.2 := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun p' : ℝ × ℝ => evalTriv (p + q) x p'.1 p'.2) =
        fun p' : ℝ × ℝ => evalTriv p x p'.1 p'.2 + evalTriv q x p'.1 p'.2 := by
      funext p'; simp [evalTriv]
    rw [this]; exact hp.add hq
  | monomial n c =>
    have : (fun p' : ℝ × ℝ => evalTriv (Polynomial.monomial n c) x p'.1 p'.2) =
        fun p' : ℝ × ℝ => evalBiv c x p'.1 * p'.2 ^ n := by
      funext p'
      simp [evalTriv, Polynomial.map_monomial, OperatorMapStage6c.evalBivHom_apply, evalBiv, OperatorMapStage5.evalBiv]
    rw [this]
    exact ((continuous_evalBiv_right c x).comp continuous_fst).mul ((continuous_pow n).comp continuous_snd)

/-- **Jointly convergent mutually coupled orbits end at fixed points.**
For `(a', b') = (P1/Q1, P2/Q2)` rational in `(x, a, b)`, if `(a_m, b_m) → (L1, L2)` (both finite),
then `L1 * Q1(x, L1, L2) = P1(x, L1, L2)` and `L2 * Q2(x, L1, L2) = P2(x, L1, L2)`.
So a rule whose auxiliary state converges together with `a` can only reach limits satisfying
polynomial fixed-point equations. -/
theorem jointly_convergent_coupled_limit_fixed_point
    (P1 Q1 P2 Q2 : Triv) (x : ℝ) (s0 : ℝ × ℝ) (L1 L2 : ℝ)
    (step : ℝ × ℝ → ℝ × ℝ)
    (hstep1 : ∀ m : ℕ, (iter2 step (m + 1) s0).1 * evalTriv Q1 x (iter2 step m s0).1 (iter2 step m s0).2
      = evalTriv P1 x (iter2 step m s0).1 (iter2 step m s0).2)
    (hstep2 : ∀ m : ℕ, (iter2 step (m + 1) s0).2 * evalTriv Q2 x (iter2 step m s0).1 (iter2 step m s0).2
      = evalTriv P2 x (iter2 step m s0).1 (iter2 step m s0).2)
    (hconv : Tendsto (fun m => iter2 step m s0) atTop (𝓝 (L1, L2))) :
    L1 * evalTriv Q1 x L1 L2 = evalTriv P1 x L1 L2 ∧
    L2 * evalTriv Q2 x L1 L2 = evalTriv P2 x L1 L2 := by
  have hs : Tendsto (fun m => iter2 step (m + 1) s0) atTop (𝓝 (L1, L2)) :=
    (tendsto_add_atTop_iff_nat 1).2 hconv
  have hs1 : Tendsto (fun m => (iter2 step (m + 1) s0).1) atTop (𝓝 L1) :=
    (continuous_fst.tendsto _).comp hs
  have hs2 : Tendsto (fun m => (iter2 step (m + 1) s0).2) atTop (𝓝 L2) :=
    (continuous_snd.tendsto _).comp hs
  constructor
  · have hl : Tendsto (fun m => (iter2 step (m + 1) s0).1 *
        evalTriv Q1 x (iter2 step m s0).1 (iter2 step m s0).2) atTop
        (𝓝 (L1 * evalTriv Q1 x L1 L2)) :=
      hs1.mul (((continuous_evalTriv Q1 x).tendsto _).comp hconv)
    have hr : Tendsto (fun m => evalTriv P1 x (iter2 step m s0).1 (iter2 step m s0).2) atTop
        (𝓝 (evalTriv P1 x L1 L2)) := ((continuous_evalTriv P1 x).tendsto _).comp hconv
    exact tendsto_nhds_unique (hl.congr fun m => hstep1 m) hr
  · have hl : Tendsto (fun m => (iter2 step (m + 1) s0).2 *
        evalTriv Q2 x (iter2 step m s0).1 (iter2 step m s0).2) atTop
        (𝓝 (L2 * evalTriv Q2 x L1 L2)) :=
      hs2.mul (((continuous_evalTriv Q2 x).tendsto _).comp hconv)
    have hr : Tendsto (fun m => evalTriv P2 x (iter2 step m s0).1 (iter2 step m s0).2) atTop
        (𝓝 (evalTriv P2 x L1 L2)) := ((continuous_evalTriv P2 x).tendsto _).comp hconv
    exact tendsto_nhds_unique (hl.congr fun m => hstep2 m) hr

-- ============================================================================
-- 4. Euler with shrinking step x/n, and the rational self-clock b' = b/(1+b)
-- ============================================================================

/-- **Euler with step `x/n`, `n` steps**: `(1 + x/n)^n → Real.exp x` for every `x`.
Alias of Stage 6g `fractional_growth_compound_exp`. -/
theorem euler_step_xn_tendsto_exp (x : ℝ) :
    Tendsto (fun n : ℕ => (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x)) :=
  fractional_growth_compound_exp x

/-- The rational self-clock `b' = b / (1 + b)`. -/
noncomputable def harmonicClock (b : ℝ) : ℝ := b / (1 + b)

/-- From `b_0 = 1`, the self-clock gives `b_n = 1/(n+1)`: a rational rule that generates
shrinking steps without an external counter. -/
theorem harmonic_clock_orbit (n : ℕ) : harmonicClock^[n] 1 = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [harmonicClock]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold harmonicClock
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp


-- ============================================================================
-- 5. Clock-free, function-level: the Picard operator V f = 1 + ∫_0^x f
-- ============================================================================

/-- The Picard operator `(V f)(x) = 1 + ∫_0^x f`, acting on functions (no counter, no step index). -/
noncomputable def picard (f : ℝ → ℝ) : ℝ → ℝ := fun x => 1 + ∫ t in (0 : ℝ)..x, f t

/-- `exp` is a fixed point of the Picard operator. -/
theorem picard_exp_fixed_point : picard Real.exp = Real.exp := by
  funext x
  unfold picard
  rw [integral_exp, Real.exp_zero]
  ring

/-- The Picard iterates of the constant function `1`. -/
noncomputable def picardIter : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => picard (picardIter n)

/-- The Taylor partial sums `∑_{k=0}^{n} x^k / k!`. -/
noncomputable def taylorPartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)

/-- **Picard iterates from `f = 1` are the Taylor partial sums.** -/
theorem picardIter_eq_taylorPartial (n : ℕ) : picardIter n = taylorPartial n := by
  induction n with
  | zero =>
    funext x
    simp [picardIter, taylorPartial]
  | succ n ih =>
    funext x
    show picard (picardIter n) x = taylorPartial (n + 1) x
    rw [ih]
    unfold picard taylorPartial
    have hint : ∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)
        = ∑ k ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..x, t ^ k / (k.factorial : ℝ) := by
      rw [intervalIntegral.integral_finsetSum]
      intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hint]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫ t in (0 : ℝ)..x, t ^ k / (k.factorial : ℝ) = x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro k _
      rw [intervalIntegral.integral_div, integral_pow]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ']
    simp [taylorPartial, Finset.sum_range_succ']
    ring

/-- **Picard iterates converge to `exp`** (pointwise), via the partial sums. -/
theorem picardIter_tendsto_exp (x : ℝ) :
    Tendsto (fun n => picardIter n x) atTop (𝓝 (Real.exp x)) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  rw [Real.exp_eq_exp_ℝ]
  have hs := h.tendsto_sum_nat
  have hs' : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), ((i.factorial : ℝ))⁻¹ • x ^ i) atTop
      (𝓝 (NormedSpace.exp x)) := hs.comp (tendsto_add_atTop_nat 1)
  refine hs'.congr fun n => ?_
  rw [picardIter_eq_taylorPartial]
  simp [taylorPartial, div_eq_inv_mul]

/-- **Uniqueness of the fixed point among continuous functions.**
If `f` is continuous and `f x = 1 + ∫_0^x f` for every `x`, then `f = exp`.
Proof: `f` solves `f' = f`, `f 0 = 1`; so is `exp`; ODE uniqueness. -/
theorem picard_fixed_point_unique (f : ℝ → ℝ) (hf : Continuous f) (hfix : picard f = f) :
    f = Real.exp := by
  have hderiv : ∀ x, HasDerivAt f (f x) x := by
    intro x
    have h := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add 1
    have hfeq : (fun y => 1 + ∫ t in (0 : ℝ)..y, f t) = f := hfix
    rw [hfeq] at h
    exact h
  have hf0 : f 0 = 1 := by
    have := congrFun hfix 0
    unfold picard at this
    simpa [picard] using this.symm
  have key : ∀ x, f x * Real.exp (-x) = 1 := by
    intro x
    have hd : ∀ y, HasDerivAt (fun y => f y * Real.exp (-y)) 0 y := by
      intro y
      have h1 := hderiv y
      have h2 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
        (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      have := h1.mul h2
      convert this using 1
      ring
    have hconst := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
    simpa [hf0] using hconst
  funext x
  have := key x
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  calc f x = f x * (Real.exp (-x) * Real.exp x) := by rw [hexp, mul_one]
    _ = (f x * Real.exp (-x)) * Real.exp x := by ring
    _ = Real.exp x := by rw [this, one_mul]


-- ============================================================================
-- 6. Volterra operator: the factorial bound (quasinilpotent estimate)
-- ============================================================================

/-- The Volterra operator `(V g)(x) = ∫_0^x g`. -/
noncomputable def volterra (g : ℝ → ℝ) : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t

lemma continuous_volterra {g : ℝ → ℝ} (hg : Continuous g) : Continuous (volterra g) :=
  (intervalIntegral.differentiable_integral_of_continuous hg).continuous

lemma continuous_volterra_iterate {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    Continuous (volterra^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact continuous_volterra ih

lemma continuous_picardIter (n : ℕ) : Continuous (picardIter n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    show Continuous (picard (picardIter n))
    unfold picard
    exact continuous_const.add (intervalIntegral.differentiable_integral_of_continuous ih).continuous

/-- **Volterra bound**: if `|g t| ≤ M` for all `t`, then `|(V^[n] g)(x)| ≤ M |x|^n / n!`.
On `C[-R, R]` this gives `‖V^n‖ ≤ R^n / n!`, so `V` is quasinilpotent. -/
theorem volterra_iterate_bound {g : ℝ → ℝ} (hg : Continuous g) (M : ℝ)
    (hM : ∀ t, |g t| ≤ M) (n : ℕ) (x : ℝ) :
    |volterra^[n] g x| ≤ M * |x| ^ n / (n.factorial : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  induction n generalizing x with
  | zero => simpa using hM x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show |∫ t in (0 : ℝ)..x, (volterra^[n] g) t| ≤ M * |x| ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hc := continuous_volterra_iterate hg n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    -- comparison function
    let F : ℝ → ℝ := fun t => M * |t| ^ n / (n.factorial : ℝ)
    have hF : Continuous F := by
      apply Continuous.div_const
      exact continuous_const.mul (continuous_abs.pow n)
    have key : ∀ a b : ℝ, a ≤ b → |∫ t in a..b, (volterra^[n] g) t| ≤ ∫ t in a..b, F t := by
      intro a b hab
      calc |∫ t in a..b, (volterra^[n] g) t|
          ≤ ∫ t in a..b, |(volterra^[n] g) t| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ t in a..b, F t := by
          apply intervalIntegral.integral_mono_on hab
          · exact (hc.abs).intervalIntegrable _ _
          · exact hF.intervalIntegrable _ _
          · intro t _; exact ih t
    have hFint : ∀ a b : ℝ, ∫ t in a..b, F t = M / (n.factorial : ℝ) * ∫ t in a..b, |t| ^ n := by
      intro a b
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; simp [F]; ring
    have hnext : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rcases le_or_gt 0 x with hx | hx
    · have h1 := key 0 x hx
      rw [hFint] at h1
      have habs : ∫ t in (0 : ℝ)..x, |t| ^ n = x ^ (n + 1) / (n + 1) := by
        have heq : (∫ t in (0 : ℝ)..x, |t| ^ n) = ∫ t in (0 : ℝ)..x, t ^ n := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : 0 ≤ t := by
            rw [Set.uIcc_of_le hx] at ht; exact ht.1
          simp [abs_of_nonneg ht0]
        rw [heq, integral_pow]
        simp
      rw [habs] at h1
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_nonneg hx, hnext]
      field_simp
    · -- x < 0: ∫_0^x = -∫_x^0
      have hx0 : x ≤ 0 := hx.le
      have h1 := key x 0 hx0
      rw [hFint] at h1
      have habs : ∫ t in x..(0 : ℝ), |t| ^ n = (-x) ^ (n + 1) / (n + 1) := by
        have : ∫ t in x..(0 : ℝ), |t| ^ n = ∫ t in x..(0 : ℝ), (-t) ^ n := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : t ≤ 0 := by
            rw [Set.uIcc_of_le hx0] at ht; exact ht.2
          simp [abs_of_nonpos ht0]
        rw [this]
        -- ∫_x^0 (-t)^n dt = ∫_0^{-x} u^n du
        have hsub := intervalIntegral.integral_comp_neg (fun u => u ^ n) (a := x) (b := 0)
        simp only [neg_zero] at hsub
        rw [hsub, integral_pow]
        ring
      rw [habs] at h1
      show |∫ t in (0 : ℝ)..x, _| ≤ _
      rw [intervalIntegral.integral_symm x 0, abs_neg]
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_neg hx, hnext]
      field_simp

/-- Picard differences: `f_{n+2} - f_{n+1} = V (f_{n+1} - f_n)`. -/
theorem picardIter_diff (n : ℕ) (x : ℝ) :
    picardIter (n + 2) x - picardIter (n + 1) x =
      volterra (fun t => picardIter (n + 1) t - picardIter n t) x := by
  show (1 + ∫ t in (0 : ℝ)..x, picardIter (n + 1) t) - (1 + ∫ t in (0 : ℝ)..x, picardIter n t) = _
  unfold volterra
  rw [intervalIntegral.integral_sub ((continuous_picardIter (n + 1)).intervalIntegrable _ _)
    ((continuous_picardIter n).intervalIntegrable _ _)]
  ring

/-- The first difference `f_1 - f_0 = x`. -/
theorem picardIter_diff_zero (x : ℝ) : picardIter 1 x - picardIter 0 x = x := by
  show (1 + ∫ t in (0 : ℝ)..x, (1 : ℝ)) - 1 = x
  simp

/-- **Factorial decay of Picard differences**: `|f_{n+1}(x) - f_n(x)| ≤ |x|^(n+1) / (n+1)!`. -/
theorem picardIter_diff_bound (n : ℕ) (x : ℝ) :
    |picardIter (n + 1) x - picardIter n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
    rw [picardIter_diff_zero]
    simp
  | succ n ih =>
    rw [picardIter_diff]
    unfold volterra
    -- same estimate as the induction step of volterra_iterate_bound, applied to d(t) = f_{n+1}-f_n
    let d : ℝ → ℝ := fun t => picardIter (n + 1) t - picardIter n t
    have hc : Continuous d := (continuous_picardIter (n + 1)).sub (continuous_picardIter n)
    let F : ℝ → ℝ := fun t => |t| ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hF : Continuous F := (continuous_abs.pow (n + 1)).div_const _
    have key : ∀ a b : ℝ, a ≤ b → |∫ t in a..b, d t| ≤ ∫ t in a..b, F t := by
      intro a b hab
      calc |∫ t in a..b, d t| ≤ ∫ t in a..b, |d t| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ t in a..b, F t := by
          apply intervalIntegral.integral_mono_on hab
          · exact hc.abs.intervalIntegrable _ _
          · exact hF.intervalIntegrable _ _
          · intro t _; exact ih t
    have hnext : ((n + 2).factorial : ℝ) = (n + 2) * ((n + 1).factorial : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    rcases le_or_gt 0 x with hx | hx
    · have h1 := key 0 x hx
      have habs : ∫ t in (0 : ℝ)..x, F t = x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        unfold F
        rw [intervalIntegral.integral_div]
        have : ∫ t in (0 : ℝ)..x, |t| ^ (n + 1) = x ^ (n + 2) / (n + 2) := by
          have heq : (∫ t in (0 : ℝ)..x, |t| ^ (n + 1)) = ∫ t in (0 : ℝ)..x, t ^ (n + 1) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le hx] at ht; exact ht.1
            simp [abs_of_nonneg ht0]
          rw [heq, integral_pow]
          simp
          ring
        rw [this, hnext]
        field_simp
      rw [habs] at h1
      rw [abs_of_nonneg hx]
      exact h1
    · have hx0 : x ≤ 0 := hx.le
      have h1 := key x 0 hx0
      have habs : ∫ t in x..(0 : ℝ), F t = (-x) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        unfold F
        rw [intervalIntegral.integral_div]
        have : ∫ t in x..(0 : ℝ), |t| ^ (n + 1) = (-x) ^ (n + 2) / (n + 2) := by
          have h2 : ∫ t in x..(0 : ℝ), |t| ^ (n + 1) = ∫ t in x..(0 : ℝ), (-t) ^ (n + 1) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have ht0 : t ≤ 0 := by rw [Set.uIcc_of_le hx0] at ht; exact ht.2
            simp [abs_of_nonpos ht0]
          rw [h2]
          have hsub := intervalIntegral.integral_comp_neg (fun u => u ^ (n + 1)) (a := x) (b := 0)
          simp only [neg_zero] at hsub
          rw [hsub, integral_pow]
          push_cast
          ring
        rw [this, hnext]
        field_simp
      rw [habs] at h1
      show |∫ t in (0 : ℝ)..x, _| ≤ _
      rw [intervalIntegral.integral_symm x 0, abs_neg]
      rw [abs_of_neg hx]
      exact h1


/-- `V (f_n - exp) = f_{n+1} - exp`, since `exp` is a fixed point of the Picard operator. -/
theorem picardIter_sub_exp (n : ℕ) (x : ℝ) :
    picardIter (n + 1) x - Real.exp x = volterra (fun t => picardIter n t - Real.exp t) x := by
  have hfix := congrFun picard_exp_fixed_point x
  unfold picard at hfix
  show (1 + ∫ t in (0 : ℝ)..x, picardIter n t) - Real.exp x = _
  unfold volterra
  rw [intervalIntegral.integral_sub ((continuous_picardIter n).intervalIntegrable _ _)
    (Real.continuous_exp.intervalIntegrable _ _)]
  linarith

/-- **Error bound for Picard iteration**: `|f_n(x) - exp x| ≤ M_x |x|^n / n!` whenever
`|1 - exp t| ≤ M_x`... stated with `M = max`-free hypothesis `|1 - exp t| ≤ M` on the segment.
Here we use the global bound on `[-R, R]` via `M`. -/
theorem picardIter_error_bound (R : ℝ) (hR : 0 ≤ R) (M : ℝ) (hM : ∀ t, |t| ≤ R → |1 - Real.exp t| ≤ M)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    |picardIter n x - Real.exp x| ≤ M * |x| ^ n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simpa [picardIter] using hM x hx
  | succ n ih =>
    rw [picardIter_sub_exp]
    unfold volterra
    let d : ℝ → ℝ := fun t => picardIter n t - Real.exp t
    have hc : Continuous d := (continuous_picardIter n).sub Real.continuous_exp
    let F : ℝ → ℝ := fun t => M * |t| ^ n / (n.factorial : ℝ)
    have hF : Continuous F := (continuous_const.mul (continuous_abs.pow n)).div_const _
    have hM0 : 0 ≤ M := by have := hM 0 (by simpa using hR); exact le_trans (abs_nonneg _) this
    have key : ∀ a b : ℝ, a ≤ b → (∀ t, a ≤ t → t ≤ b → |t| ≤ R) →
        |∫ t in a..b, d t| ≤ ∫ t in a..b, F t := by
      intro a b hab hseg
      calc |∫ t in a..b, d t| ≤ ∫ t in a..b, |d t| := intervalIntegral.abs_integral_le_integral_abs hab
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
        rw [heq, integral_pow]
        simp
      rw [habs] at h1
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_nonneg hx0, hnext]
      field_simp
    · have hxle : x ≤ 0 := hx0.le
      have h1 := key x 0 hxle (fun t ht1 ht2 => by
        rw [abs_of_neg hx0] at hx
        rw [abs_of_nonpos ht2]; linarith)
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
        rw [hsub, integral_pow]
        ring
      rw [habs] at h1
      show |∫ t in (0 : ℝ)..x, _| ≤ _
      rw [intervalIntegral.integral_symm x 0, abs_neg]
      refine h1.trans (le_of_eq ?_)
      rw [abs_of_neg hx0, hnext]
      field_simp

end OperatorMapStage6h
