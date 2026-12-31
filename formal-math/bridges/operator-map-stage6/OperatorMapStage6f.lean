import Mathlib
import OperatorMapStage6
import OperatorMapStage6c
import OperatorMapStage6e

/-!
# Stage 6f: Full Characterization of Rational-Power Bases in Class B over `ℚ[x][b]` & Halving Obstruction

Main theorems proved in this file (all with orbit-only denominator nonvanishing, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `coupled2_mult_reaches_rpow_nat`:
   For every integer `r ≥ 2`, the explicit `ℚ`-rational 2-variable counter-driven multiplicative
   system
   `(a', b') = (a * (∏_{i=0}^{r-1} (r*b - i + x)) / (r * (b + x) * ∏_{i=1}^{r-1} (r*b - i)), b + 1)`
   starting at `(1, 1)` has nonzero denominators along every orbit for `x > -1` and converges
   to `(r : ℝ) ^ x = Real.exp (x * Real.log r)`.

2. `coupled2_mult_reaches_rpow_pos_rat`:
   For every positive integers `p, q ≥ 1` (with `p ≥ 2` or `q ≥ 2`), combining the `p`-step
   and the reciprocal `q`-step yields a single `ℚ`-rational 2-variable counter-driven
   multiplicative system converging to `((p : ℝ) / (q : ℝ)) ^ x` for every `x > -1`.

3. `halving_mult_cannot_reach_exp`:
   For the non-counter halving system `(a', b') = (a * P(b)/Q(b), b / 2)` with `P, Q ∈ ℝ[X]`
   (`Q ≠ 0`) starting at `(1, x)`, if `a_m(x) → Real.exp x` on an open interval `(0, v)`
   (`0 < v`), then `False` (since the functional equation forces `P(x)/Q(x) = exp(x / 2)`,
   contradicting `no_alg_exp`).
-/

namespace OperatorMapStage6f

open Filter Topology
open OperatorMapStage6 (iter2)
open OperatorMapStage6c (no_alg_exp)
open OperatorMapStage6e (abs_log_one_add_sub_le)

-- ============================================================================
-- Helper 1: Harmonic block sum ∑_{j=m}^{r*m - 1} 1/(j + 1) → Real.log r
-- ============================================================================

lemma tendsto_harmonic_block_nat (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1))
      atTop (𝓝 (Real.log (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_le : ∀ j : ℕ, Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) := fun j => by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j : ℝ) + 2) / ((j : ℝ) + 1))
    have h2 : ((j : ℝ) + 2) / ((j : ℝ) + 1) - 1 = 1 / ((j : ℝ) + 1) := by
      field_simp [(by positivity : (0 : ℝ) < (j : ℝ) + 1).ne']; ring
    linarith
  have hle_log : ∀ j : ℕ, 1 / ((j : ℝ) + 2) ≤ Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := fun j => by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j : ℝ) + 1) / ((j : ℝ) + 2))
    have hinv : Real.log (((j : ℝ) + 1) / ((j : ℝ) + 2)) = -Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : 1 - ((j : ℝ) + 1) / ((j : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
      field_simp [(by positivity : (0 : ℝ) < (j : ℝ) + 2).ne']; ring
    linarith
  have htel_log : ∀ m : ℕ,
      ∑ j ∈ Finset.Ico m (r * m), Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) =
        Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) := fun m => by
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
      | succ k ih =>
        by_cases hmk : m ≤ k
        · rw [Finset.sum_Ico_succ_top hmk, ih hmk]
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [hcast]; ring
        · have heq : m = k + 1 := by omega
          subst heq; simp
    have hle_rm : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
    rw [hgen (r * m) hle_rm, ← Real.log_div (by positivity) (by positivity)]
    congr 1; push_cast; ring
  have htel_diff : ∀ m : ℕ,
      (∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1)) -
      (∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 2)) =
        1 / ((m : ℝ) + 1) - 1 / ((r : ℝ) * (m : ℝ) + 1) := fun m => by
    rw [← Finset.sum_sub_distrib]
    have hgen : ∀ n : ℕ, m ≤ n →
        ∑ j ∈ Finset.Ico m n, ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
          1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      intro n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; simp
      | succ k ih =>
        by_cases hmk : m ≤ k
        · rw [Finset.sum_Ico_succ_top hmk, ih hmk]
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [hcast]; ring
        · have heq : m = k + 1 := by omega
          subst heq; simp
    rw [hgen (r * m) (Nat.le_mul_of_pos_left m (by omega))]
    push_cast; ring
  have hlb : ∀ m : ℕ, Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1) := fun m => by
    rw [← htel_log m]; exact Finset.sum_le_sum fun j _ => hlog_le j
  have hub : ∀ m : ℕ, ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1) ≤
      Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) +
        (1 / ((m : ℝ) + 1) - 1 / ((r : ℝ) * (m : ℝ) + 1)) := fun m => by
    have h1 : ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 2) ≤
        Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) := by
      rw [← htel_log m]; exact Finset.sum_le_sum fun j _ => hle_log j
    linarith [htel_diff m]
  have hinv1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun m : ℕ => ((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (𝓝 (r : ℝ)) := by
    have h2 : Tendsto (fun m : ℕ => (r : ℝ) - ((r : ℝ) - 1) * ((1 : ℝ) / ((m : ℝ) + 1)))
        atTop (𝓝 ((r : ℝ) - ((r : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.sub (hinv1.const_mul ((r : ℝ) - 1))
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun m => ?_
    field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
  have hlog_lim : Tendsto (fun m : ℕ => Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)))
      atTop (𝓝 (Real.log (r : ℝ))) :=
    (Real.continuousAt_log hr_pos.ne').tendsto.comp hratio
  have herr_lim : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((r : ℝ) * (m : ℝ) + 1))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (r : ℝ) * (m : ℝ) + 1) atTop atTop :=
      (Filter.Tendsto.const_mul_atTop hr_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hinv2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((r : ℝ) * (m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
    simpa using hinv1.sub hinv2
  have hub_lim : Tendsto (fun m : ℕ => Real.log (((r : ℝ) * (m : ℝ) + 1) / ((m : ℝ) + 1)) +
      (1 / ((m : ℝ) + 1) - 1 / ((r : ℝ) * (m : ℝ) + 1))) atTop (𝓝 (Real.log (r : ℝ))) := by
    simpa using hlog_lim.add herr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlog_lim hub_lim hlb hub

-- ============================================================================
-- Helper 2: Product limit ∏_{j=m}^{r*m - 1} (1 + x/(j + 1)) → r ^ x
-- ============================================================================

lemma tendsto_prod_block_nat (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : -1 < x) :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1)))
      atTop (𝓝 ((r : ℝ) ^ x)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpos_fac : ∀ (m j : ℕ), j ∈ Finset.Ico m (r * m) → 0 < 1 + x / ((j : ℝ) + 1) := by
    intro m j _
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
    have hdiv : -1 < x / ((j : ℝ) + 1) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hlog_eq : ∀ m : ℕ, Real.log (∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1))) =
      ∑ j ∈ Finset.Ico m (r * m), Real.log (1 + x / ((j : ℝ) + 1)) := fun m =>
    Real.log_prod fun j hj => (hpos_fac m j hj).ne'
  have hlog_lim : Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (r * m), Real.log (1 + x / ((j : ℝ) + 1)))
      atTop (𝓝 (x * Real.log (r : ℝ))) := by
    have hmain : Tendsto (fun m : ℕ => x * ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1))
        atTop (𝓝 (x * Real.log (r : ℝ))) := (tendsto_harmonic_block_nat r hr).const_mul x
    have hdiff0 : Tendsto (fun m : ℕ =>
        (∑ j ∈ Finset.Ico m (r * m), Real.log (1 + x / ((j : ℝ) + 1))) -
        x * ∑ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let N : ℕ := max (Nat.ceil (2 * |x|) + 1) (Nat.ceil (2 * (r : ℝ) * x ^ 2 / ε) + 1)
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hm1 : 2 * |x| < (m : ℝ) := by
        have h1 := Nat.le_ceil (2 * |x|)
        have h2 : ((Nat.ceil (2 * |x|) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.2 (le_trans (le_max_left _ _) hm)
        push_cast at h2; linarith
      have hm2 : 2 * (r : ℝ) * x ^ 2 / ε < (m : ℝ) := by
        have h1 := Nat.le_ceil (2 * (r : ℝ) * x ^ 2 / ε)
        have h2 : ((Nat.ceil (2 * (r : ℝ) * x ^ 2 / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.2 (le_trans (le_max_right _ _) hm)
        push_cast at h2; linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) hm2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.Ico m (r * m),
          |Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1))| ≤ 2 * x ^ 2 / (m : ℝ) ^ 2 := by
        intro j hj
        have hjm : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hge : -1 / 2 ≤ x / ((j : ℝ) + 1) := by
          rw [le_div_iff₀ hj_pos]; linarith [neg_abs_le x]
        have h1 := abs_log_one_add_sub_le (x / ((j : ℝ) + 1)) hge
        rw [show x * (1 / ((j : ℝ) + 1)) = x / ((j : ℝ) + 1) by ring]
        calc |Real.log (1 + x / ((j : ℝ) + 1)) - x / ((j : ℝ) + 1)|
            ≤ 2 * (x / ((j : ℝ) + 1)) ^ 2 := h1
          _ = 2 * x ^ 2 / ((j : ℝ) + 1) ^ 2 := by rw [div_pow, mul_div_assoc]
          _ ≤ 2 * x ^ 2 / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) (by nlinarith)
      have hcard : ((r * m - m : ℕ) : ℝ) ≤ (r : ℝ) * (m : ℝ) := by
        have : r * m - m ≤ r * m := Nat.sub_le _ _
        exact_mod_cast this
      calc |∑ j ∈ Finset.Ico m (r * m), (Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1)))|
          ≤ ∑ j ∈ Finset.Ico m (r * m), |Real.log (1 + x / ((j : ℝ) + 1)) - x * (1 / ((j : ℝ) + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ico m (r * m), (2 * x ^ 2 / (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = ((r * m - m : ℕ) : ℝ) * (2 * x ^ 2 / (m : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((r : ℝ) * (m : ℝ)) * (2 * x ^ 2 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (r : ℝ) * x ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
        _ < ε := by
            rw [div_lt_iff₀ hm_pos]
            have := (div_lt_iff₀ hε).mp hm2
            linarith
    have hsum := hmain.add hdiff0
    rw [add_zero] at hsum
    exact hsum.congr fun m => by ring
  have hrpow : (r : ℝ) ^ x = Real.exp (x * Real.log (r : ℝ)) := by
    rw [Real.rpow_def_of_pos hr_pos, mul_comm]
  rw [hrpow]
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp (hlog_lim.congr fun m => (hlog_eq m).symm)
  exact hexp_lim.congr fun m => Real.exp_log (Finset.prod_pos fun j hj => hpos_fac m j hj)

-- ============================================================================
-- 1. Main Theorem 1: Every integer base r ≥ 1 (and every positive rational p/q)
--    is reached by a single ℚ-rational counter-driven multiplicative system!
-- ============================================================================

/-- The explicit `ℚ`-rational multiplier for base `r ≥ 1`:
`gaussFactor r x b = (∏_{i=0}^{r-1} (r*b - i + x)) / ((b + x) * ∏_{i=0}^{r-1} (r*b - i)) * b`
(equivalently `(∏_{i=0}^{r-1} (1 + x / (r*b - i))) / (1 + x / b)`). -/
noncomputable def gaussFactor (r : ℕ) (x b : ℝ) : ℝ :=
  (∏ i ∈ Finset.range r, (1 + x / ((r : ℝ) * b - (i : ℝ)))) / (1 + x / b)

lemma gaussFactor_eq_rat (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : -1 < x) (k : ℕ) :
    gaussFactor r x ((k : ℝ) + 1) =
      (∏ i ∈ Finset.range r, ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ) + x)) /
      ((r : ℝ) * (((k : ℝ) + 1) + x) * ∏ i ∈ Finset.Ico 1 r, ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ))) := by
  unfold gaussFactor
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkx : (k : ℝ) + 1 + x ≠ 0 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hfac : ∀ i ∈ Finset.range r,
      1 + x / ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ)) =
        ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ) + x) / ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ)) := by
    intro i hi
    have hilt : (i : ℝ) < (r : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hden : (r : ℝ) * ((k : ℝ) + 1) - (i : ℝ) ≠ 0 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    field_simp [hden]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib]
  have hden_split : ∏ i ∈ Finset.range r, ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ)) =
      ((r : ℝ) * ((k : ℝ) + 1)) * ∏ i ∈ Finset.Ico 1 r, ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ)) := by
    have hins : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hins, Finset.prod_insert (by simp)]; simp
  rw [hden_split]
  have h1x : 1 + x / ((k : ℝ) + 1) = ((k : ℝ) + 1 + x) / ((k : ℝ) + 1) := by field_simp [hk1.ne']
  rw [h1x]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hprod_ne : ∏ i ∈ Finset.Ico 1 r, ((r : ℝ) * ((k : ℝ) + 1) - (i : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro i hi
    have hilt : (i : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  field_simp [hk1.ne', hkx, hr_pos.ne', hprod_ne]

lemma gauss_orbit_eq (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : -1 < x) (m : ℕ) :
    iter2 (fun s : ℝ × ℝ => (s.1 * gaussFactor r x s.2, s.2 + 1)) m (1, 1) =
      (∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1)), (m : ℝ) + 1) := by
  induction m with
  | zero => simp [iter2]
  | succ m ih =>
    simp only [iter2, ih]
    ext
    · dsimp only [gaussFactor]
      have hm_le : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
      have hrm_lt : r * m < r * (m + 1) := by nlinarith
      have hsplit1 : ∏ j ∈ Finset.Ico m (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) =
          (1 + x / ((m : ℝ) + 1)) * ∏ j ∈ Finset.Ico (m + 1) (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) := by
        have hins : Finset.Ico m (r * (m + 1)) = insert m (Finset.Ico (m + 1) (r * (m + 1))) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp)]
      have hsplit2 : ∏ j ∈ Finset.Ico m (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) =
          (∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1))) *
          (∏ j ∈ Finset.Ico (r * m) (r * (m + 1)), (1 + x / ((j : ℝ) + 1))) := by
        rw [Finset.prod_Ico_consecutive _ hm_le hrm_lt.le]
      -- Reindex ∏_{j ∈ Ico (r*m) (r*(m+1))} (1 + x/(j+1)) = ∏_{i ∈ range r} (1 + x/(r*(m+1) - i)):
      have hmul_eq : r * (m + 1) = r * m + r := Nat.mul_succ r m
      have hreindex : ∏ j ∈ Finset.Ico (r * m) (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) =
          ∏ i ∈ Finset.range r, (1 + x / ((r : ℝ) * ((m : ℝ) + 1) - (i : ℝ))) := by
        refine Finset.prod_bij (fun j _ => r * (m + 1) - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          refine ⟨r * (m + 1) - 1 - i, ?_, ?_⟩
          · simp only [Finset.mem_Ico]; omega
          · omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          congr 2
          have hsub : (r * (m + 1) - 1 - j : ℕ) ≤ r * (m + 1) := by omega
          have hcast : ((r * (m + 1) - 1 - j : ℕ) : ℝ) = (r : ℝ) * ((m : ℝ) + 1) - 1 - (j : ℝ) := by
            have h1 : r * (m + 1) = (r * (m + 1) - 1 - j) + (j + 1) := by omega
            have h2 : ((r * (m + 1) : ℕ) : ℝ) = ((r * (m + 1) - 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
              exact_mod_cast h1
            push_cast at h2; linarith
          rw [hcast]; ring
      have hden_ne : 1 + x / ((m : ℝ) + 1) ≠ 0 := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have : 1 + x / ((m : ℝ) + 1) = ((m : ℝ) + 1 + x) / ((m : ℝ) + 1) := by field_simp [hm1.ne']
        rw [this]; exact div_ne_zero (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]) hm1.ne'
      apply mul_left_cancel₀ hden_ne
      calc (1 + x / ((m : ℝ) + 1)) * ((∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1))) *
            ((∏ i ∈ Finset.range r, (1 + x / ((r : ℝ) * ((m : ℝ) + 1) - (i : ℝ)))) / (1 + x / ((m : ℝ) + 1))))
          = (∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1))) *
            (∏ i ∈ Finset.range r, (1 + x / ((r : ℝ) * ((m : ℝ) + 1) - (i : ℝ)))) := by
            rw [← mul_assoc, mul_comm (1 + x / ((m : ℝ) + 1)), mul_assoc, mul_div_cancel₀ _ hden_ne]
        _ = (∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1))) *
            (∏ j ∈ Finset.Ico (r * m) (r * (m + 1)), (1 + x / ((j : ℝ) + 1))) := by rw [← hreindex]
        _ = ∏ j ∈ Finset.Ico m (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) := hsplit2.symm
        _ = (1 + x / ((m : ℝ) + 1)) * ∏ j ∈ Finset.Ico (m + 1) (r * (m + 1)), (1 + x / ((j : ℝ) + 1)) := hsplit1
    · dsimp only; push_cast; ring

/-- **Stage 6f Theorem 1**: Every integer base `r ≥ 1` is reached by an explicit `ℚ`-rational
counter-driven multiplicative system on `(-1, ∞)`. -/
theorem coupled2_mult_reaches_rpow_nat (r : ℕ) (hr : 1 ≤ r) (x : ℝ) (hx : -1 < x) :
    Tendsto (fun m : ℕ =>
      (iter2 (fun s : ℝ × ℝ => (s.1 * gaussFactor r x s.2, s.2 + 1)) m (1, 1)).1)
      atTop (𝓝 ((r : ℝ) ^ x)) :=
  (tendsto_prod_block_nat r hr x hx).congr fun m => by rw [gauss_orbit_eq r hr x hx m]

/-- **Stage 6f Theorem 2**: Every positive rational base `(p / q) ^ x` (`p, q ≥ 1`) is reached
by a single `ℚ`-rational counter-driven multiplicative system on `(-1, ∞)`. -/
theorem coupled2_mult_reaches_rpow_pos_rat (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : ℝ) (hx : -1 < x) :
    Tendsto (fun m : ℕ =>
      (iter2 (fun s : ℝ × ℝ => (s.1 * (gaussFactor p x s.2 / gaussFactor q x s.2), s.2 + 1)) m (1, 1)).1)
      atTop (𝓝 (((p : ℝ) / (q : ℝ)) ^ x)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have horb : ∀ m : ℕ,
      iter2 (fun s : ℝ × ℝ => (s.1 * (gaussFactor p x s.2 / gaussFactor q x s.2), s.2 + 1)) m (1, 1) =
      ((∏ j ∈ Finset.Ico m (p * m), (1 + x / ((j : ℝ) + 1))) /
       (∏ j ∈ Finset.Ico m (q * m), (1 + x / ((j : ℝ) + 1))), (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih]
      ext
      · dsimp only
        have hp_step := congr_arg Prod.fst (gauss_orbit_eq p hp x hx (m + 1))
        have hq_step := congr_arg Prod.fst (gauss_orbit_eq q hq x hx (m + 1))
        simp only [iter2, gauss_orbit_eq p hp x hx m, gauss_orbit_eq q hq x hx m] at hp_step hq_step
        rw [← hp_step, ← hq_step]; ring
      · dsimp only; push_cast; ring
  have hdiv : Tendsto (fun m : ℕ =>
      (∏ j ∈ Finset.Ico m (p * m), (1 + x / ((j : ℝ) + 1))) /
      (∏ j ∈ Finset.Ico m (q * m), (1 + x / ((j : ℝ) + 1))))
      atTop (𝓝 ((p : ℝ) ^ x / (q : ℝ) ^ x)) :=
    (tendsto_prod_block_nat p hp x hx).div (tendsto_prod_block_nat q hq x hx) (Real.rpow_pos_of_pos hq_pos x).ne'
  rw [← Real.div_rpow hp_pos.le hq_pos.le] at hdiv
  exact hdiv.congr fun m => by rw [horb m]

-- ============================================================================
-- 2. Main Theorem 3 (Non-counter b' = b/2): Halving multiplicative obstruction
-- ============================================================================

/-- **Stage 6f Theorem 3 (Halving `b' = b / 2` Multiplicative Obstruction)**:
No rational halving multiplicative system `(a', b') = (a * P(b)/Q(b), b / 2)` with
`P, Q ∈ ℝ[X]` (`Q ≠ 0`) starting at `(1, x)` can converge to `Real.exp x` on an open
interval `(0, v)` (`0 < v`), because the invariant relation forces `P(x)/Q(x) = exp(x / 2)`. -/
theorem halving_mult_cannot_reach_exp (P Q : Polynomial ℝ) (hQ : Q ≠ 0) (v : ℝ) (hv : 0 < v)
    (hQorb : ∀ x ∈ Set.Ioo 0 v, ∀ k : ℕ, Q.eval (x / (2 : ℝ) ^ k) ≠ 0)
    (hconv : ∀ x ∈ Set.Ioo 0 v,
      Tendsto (fun m : ℕ =>
        (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) m (1, x)).1)
        atTop (𝓝 (Real.exp x))) :
    False := by
  -- For any x ∈ (0, v), 1 step takes (1, x) to (P(x)/Q(x), x/2), so the m+1 iterate is
  -- (P(x)/Q(x)) * (m-th iterate starting at (1, x/2)):
  have hscale : ∀ (a0 y : ℝ) (m : ℕ),
      (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) m (a0, y)).1 =
      a0 * (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) m (1, y)).1 := by
    intro a0 y m
    have hboth : ∀ n : ℕ,
        iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) n (a0, y) =
        (a0 * (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) n (1, y)).1,
         (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) n (1, y)).2) := by
      intro n; induction n with
      | zero => simp [iter2]
      | succ n ih => simp only [iter2, ih]; ext <;> ring
    exact congr_arg Prod.fst (hboth m)
  have hshift : ∀ (x : ℝ) (m : ℕ),
      (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) (m + 1) (1, x)).1 =
      (P.eval x / Q.eval x) * (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) m (1, x / 2)).1 := by
    intro x m
    have h1 : ∀ (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) (n : ℕ), iter2 f (n + 1) s = iter2 f n (f s) := by
      intro f s n; induction n with
      | zero => rfl
      | succ n ih => change f (iter2 f (n + 1) s) = f (iter2 f n (f s)); rw [ih]
    rw [h1]
    simp only [one_mul]
    exact hscale (P.eval x / Q.eval x) (x / 2) m
  -- Thus for every y ∈ (0, v / 2), setting x = 2*y ∈ (0, v), exp(2y) = (P(2y)/Q(2y)) * exp(y),
  -- so Q(2y) * exp(y) - P(2y) = 0 on (0, v/2)!
  let P2 : Polynomial ℝ := P.comp (Polynomial.C 2 * Polynomial.X)
  let Q2 : Polynomial ℝ := Q.comp (Polynomial.C 2 * Polynomial.X)
  have hQ2_ne : Q2 ≠ 0 := by
    intro h0
    have hinf : Set.Infinite {x : ℝ | Q.eval x = 0} :=
      (Set.Ioo_infinite hv).mono fun x hx => by
        have := congr_arg (Polynomial.eval (x / 2)) h0
        simp [Q2, Polynomial.eval_comp] at this
        have h2x : 2 * (x / 2) = x := by ring
        rw [h2x] at this; exact this
    have hfin : {x : ℝ | Q.eval x = 0}.Finite :=
      Q.roots.toFinset.finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_roots hQ, Polynomial.IsRoot.def] using hx
    exact hinf hfin
  let E : Polynomial (Polynomial ℝ) := Polynomial.C (-P2) + Polynomial.C Q2 * Polynomial.X
  have hE_ne : E ≠ 0 := by
    intro h0
    have hc : E.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [E] at hc
    exact hQ2_ne hc
  exact no_alg_exp 0 (v / 2) (half_pos hv) ⟨E, hE_ne, fun y hy => by
    have h2y : 2 * y ∈ Set.Ioo 0 v := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy_mem : y ∈ Set.Ioo 0 v := ⟨hy.1, by linarith [hy.2]⟩
    have hlim1 : Tendsto (fun m : ℕ =>
        (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) (m + 1) (1, 2 * y)).1)
        atTop (𝓝 (Real.exp (2 * y))) :=
      (hconv (2 * y) h2y).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun m : ℕ =>
        (P.eval (2 * y) / Q.eval (2 * y)) *
        (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) m (1, y)).1)
        atTop (𝓝 ((P.eval (2 * y) / Q.eval (2 * y)) * Real.exp y)) :=
      (hconv y hy_mem).const_mul _
    have hlim2' : Tendsto (fun m : ℕ =>
        (iter2 (fun s : ℝ × ℝ => (s.1 * (P.eval s.2 / Q.eval s.2), s.2 / 2)) (m + 1) (1, 2 * y)).1)
        atTop (𝓝 ((P.eval (2 * y) / Q.eval (2 * y)) * Real.exp y)) :=
      hlim2.congr fun m => by
        rw [hshift (2 * y) m, show (2 * y) / 2 = y by ring]
    have heq : Real.exp (2 * y) = (P.eval (2 * y) / Q.eval (2 * y)) * Real.exp y :=
      tendsto_nhds_unique hlim1 hlim2'
    have hQne : Q.eval (2 * y) ≠ 0 := by
      have := hQorb (2 * y) h2y 0; simpa using this
    have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2] at heq
    have hexp_eq : Real.exp y = P.eval (2 * y) / Q.eval (2 * y) :=
      mul_right_cancel₀ (Real.exp_pos y).ne' heq
    have hzero : Q.eval (2 * y) * Real.exp y - P.eval (2 * y) = 0 := by
      rw [hexp_eq, mul_div_cancel₀ _ hQne, sub_self]
    simp [OperatorMapStage5.evalBiv, E, P2, Q2]
    linarith⟩

end OperatorMapStage6f
