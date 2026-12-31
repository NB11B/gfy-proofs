import Mathlib
import OperatorMapStage6
import OperatorMapStage6e
import OperatorMapStage6f

/-!
# Stage 6g: Unified Fractional-Growth Principle, Chained `exp(x)` on All `ℝ`, and `D/T` Bases `2^d 3^t`

Main theorems proved in this file (all with orbit-only denominator nonvanishing, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `tendsto_prod_one_add_mul_of_weights`:
   Unified fractional-growth principle: for any sequence of finite index sets `S : ℕ → Finset ℕ`
   and nonnegative weights `w : ℕ → ℕ → ℝ`, if `∑ j ∈ S m, w m j → c` and
   `max_{j ∈ S m} w m j → 0`, then for EVERY `x : ℝ`,
   `∏ j ∈ S m, (1 + x * w m j) → Real.exp (c * x)`.
   Corollaries:
   - `fractional_growth_compound_exp`: `(1 + x / m) ^ m → Real.exp x` for all `x : ℝ`.
   - `fractional_growth_block_rpow`: `∏_{j=m}^{r*m-1} (1 + x / (j + 1)) → Real.exp (x * Real.log r)`
     for all `r ≥ 1` and all `x : ℝ`.

2. `ln2_two_var_sum` & `chained_exp_all_real`:
   - Stage 1: The 2-variable `ℚ`-rational additive system
     `(s', k') = (s + 1 / ((2*k - 1) * (2*k)), k + 1)`, `(s_0, k_0) = (0, 1)`
     satisfies Catalan's identity `s_m = ∑_{j=m}^{2*m-1} 1 / (j + 1)` and converges to `Real.log 2`.
   - Stage 2 (integrated chained route on ALL of `ℝ`): For `x ≥ 0`, feeding `y = x / L`
     (`L = lim s_m = Real.log 2`) into `legendreStep` converges to `Real.exp x`; for `x < 0`,
     feeding `y = (-x) / L` into `legendreStep` and taking the reciprocal (equivalently running
     the reciprocal step) converges to `Real.exp x`.

3. `coupled2_mult_reaches_DT_ratio`:
   For any `d1, t1, d2, t2 : ℕ`, a single 2-variable `ℚ`-rational counter-driven multiplicative
   system converges to `((2 ^ d1 * 3 ^ t1) / (2 ^ d2 * 3 ^ t2)) ^ x` for every `x > -1`.
-/

namespace OperatorMapStage6g

open Filter Topology
open OperatorMapStage6 (iter2)
open OperatorMapStage6e (abs_log_one_add_sub_le tendsto_harmonic_block legendreStep coupled2_mult_reaches_rpow_two)
open OperatorMapStage6f (tendsto_harmonic_block_nat gaussFactor gauss_orbit_eq tendsto_prod_block_nat)

-- ============================================================================
-- 1. Unified Fractional-Growth Principle
-- ============================================================================

/-- **Stage 6g Theorem 1 (Unified Fractional-Growth Principle)**:
If `w m j ≥ 0` on `S m`, `∑ j ∈ S m, w m j → c`, and `max_{j ∈ S m} w m j → 0`,
then for EVERY `x : ℝ`, `∏ j ∈ S m, (1 + x * w m j) → Real.exp (c * x)`. -/
theorem tendsto_prod_one_add_mul_of_weights
    (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (c : ℝ)
    (hw_nonneg : ∀ m j, j ∈ S m → 0 ≤ w m j)
    (hsum : Tendsto (fun m => ∑ j ∈ S m, w m j) atTop (𝓝 c))
    (hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ j ∈ S m, w m j ≤ ε)
    (x : ℝ) :
    Tendsto (fun m => ∏ j ∈ S m, (1 + x * w m j)) atTop (𝓝 (Real.exp (c * x))) := by
  have hsmall : ∀ᶠ m in atTop, ∀ j ∈ S m, -1 / 2 ≤ x * w m j := by
    have hε : (0 : ℝ) < 1 / (2 * (|x| + 1)) := by positivity
    refine (hmax _ hε).mono fun m hm j hj => ?_
    have hw0 := hw_nonneg m j hj
    have hwle := hm j hj
    have h1 : |x * w m j| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hw0]
      have hmul : |x| * w m j ≤ |x| * (1 / (2 * (|x| + 1))) :=
        mul_le_mul_of_nonneg_left hwle (abs_nonneg x)
      have h2 : |x| * (1 / (2 * (|x| + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg x]
      exact le_trans hmul h2
    linarith [(abs_le.mp h1).1]
  have hlog_lim : Tendsto (fun m => ∑ j ∈ S m, Real.log (1 + x * w m j)) atTop (𝓝 (c * x)) := by
    have hmain : Tendsto (fun m => x * ∑ j ∈ S m, w m j) atTop (𝓝 (c * x)) := by
      simpa [mul_comm] using hsum.const_mul x
    have hdiff0 : Tendsto (fun m =>
        (∑ j ∈ S m, Real.log (1 + x * w m j)) - x * ∑ j ∈ S m, w m j) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Eventually ∑ w m j ≤ |c| + 1 and max w m j ≤ ε / (2 * (x^2 + 1) * (|c| + 1) + 1)
      have hsum_bdd : ∀ᶠ m in atTop, ∑ j ∈ S m, w m j ≤ |c| + 1 := by
        have h1 := hsum.eventually (Metric.ball_mem_nhds c one_pos)
        refine h1.mono fun m hm => ?_
        rw [Real.dist_eq] at hm
        linarith [(abs_lt.mp hm).2, le_abs_self c]
      let δ : ℝ := ε / (2 * (x ^ 2 + 1) * (|c| + 1) + 1)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hall := (hsmall.and (hsum_bdd.and (hmax δ hδ_pos)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hall
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨hsm, hsb, hmx⟩ := hN m hm
      rw [Real.dist_eq, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum_nonneg : 0 ≤ ∑ j ∈ S m, w m j := Finset.sum_nonneg fun j hj => hw_nonneg m j hj
      calc |∑ j ∈ S m, (Real.log (1 + x * w m j) - x * w m j)|
          ≤ ∑ j ∈ S m, |Real.log (1 + x * w m j) - x * w m j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ S m, 2 * (x * w m j) ^ 2 :=
            Finset.sum_le_sum fun j hj => abs_log_one_add_sub_le (x * w m j) (hsm j hj)
        _ ≤ ∑ j ∈ S m, (2 * x ^ 2 * δ) * w m j := by
            apply Finset.sum_le_sum; intro j hj
            have hw0 := hw_nonneg m j hj
            have hwδ := hmx j hj
            have hsq : w m j ^ 2 ≤ δ * w m j := by rw [sq]; exact mul_le_mul_of_nonneg_right hwδ hw0
            have hrew : 2 * (x * w m j) ^ 2 = 2 * x ^ 2 * w m j ^ 2 := by ring
            rw [hrew]
            calc 2 * x ^ 2 * w m j ^ 2 ≤ 2 * x ^ 2 * (δ * w m j) :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = (2 * x ^ 2 * δ) * w m j := by ring
        _ = (2 * x ^ 2 * δ) * ∑ j ∈ S m, w m j := by rw [← Finset.mul_sum]
        _ ≤ (2 * x ^ 2 * δ) * (|c| + 1) := mul_le_mul_of_nonneg_left hsb (by positivity)
        _ < ε := by
            dsimp [δ]
            have hden_pos : 0 < 2 * (x ^ 2 + 1) * (|c| + 1) + 1 := by positivity
            have hmul : 2 * x ^ 2 * (ε / (2 * (x ^ 2 + 1) * (|c| + 1) + 1)) * (|c| + 1) =
                ε * ((2 * x ^ 2 * (|c| + 1)) / (2 * (x ^ 2 + 1) * (|c| + 1) + 1)) := by ring
            rw [hmul]
            have hfrac : (2 * x ^ 2 * (|c| + 1)) / (2 * (x ^ 2 + 1) * (|c| + 1) + 1) < 1 := by
              rw [div_lt_one hden_pos]
              nlinarith [abs_nonneg c, sq_nonneg x]
            nlinarith
    have hcomb := hmain.add hdiff0
    rw [add_zero] at hcomb
    exact hcomb.congr fun m => by ring
  have hexp_lim : Tendsto (fun m => Real.exp (∑ j ∈ S m, Real.log (1 + x * w m j)))
      atTop (𝓝 (Real.exp (c * x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  refine hexp_lim.congr' ?_
  refine hsmall.mono fun m hm => ?_
  have hpos : ∀ j ∈ S m, 0 < 1 + x * w m j := fun j hj => by linarith [hm j hj]
  dsimp only; rw [← Real.log_prod fun j hj => (hpos j hj).ne', Real.exp_log (Finset.prod_pos hpos)]

/-- Instance 1 of the unified principle: `(1 + x / m) ^ m → Real.exp x` for every `x : ℝ`. -/
theorem fractional_growth_compound_exp (x : ℝ) :
    Tendsto (fun m : ℕ => (1 + x / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp x)) := by
  have hsum : Tendsto (fun m : ℕ => ∑ _j ∈ Finset.range m, (1 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  have hmax : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ _j ∈ Finset.range m, (1 : ℝ) / (m : ℝ) ≤ ε := by
    intro ε hε
    refine eventually_atTop.2 ⟨Nat.ceil (1 / ε) + 1, fun m hm _ _ => ?_⟩
    have h1 : 1 / ε < (m : ℝ) := by
      have ha := Nat.le_ceil (1 / ε)
      have hb : ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      push_cast at hb; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) h1
    rw [div_le_iff₀ hm_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have h := tendsto_prod_one_add_mul_of_weights Finset.range (fun m _ => (1 : ℝ) / (m : ℝ)) 1
    (fun m _ _ => by positivity) hsum hmax x
  rw [one_mul] at h
  refine h.congr fun m => ?_
  simp only [Finset.prod_const, Finset.card_range, mul_one_div]

/-- Instance 2 of the unified principle: `∏_{j=m}^{r*m-1} (1 + x / (j + 1)) → Real.exp (x * Real.log r)`
for every `r ≥ 1` and EVERY `x : ℝ` (including negative `x`). -/
theorem fractional_growth_block_rpow (r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.Ico m (r * m), (1 + x / ((j : ℝ) + 1)))
      atTop (𝓝 (Real.exp (Real.log (r : ℝ) * x))) := by
  have hmax : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ j ∈ Finset.Ico m (r * m), (1 : ℝ) / ((j : ℝ) + 1) ≤ ε := by
    intro ε hε
    refine eventually_atTop.2 ⟨Nat.ceil (1 / ε) + 1, fun m hm j hj => ?_⟩
    have hjm : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (Finset.mem_Ico.mp hj).1
    have h1 : 1 / ε < (j : ℝ) + 1 := by
      have ha := Nat.le_ceil (1 / ε)
      have hb : ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      push_cast at hb; linarith
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have h := tendsto_prod_one_add_mul_of_weights (fun m => Finset.Ico m (r * m))
    (fun _ j => (1 : ℝ) / ((j : ℝ) + 1)) (Real.log (r : ℝ))
    (fun _ _ _ => by positivity) (tendsto_harmonic_block_nat r hr) hmax x
  refine h.congr fun m => ?_
  apply Finset.prod_congr rfl; intro j _; ring

-- ============================================================================
-- 2. Integrated Chained Route for exp(x) on ALL of ℝ (including negative x)
-- ============================================================================

/-- Stage 1 of the chained route: the 2-variable `ℚ`-rational additive system
`(s', k') = (s + 1 / ((2*k - 1) * (2*k)), k + 1)`, `(s_0, k_0) = (0, 1)`. -/
noncomputable def ln2Step (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 + 1 / ((2 * s.2 - 1) * (2 * s.2)), s.2 + 1)

/-- Catalan's exact finite identity: the `m`-th iterate of `ln2Step` equals the
harmonic block sum `∑_{j=m}^{2m-1} 1 / (j + 1)`. -/
lemma ln2Step_orbit_eq (m : ℕ) :
    iter2 ln2Step m (0, 1) = (∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1), (m : ℝ) + 1) := by
  induction m with
  | zero => simp [iter2]
  | succ m ih =>
    simp only [iter2, ih, ln2Step]
    ext
    · dsimp only
      have hsplit1 : ∑ j ∈ Finset.Ico m (2 * m + 2), (1 : ℝ) / ((j : ℝ) + 1) =
          1 / ((m : ℝ) + 1) + ∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), (1 : ℝ) / ((j : ℝ) + 1) := by
        have hins : Finset.Ico m (2 * m + 2) = insert m (Finset.Ico (m + 1) (2 * m + 2)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
      have hsplit2 : ∑ j ∈ Finset.Ico m (2 * m + 2), (1 : ℝ) / ((j : ℝ) + 1) =
          (∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j : ℝ) + 1)) +
          (1 / (2 * (m : ℝ) + 1) + 1 / (2 * (m : ℝ) + 2)) := by
        have h1 : Finset.Ico m (2 * m + 2) = Finset.Ico m (2 * m + 1) ∪ {2 * m + 1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have h2 : Finset.Ico m (2 * m + 1) = Finset.Ico m (2 * m) ∪ {2 * m} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [h1, Finset.sum_union (by simp [Finset.disjoint_singleton_right]), Finset.sum_singleton,
            h2, Finset.sum_union (by simp [Finset.disjoint_singleton_right]), Finset.sum_singleton]
        push_cast; ring
      have hrat : 1 / ((2 * ((m : ℝ) + 1) - 1) * (2 * ((m : ℝ) + 1))) =
          1 / (2 * (m : ℝ) + 1) + 1 / (2 * (m : ℝ) + 2) - 1 / ((m : ℝ) + 1) := by
        have hd1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hd2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have hd3 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
        have hd4 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
        have hd5 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1, hd2, hd3, hd4, hd5]; ring
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      linarith
    · dsimp only; push_cast; ring

/-- Stage 1 converges to `Real.log 2` with nonzero denominators along every step. -/
theorem ln2_two_var_sum :
    (∀ k : ℕ, (2 * ((k : ℝ) + 1) - 1) * (2 * ((k : ℝ) + 1)) ≠ 0) ∧
    Tendsto (fun m : ℕ => (iter2 ln2Step m (0, 1)).1) atTop (𝓝 (Real.log 2)) := by
  constructor
  · intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact mul_ne_zero (by linarith) (by linarith)
  · exact tendsto_harmonic_block.congr fun m => by rw [ln2Step_orbit_eq m]

/-- **Stage 6g Theorem 2 (Integrated Chained Route for `Real.exp x` on ALL of `ℝ`)**:
Let `L := Real.log 2` be the limit of the 2-variable `ℚ`-rational sum `ln2Step`.
1. For `x ≥ 0`, feeding `y = x / L` into `legendreStep` (orbit-only pole-free) converges to `Real.exp x`.
2. For `x < 0`, feeding `y = (-x) / L` into `legendreStep` (orbit-only pole-free) and taking the
   reciprocal converges to `Real.exp x`. -/
theorem chained_exp_all_real (x : ℝ) :
    ∃ L : ℝ,
      Tendsto (fun m : ℕ => (iter2 ln2Step m (0, 1)).1) atTop (𝓝 L) ∧
      L ≠ 0 ∧
      (0 ≤ x →
        (∀ k : ℕ, 2 * (((k : ℝ) + 1) + x / L) * (2 * ((k : ℝ) + 1) - 1) ≠ 0) ∧
        Tendsto (fun m : ℕ => (iter2 (legendreStep (x / L)) m (1, 1)).1) atTop (𝓝 (Real.exp x))) ∧
      (x < 0 →
        (∀ k : ℕ, 2 * (((k : ℝ) + 1) + (-x) / L) * (2 * ((k : ℝ) + 1) - 1) ≠ 0) ∧
        Tendsto (fun m : ℕ => ((iter2 (legendreStep ((-x) / L)) m (1, 1)).1)⁻¹) atTop (𝓝 (Real.exp x))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2, ln2_two_var_sum.2, hlog2.ne', ?_, ?_⟩
  · intro hx0
    have hy : -1 < x / Real.log 2 := by
      have : 0 ≤ x / Real.log 2 := div_nonneg hx0 hlog2.le
      linarith
    obtain ⟨horb, hconv⟩ := coupled2_mult_reaches_rpow_two (x / Real.log 2) hy
    have hexp : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2.ne']
    exact ⟨horb, by rwa [hexp] at hconv⟩
  · intro hxlt
    have hy : -1 < (-x) / Real.log 2 := by
      have : 0 < (-x) / Real.log 2 := div_pos (neg_pos.mpr hxlt) hlog2
      linarith
    obtain ⟨horb, hconv⟩ := coupled2_mult_reaches_rpow_two ((-x) / Real.log 2) hy
    have hexp : (2 : ℝ) ^ ((-x) / Real.log 2) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2.ne']
    rw [hexp] at hconv
    have hinv := hconv.inv₀ (Real.exp_pos (-x)).ne'
    rw [← Real.exp_neg, neg_neg] at hinv
    exact ⟨horb, hinv⟩

-- ============================================================================
-- 3. D/T Bases: 2^d * 3^t and their ratios (2^d1 * 3^t1) / (2^d2 * 3^t2)
-- ============================================================================

/-- **Stage 6g Theorem 3 (D/T Bases & Ratios as Single 2-Variable `ℚ`-Rational Products)**:
For any `d1, t1, d2, t2 : ℕ`, the single 2-variable `ℚ`-rational counter-driven multiplicative
system with multiplier
`((gaussFactor 2 x b) ^ d1 * (gaussFactor 3 x b) ^ t1) / ((gaussFactor 2 x b) ^ d2 * (gaussFactor 3 x b) ^ t2)`
converges to `(((2 : ℝ) ^ d1 * (3 : ℝ) ^ t1) / ((2 : ℝ) ^ d2 * (3 : ℝ) ^ t2)) ^ x` for every `x > -1`. -/
theorem coupled2_mult_reaches_DT_ratio (d1 t1 d2 t2 : ℕ) (x : ℝ) (hx : -1 < x) :
    Tendsto (fun m : ℕ =>
      (iter2 (fun s : ℝ × ℝ =>
        (s.1 * (((gaussFactor 2 x s.2) ^ d1 * (gaussFactor 3 x s.2) ^ t1) /
                ((gaussFactor 2 x s.2) ^ d2 * (gaussFactor 3 x s.2) ^ t2)),
         s.2 + 1)) m (1, 1)).1)
      atTop (𝓝 ((((2 : ℝ) ^ d1 * (3 : ℝ) ^ t1) / ((2 : ℝ) ^ d2 * (3 : ℝ) ^ t2)) ^ x)) := by
  let P2 : ℕ → ℝ := fun m => ∏ j ∈ Finset.Ico m (2 * m), (1 + x / ((j : ℝ) + 1))
  let P3 : ℕ → ℝ := fun m => ∏ j ∈ Finset.Ico m (3 * m), (1 + x / ((j : ℝ) + 1))
  have horb : ∀ m : ℕ,
      iter2 (fun s : ℝ × ℝ =>
        (s.1 * (((gaussFactor 2 x s.2) ^ d1 * (gaussFactor 3 x s.2) ^ t1) /
                ((gaussFactor 2 x s.2) ^ d2 * (gaussFactor 3 x s.2) ^ t2)),
         s.2 + 1)) m (1, 1) =
      (((P2 m) ^ d1 * (P3 m) ^ t1) / ((P2 m) ^ d2 * (P3 m) ^ t2), (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp [iter2, P2, P3]
    | succ m ih =>
      simp only [iter2, ih]
      ext
      · dsimp only
        have h2 := congr_arg Prod.fst (gauss_orbit_eq 2 (by omega) x hx (m + 1))
        have h3 := congr_arg Prod.fst (gauss_orbit_eq 3 (by omega) x hx (m + 1))
        simp only [iter2, gauss_orbit_eq 2 (by omega) x hx m, gauss_orbit_eq 3 (by omega) x hx m] at h2 h3
        change (((P2 m) ^ d1 * (P3 m) ^ t1) / ((P2 m) ^ d2 * (P3 m) ^ t2)) *
          (((gaussFactor 2 x ((m : ℝ) + 1)) ^ d1 * (gaussFactor 3 x ((m : ℝ) + 1)) ^ t1) /
           ((gaussFactor 2 x ((m : ℝ) + 1)) ^ d2 * (gaussFactor 3 x ((m : ℝ) + 1)) ^ t2)) =
          ((P2 (m + 1)) ^ d1 * (P3 (m + 1)) ^ t1) / ((P2 (m + 1)) ^ d2 * (P3 (m + 1)) ^ t2)
        have h2' : P2 (m + 1) = P2 m * gaussFactor 2 x ((m : ℝ) + 1) := h2.symm
        have h3' : P3 (m + 1) = P3 m * gaussFactor 3 x ((m : ℝ) + 1) := h3.symm
        rw [h2', h3', mul_pow, mul_pow, mul_pow, mul_pow]; ring
      · dsimp only; push_cast; ring
  have hP2 : Tendsto P2 atTop (𝓝 ((2 : ℝ) ^ x)) := by
    simpa [P2] using tendsto_prod_block_nat 2 (by omega) x hx
  have hP3 : Tendsto P3 atTop (𝓝 ((3 : ℝ) ^ x)) := by
    simpa [P3] using tendsto_prod_block_nat 3 (by omega) x hx
  have hnum : Tendsto (fun m => (P2 m) ^ d1 * (P3 m) ^ t1) atTop
      (𝓝 (((2 : ℝ) ^ x) ^ d1 * ((3 : ℝ) ^ x) ^ t1)) := (hP2.pow d1).mul (hP3.pow t1)
  have hden : Tendsto (fun m => (P2 m) ^ d2 * (P3 m) ^ t2) atTop
      (𝓝 (((2 : ℝ) ^ x) ^ d2 * ((3 : ℝ) ^ x) ^ t2)) := (hP2.pow d2).mul (hP3.pow t2)
  have hden_ne : ((2 : ℝ) ^ x) ^ d2 * ((3 : ℝ) ^ x) ^ t2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero d2 (Real.rpow_pos_of_pos (by norm_num) x).ne')
      (pow_ne_zero t2 (Real.rpow_pos_of_pos (by norm_num) x).ne')
  have hlim := hnum.div hden hden_ne
  have htarget : (((2 : ℝ) ^ x) ^ d1 * ((3 : ℝ) ^ x) ^ t1) / (((2 : ℝ) ^ x) ^ d2 * ((3 : ℝ) ^ x) ^ t2) =
      (((2 : ℝ) ^ d1 * (3 : ℝ) ^ t1) / ((2 : ℝ) ^ d2 * (3 : ℝ) ^ t2)) ^ x := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d1 := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ t1 := by positivity
    have h2pos' : (0 : ℝ) < (2 : ℝ) ^ d2 := by positivity
    have h3pos' : (0 : ℝ) < (3 : ℝ) ^ t2 := by positivity
    rw [Real.div_rpow (mul_pos h2pos h3pos).le (mul_pos h2pos' h3pos').le,
        Real.mul_rpow h2pos.le h3pos.le, Real.mul_rpow h2pos'.le h3pos'.le]
    have hpow : ∀ (a : ℝ) (n : ℕ), 0 < a → (a ^ n) ^ x = (a ^ x) ^ n := fun a n ha => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm, Real.rpow_mul ha.le, Real.rpow_natCast]
    rw [hpow 2 d1 (by norm_num), hpow 3 t1 (by norm_num), hpow 2 d2 (by norm_num), hpow 3 t2 (by norm_num)]
  rw [htarget] at hlim
  exact hlim.congr fun m => by rw [horb m]; rfl

end OperatorMapStage6g
