import OperatorMapStage5
import OperatorMapStage4

/-!
# Stage 6 — Reach of Coupled Arithmetic Iteration (m-Variable Hierarchy & Inverse Trig)

All constructions in this file are **supplied** (explicitly constructed and proved in Lean,
not produced by blind enumeration).

Contents:
1. Priority 1 — Inverse trig from pure arithmetic with exact domain match:
   - `arctan` on all `ℝ` via an autonomous 3-variable coupled rational system (Euler's series, m = 3).
   - `arcsin` on `[-1, 1]` via strict composition `2 * arctan(x / (1 + sqrt(1 - x^2)))`.
   - `arccos` on `[-1, 1]` via strict composition `arcsin(1) - arcsin(x)` (and `2 * arctan(1) - arcsin(x)`).
2. Priority 2 — Smallest m across operator families:
   - `hypot` at m = 1 on all `ℝ × ℝ` (completing m = 1 sufficiency for all algebraic catalog operators).
   - Impossibility of m = 1 for `arctan`, `arcsin`, `arccos` (reducing to `complex_exp_transcendental_on_Ioo`).
   - m = 2 obstructions:
     (a) Convergent 2-variable rational systems satisfy bivariate fixed-point equations; whenever
         elimination yields a nonzero polynomial in `(x, a)`, the limit is algebraic.
     (b) Counter-driven 2-variable systems `(a', b') = (P(a, b, x) / Q(a, b, x), b + 1)` whose
         leading `b`-coefficient does not satisfy `P_d = Y * Q_d` force algebraic limits.
   - m = 2 transcendental witness:
     The autonomous 2-variable rational system `(a', b') = (a * (1 - x^2 / b^2), b + 1)` from `(1, 1)`
     converges on all `ℝ` to `eulerProdLimit x`, which vanishes at every positive integer `n ≥ 1`,
     is continuous at every `n ≥ 1`, and is nonzero at every half-integer `n + 1/2`, hence is
     **not algebraic** on `ℝ`. Thus m = 2 strictly escapes the m = 1 algebraic barrier.

Zero sorry, zero native_decide, standard Lean axioms only.
-/

namespace OperatorMapStage6

open Filter Topology Real BigOperators Polynomial OperatorMapStage5

-- ============================================================================
-- Helper: Autonomous 3-variable and 2-variable coupled iterations
-- ============================================================================

/-- Autonomous 3-variable coupled iteration `s' = step s` with no external counter. -/
def iter3 (step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | 0, s => s
  | m + 1, s => step (iter3 step m s)

/-- Autonomous 2-variable coupled iteration `s' = step s` with no external counter. -/
def iter2 (step : ℝ × ℝ → ℝ × ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, s => s
  | m + 1, s => step (iter2 step m s)

-- ============================================================================
-- 1. Priority 1: Inverse Trig from Pure Arithmetic (Exact Domain Match)
-- ============================================================================

/-- Euler series coefficient `c_j = 4^j (j!)^2 / (2j + 1)!`. -/
noncomputable def eulerCoeff (j : ℕ) : ℝ :=
  (4 : ℝ) ^ j * ((j.factorial : ℝ) ^ 2) / ((2 * j + 1).factorial : ℝ)

/-- Euler series j-th term `t_j(x) = c_j * x^(2j + 1) / (1 + x^2)^(j + 1)`. -/
noncomputable def eulerTerm (x : ℝ) (j : ℕ) : ℝ :=
  eulerCoeff j * x ^ (2 * j + 1) / (1 + x ^ 2) ^ (j + 1)

lemma eulerCoeff_zero : eulerCoeff 0 = 1 := by
  simp [eulerCoeff]

lemma eulerCoeff_succ (j : ℕ) :
    eulerCoeff (j + 1) = eulerCoeff j * ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 3)) := by
  unfold eulerCoeff
  have hfac1 : (2 * (j + 1) + 1) = (2 * j + 1) + 2 := by omega
  rw [hfac1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : ((2 * j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [h1, h2, h3]
  ring

lemma eulerCoeff_mul_odd_succ (j : ℕ) :
    eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) = eulerCoeff j * (2 * (j : ℝ) + 2) := by
  rw [eulerCoeff_succ]
  have h3 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h3]

lemma eulerCoeff_nonneg (j : ℕ) : 0 ≤ eulerCoeff j := by
  unfold eulerCoeff
  positivity

/-- Key elementary bound: `c_N * (2N + 1) ≤ 2N + 1`. -/
lemma eulerCoeff_mul_odd_le (N : ℕ) :
    eulerCoeff N * (2 * (N : ℝ) + 1) ≤ 2 * (N : ℝ) + 1 := by
  have hsum_nat : ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k = 2 ^ (2 * N) :=
    Nat.sum_range_choose (2 * N)
  have hle_nat : ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k ≤
      (2 * N + 1) * Nat.choose (2 * N) N := by
    calc ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k
        ≤ ∑ _k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) N := by
          apply Finset.sum_le_sum
          intro k _
          have hmid := Nat.choose_le_middle k (2 * N)
          have hm : (2 * N) / 2 = N := by omega
          simpa [hm] using hmid
      _ = (2 * N + 1) * Nat.choose (2 * N) N := by simp
  have h4 : (4 : ℝ) ^ N ≤ (2 * (N : ℝ) + 1) * (Nat.choose (2 * N) N : ℝ) := by
    have hnat : 4 ^ N ≤ (2 * N + 1) * Nat.choose (2 * N) N := by
      have : 2 ^ (2 * N) = 4 ^ N := by rw [pow_mul]; norm_num
      omega
    exact_mod_cast hnat
  have hchoose_eq : (Nat.choose (2 * N) N : ℝ) * ((N.factorial : ℝ) ^ 2) = ((2 * N).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    have hsub : 2 * N - N = N := by omega
    rw [hsub] at hnat
    have hcast : ((Nat.choose (2 * N) N * N.factorial * N.factorial : ℕ) : ℝ) =
        (((2 * N).factorial : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [show (Nat.choose (2 * N) N : ℝ) * (N.factorial : ℝ) ^ 2 =
      (Nat.choose (2 * N) N : ℝ) * (N.factorial : ℝ) * (N.factorial : ℝ) by ring]
  have hfac2N : ((2 * N + 1).factorial : ℝ) = (2 * (N : ℝ) + 1) * ((2 * N).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac_pos : (0 : ℝ) < ((2 * N).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hN_pos : (0 : ℝ) < (N.factorial : ℝ) ^ 2 := by positivity
  have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have heq : eulerCoeff N * (2 * (N : ℝ) + 1) =
      (4 : ℝ) ^ N * ((N.factorial : ℝ) ^ 2) / ((2 * N).factorial : ℝ) := by
    unfold eulerCoeff
    rw [hfac2N]
    field_simp [hfac_pos.ne', h2N1_pos.ne']
  rw [heq, div_le_iff₀ hfac_pos, ← hchoose_eq]
  nlinarith

/-- Supplied 3-variable coupled rational system for `arctan(x)` on all `ℝ` (Euler's series, m = 3):
  `A' = add(A, t)`
  `t' = mul(t, mul(div(add(k, k), add(1, add(k, k))), div(mul(x, x), add(1, mul(x, x)))))`
  `k' = add(k, 1)`
from `(sub(1, 1), div(x, add(1, mul(x, x))), 1)`.
Operators used: `{add, div, mul, sub}` (pure arithmetic, 4 rational operators, no `sqr` needed). -/
noncomputable def arctanCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1,
   s.2.1 * (((s.2.2 + s.2.2) / (1 + (s.2.2 + s.2.2))) * ((x * x) / (1 + x * x))),
   s.2.2 + 1)

/-- Explicit non-zero denominator guarantee for `arctanCoupled3Step` at every step and every `x : ℝ`. -/
lemma arctanCoupled3_denoms_pos (x : ℝ) (m : ℕ) :
    0 < 1 + x * x ∧ 0 < 1 + (((m : ℝ) + 1) + ((m : ℝ) + 1)) := by
  constructor <;> nlinarith [sq_nonneg x]

lemma arctanCoupled3_state (x : ℝ) :
    ∀ m, iter3 (arctanCoupled3Step x) m (0, x / (1 + x * x), 1) =
      (∑ j ∈ Finset.range m, eulerTerm x j, eulerTerm x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero =>
    simp [iter3, eulerTerm, eulerCoeff_zero, sq]
  | succ m ih =>
    simp only [iter3, ih, arctanCoupled3Step, Finset.sum_range_succ, Nat.cast_succ,
      Prod.mk.injEq, true_and, and_true]
    unfold eulerTerm
    rw [eulerCoeff_succ]
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have h1xx : 1 + x * x = 1 + x ^ 2 := by ring
    have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have h2m3' : 1 + ((m : ℝ) + 1 + ((m : ℝ) + 1)) = 2 * (m : ℝ) + 3 := by ring
    have h2m2' : (m : ℝ) + 1 + ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 := by ring
    rw [h1xx, h2m3', h2m2']
    have hpow1 : x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 1) * (x * x) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, pow_add, pow_two]
    have hpow2 : (1 + x ^ 2) ^ (m + 1 + 1) = (1 + x ^ 2) ^ (m + 1) * (1 + x ^ 2) := by
      rw [pow_succ]
    rw [hpow1, hpow2]
    have hp1 : (1 + x ^ 2) ^ (m + 1) ≠ 0 := pow_ne_zero _ h1x
    field_simp [h1x, hp1, h2m3]

lemma hasDerivAt_eulerTerm (x : ℝ) (j : ℕ) :
    HasDerivAt (fun u => eulerTerm u j)
      (eulerCoeff j * (2 * (j : ℝ) + 1) * x ^ (2 * j) / (1 + x ^ 2) ^ (j + 1) -
       eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) * x ^ (2 * (j + 1)) / (1 + x ^ 2) ^ (j + 2)) x := by
  unfold eulerTerm
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have hp1 : (1 + x ^ 2) ^ (j + 1) ≠ 0 := pow_ne_zero _ h1x
  have hd_num : HasDerivAt (fun u => eulerCoeff j * u ^ (2 * j + 1))
      (eulerCoeff j * ((2 * j + 1 : ℕ) * x ^ (2 * j))) x := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (2 * j + 1) x).const_mul (eulerCoeff j)
  have hd_base : HasDerivAt (fun u => 1 + u ^ 2) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    simpa using this
  have hd_den : HasDerivAt (fun u => (1 + u ^ 2) ^ (j + 1))
      (((j + 1 : ℕ) * (1 + x ^ 2) ^ j) * (2 * x)) x := by
    simpa [Nat.add_sub_cancel, Pi.pow_apply] using hd_base.fun_pow (j + 1)
  have hdiv := hd_num.div hd_den hp1
  refine hdiv.congr_deriv ?_
  rw [eulerCoeff_mul_odd_succ]
  push_cast
  have hpow_x1 : x ^ (2 * j + 1) = x ^ (2 * j) * x := by rw [pow_succ]
  have hpow_x2 : x ^ (2 * (j + 1)) = x ^ (2 * j) * x ^ 2 := by
    have : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [this, pow_add]
  have hpow_d1 : (1 + x ^ 2) ^ (j + 1) = (1 + x ^ 2) ^ j * (1 + x ^ 2) := by rw [pow_succ]
  have hpow_d2 : (1 + x ^ 2) ^ (j + 2) = (1 + x ^ 2) ^ (j + 1) * (1 + x ^ 2) := by rw [pow_succ]
  have hpj : (1 + x ^ 2) ^ j ≠ 0 := pow_ne_zero _ h1x
  rw [hpow_x1, hpow_x2, hpow_d2, hpow_d1]
  field_simp [h1x, hpj]

lemma sum_telescope (g : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (g j - g (j + 1))) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma hasDerivAt_arctan_sub_eulerSum (N : ℕ) (x : ℝ) :
    HasDerivAt (fun u => Real.arctan u - ∑ j ∈ Finset.range N, eulerTerm u j)
      (eulerCoeff N * (2 * (N : ℝ) + 1) * x ^ (2 * N) / (1 + x ^ 2) ^ (N + 1)) x := by
  have hd_sum : HasDerivAt (fun u => ∑ j ∈ Finset.range N, eulerTerm u j)
      (∑ j ∈ Finset.range N,
        (eulerCoeff j * (2 * (j : ℝ) + 1) * x ^ (2 * j) / (1 + x ^ 2) ^ (j + 1) -
         eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) * x ^ (2 * (j + 1)) / (1 + x ^ 2) ^ (j + 2))) x := by
    have := HasDerivAt.fun_sum (u := Finset.range N) (fun j _ => hasDerivAt_eulerTerm x j)
    simpa using this
  have htel : (∑ j ∈ Finset.range N,
        (eulerCoeff j * (2 * (j : ℝ) + 1) * x ^ (2 * j) / (1 + x ^ 2) ^ (j + 1) -
         eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) * x ^ (2 * (j + 1)) / (1 + x ^ 2) ^ (j + 2))) =
      1 / (1 + x ^ 2) - eulerCoeff N * (2 * (N : ℝ) + 1) * x ^ (2 * N) / (1 + x ^ 2) ^ (N + 1) := by
    let g : ℕ → ℝ := fun j => eulerCoeff j * (2 * (j : ℝ) + 1) * x ^ (2 * j) / (1 + x ^ 2) ^ (j + 1)
    have hstep : ∀ j, eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) * x ^ (2 * (j + 1)) / (1 + x ^ 2) ^ (j + 2) =
        g (j + 1) := by
      intro j; simp [g]; ring
    calc ∑ j ∈ Finset.range N,
            (eulerCoeff j * (2 * (j : ℝ) + 1) * x ^ (2 * j) / (1 + x ^ 2) ^ (j + 1) -
             eulerCoeff (j + 1) * (2 * (j : ℝ) + 3) * x ^ (2 * (j + 1)) / (1 + x ^ 2) ^ (j + 2))
        = ∑ j ∈ Finset.range N, (g j - g (j + 1)) := by
          apply Finset.sum_congr rfl; intro j _; rw [hstep j]
      _ = g 0 - g N := sum_telescope g N
      _ = 1 / (1 + x ^ 2) - eulerCoeff N * (2 * (N : ℝ) + 1) * x ^ (2 * N) / (1 + x ^ 2) ^ (N + 1) := by
          simp [g, eulerCoeff_zero]
  have hd_atan := Real.hasDerivAt_arctan x
  have hsub := hd_atan.sub hd_sum
  refine hsub.congr_deriv ?_
  rw [htel]
  ring

/-- Priority 1 (supplied, m = 3): Strict convergence of `arctanCoupled3Step` to `Real.arctan x`
for every `x : ℝ`, with no division by zero anywhere on `ℝ`. -/
theorem coupled3_arctan_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (arctanCoupled3Step x) m (0, x / (1 + x * x), 1)).1)
      atTop (𝓝 (Real.arctan x)) := by
  have hst : (fun m => (iter3 (arctanCoupled3Step x) m (0, x / (1 + x * x), 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, eulerTerm x j) := by
    funext m; rw [arctanCoupled3_state]
  rw [hst]
  let r : ℝ := x ^ 2 / (1 + x ^ 2)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    linarith
  have hbound : ∀ N : ℕ, ‖Real.arctan x - ∑ j ∈ Finset.range N, eulerTerm x j‖ ≤
      ((2 * (N : ℝ) + 1) * r ^ N) * |x| := by
    intro N
    let f : ℝ → ℝ := fun u => Real.arctan u - ∑ j ∈ Finset.range N, eulerTerm u j
    have hf0 : f 0 = 0 := by
      simp [f, Real.arctan_zero, eulerTerm]
    let I : Set ℝ := Set.Icc (min 0 x) (max 0 x)
    have hconv : Convex ℝ I := convex_Icc _ _
    have hdiff : ∀ u ∈ I, HasDerivWithinAt f
        (eulerCoeff N * (2 * (N : ℝ) + 1) * u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1)) I u :=
      fun u _ => (hasDerivAt_arctan_sub_eulerSum N u).hasDerivWithinAt
    have hderiv_le : ∀ u ∈ I,
        ‖eulerCoeff N * (2 * (N : ℝ) + 1) * u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1)‖ ≤
          (2 * (N : ℝ) + 1) * r ^ N := by
      intro u hu
      have hu2_le : u ^ 2 ≤ x ^ 2 := by
        have habs : |u| ≤ |x| := by
          rcases le_total 0 x with hx | hx
          · have h1 : 0 ≤ u := by simpa [I, min_eq_left hx] using hu.1
            have h2 : u ≤ x := by simpa [I, max_eq_right hx] using hu.2
            rw [abs_of_nonneg h1, abs_of_nonneg hx]; exact h2
          · have h1 : x ≤ u := by simpa [I, min_eq_right hx] using hu.1
            have h2 : u ≤ 0 := by simpa [I, max_eq_left hx] using hu.2
            rw [abs_of_nonpos h2, abs_of_nonpos hx]; linarith
        nlinarith [sq_abs u, sq_abs x, abs_nonneg u, abs_nonneg x]
      have hu2n : 0 ≤ u ^ (2 * N) := by rw [pow_mul]; positivity
      have hnonneg : 0 ≤ eulerCoeff N * (2 * (N : ℝ) + 1) * u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1) := by
        have hc := eulerCoeff_nonneg N
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      have hru : u ^ 2 / (1 + u ^ 2) ≤ r := by
        dsimp [r]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpow_u : u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1) ≤ r ^ N := by
        calc u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1)
            = (u ^ 2 / (1 + u ^ 2)) ^ N / (1 + u ^ 2) := by
              rw [div_pow, ← pow_mul, div_div, ← pow_succ]
          _ ≤ (u ^ 2 / (1 + u ^ 2)) ^ N := by
              exact div_le_self (by positivity) (by linarith [sq_nonneg u])
          _ ≤ r ^ N := pow_le_pow_left₀ (by positivity) hru N
      have hc_le := eulerCoeff_mul_odd_le N
      have hpow_u_nn : 0 ≤ u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1) := by positivity
      calc eulerCoeff N * (2 * (N : ℝ) + 1) * u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1)
          = (eulerCoeff N * (2 * (N : ℝ) + 1)) * (u ^ (2 * N) / (1 + u ^ 2) ^ (N + 1)) := by ring
        _ ≤ (2 * (N : ℝ) + 1) * r ^ N :=
            mul_le_mul hc_le hpow_u hpow_u_nn (by positivity)
    have h0I : (0 : ℝ) ∈ I := ⟨min_le_left _ _, le_max_left _ _⟩
    have hxI : x ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hderiv_le h0I hxI
    simpa [f, hf0, Real.norm_eq_abs] using hmvt
  have hlim0 : Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 1) * r ^ N) * |x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_self_mul_const_pow_of_lt_one hr_nonneg hr_lt_one
    have h2 : Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    have h3 : Tendsto (fun N : ℕ => (2 * ((N : ℝ) * r ^ N) + r ^ N) * |x|) atTop (𝓝 0) := by
      simpa using (((h1.const_mul 2).add h2).mul_const |x|)
    exact h3.congr fun N => by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim0
  simpa [norm_sub_rev] using hbound N


/-- Shifting `arctanCoupled3Step` by 1 step eliminates `A0 = 0`, starting from
`(x / (1 + x^2), (x / (1 + x^2)) * (2 / 3) * (x^2 / (1 + x^2)), 2)`
using ONLY `{add, div, mul}` (no `sub` or `minus`). -/
theorem coupled3_arctan_no_zero_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (arctanCoupled3Step x) m
      (x / (1 + x * x),
       (x / (1 + x * x)) * ((2 / (1 + 2)) * ((x * x) / (1 + x * x))),
       2)).1) atTop (𝓝 (Real.arctan x)) := by
  have h1 : arctanCoupled3Step x (0, x / (1 + x * x), 1) =
      (x / (1 + x * x),
       (x / (1 + x * x)) * ((2 / (1 + 2)) * ((x * x) / (1 + x * x))),
       2) := by
    simp [arctanCoupled3Step]; norm_num
  have hshift : ∀ m, iter3 (arctanCoupled3Step x) m
      (x / (1 + x * x),
       (x / (1 + x * x)) * ((2 / (1 + 2)) * ((x * x) / (1 + x * x))),
       2) = iter3 (arctanCoupled3Step x) (m + 1) (0, x / (1 + x * x), 1) := by
    intro m
    induction m with
    | zero => simp [iter3, h1]
    | succ m ih => simp [iter3, ih]
  simpa only [hshift] using (tendsto_add_atTop_iff_nat 1).2 (coupled3_arctan_strict x)

-- ----------------------------------------------------------------------------
-- Exact-domain strict composition for arcsin and arccos on [-1, 1]
-- ----------------------------------------------------------------------------

/-- Exact domain equivalence: `1 - x^2 ≥ 0 ↔ x ∈ [-1, 1]`. -/
lemma arcsin_domain_iff (x : ℝ) : 0 ≤ 1 - x * x ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    have habs : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    exact abs_le.mp habs
  · intro hx
    have habs : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [sq_abs x, abs_nonneg x]

/-- Denominator `1 + sqrt(1 - x^2)` is strictly positive (≥ 1) on `[-1, 1]`, even at `x = ±1`. -/
lemma arcsin_comp_denom_pos (x : ℝ) : 1 ≤ 1 + Real.sqrt (1 - x * x) := by
  linarith [Real.sqrt_nonneg (1 - x * x)]

/-- Priority 1 (supplied): Strict composition for `arcsin(x)` on exact domain `[-1, 1]`:
  `arcsin(x) = 2 * arctan(x / (1 + sqrt(1 - x^2)))`.
This identity is stated only on `[-1, 1]`. Under Lean's total `Real.sqrt`, which is `0` on negative inputs, the expression is defined for `|x| > 1` and equals `2 * arctan x` there, so this theorem alone does not give refusal outside `[-1, 1]`. Refusal is proved for the partial route in `arcsin_partial_route_exact`. -/
theorem arcsin_via_arctan_sqrt_strict (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    2 * Real.arctan (x / (1 + Real.sqrt (1 - x * x))) = Real.arcsin x := by
  set θ := Real.arcsin x
  have hθ_lo : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin x
  have hθ_hi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  have hsin : Real.sin θ = x := Real.sin_arcsin hx.1 hx.2
  have hcos : Real.cos θ = Real.sqrt (1 - x * x) := by
    simpa [sq] using Real.cos_arcsin x
  have hhalf_lo : -(Real.pi / 2) < θ / 2 := by linarith [Real.pi_pos]
  have hhalf_hi : θ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_half_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨hhalf_lo, hhalf_hi⟩
  have htan_eq : x / (1 + Real.sqrt (1 - x * x)) = Real.tan (θ / 2) := by
    rw [← hcos, ← hsin, Real.tan_eq_sin_div_cos]
    have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
    have hc2 : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
      linarith
    rw [hs2, hc2]
    field_simp [hcos_half_pos.ne']
  rw [htan_eq, Real.arctan_tan hhalf_lo hhalf_hi]
  ring

/-- Priority 1 (supplied): Strict composition for `arccos(x)` on exact domain `[-1, 1]`
from `arcsin` and `sub`: `arccos(x) = arcsin(1) - arcsin(x)`. -/
theorem arccos_via_arcsin_strict (x : ℝ) :
    Real.arcsin 1 - Real.arcsin x = Real.arccos x := by
  rw [Real.arcsin_one, Real.arccos_eq_pi_div_two_sub_arcsin]

/-- Priority 1 (supplied): Strict composition for `arccos(x)` on exact domain `[-1, 1]`
directly from `arctan` and `arcsin`: `arccos(x) = 2 * arctan(1) - arcsin(x)`. -/
theorem arccos_via_arctan_arcsin_strict (x : ℝ) :
    2 * Real.arctan 1 - Real.arcsin x = Real.arccos x := by
  rw [Real.arctan_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

-- ============================================================================
-- 2. Priority 2: Smallest m Across Families
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 2a. m = 1 suffices for ALL algebraic catalog operators (sqrt and hypot)
-- ----------------------------------------------------------------------------

/-- Priority 2 (supplied, m = 1): Heron's 1-variable rational iteration computes
`hypot(x, y) = sqrt(x^2 + y^2)` strictly on all `ℝ × ℝ`.
Together with `OperatorMapStage4.heron_sqrt_strict`, m = 1 suffices for all algebraic
operators in the 28-operator catalog. -/
theorem hypot_m1_strict (x y : ℝ) :
    Tendsto (fun m => OperatorMapStage4.iter (OperatorMapStage4.heronStep (x * x + y * y)) m 1)
      atTop (𝓝 (Real.sqrt (x * x + y * y))) := by
  exact OperatorMapStage4.heron_sqrt_strict (x * x + y * y) (by nlinarith [sq_nonneg x, sq_nonneg y])

-- ----------------------------------------------------------------------------
-- 2b. m = 1 impossibility for arctan, arcsin, arccos
-- ----------------------------------------------------------------------------

/-- Helper: if a bivariate polynomial `R ∈ ℝ[X][Y]` vanishes on all of `ℝ × ℝ`, then `R = 0`. -/
lemma eq_zero_of_evalBiv_eq_zero (R : Polynomial (Polynomial ℝ))
    (hR0 : ∀ x y : ℝ, evalBiv R x y = 0) : R = 0 := by
  ext j
  simp only [Polynomial.coeff_zero]
  have hpoly : ∀ x : ℝ, (R.map (Polynomial.evalRingHom x)) = 0 := by
    intro x
    exact Polynomial.funext fun y => by simpa [evalBiv] using hR0 x y
  have hcoeff : R.coeff j = 0 := Polynomial.funext fun x => by
    have := congr_arg (fun p => p.coeff j) (hpoly x)
    simpa [Polynomial.coeff_map] using this
  rw [hcoeff]
  rfl

/-- `arctan` satisfies no nonzero bivariate polynomial equation on any non-empty open interval. -/
theorem no_alg_arctan (u v : ℝ) (huv : u < v) :
    ¬ ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.arctan x) = 0 := by
  rintro ⟨R, hRne, hRvan⟩
  let a := Real.arctan u
  let b := Real.arctan v
  have hab : a < b := Real.arctan_strictMono huv
  have ha_lo : -(Real.pi / 2) < a := Real.neg_pi_div_two_lt_arctan u
  have hb_hi : b < Real.pi / 2 := Real.arctan_lt_pi_div_two v
  let d := Finset.sup (Finset.range (R.natDegree + 1)) (fun j => (R.coeff j).natDegree)
  let W : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (R.natDegree + 1),
      ∑ k ∈ Finset.range ((R.coeff j).natDegree + 1),
        Polynomial.C (Polynomial.C (((R.coeff j).coeff k : ℝ) : ℂ) * Polynomial.X ^ j) *
          (Polynomial.C (Polynomial.C (-Complex.I)) * (Polynomial.X ^ 2 - 1)) ^ k *
          (Polynomial.X ^ 2 + 1) ^ (d - k)
  have hWeval : ∀ θ y : ℝ, Real.cos θ ≠ 0 →
      evalBivC W y (Complex.exp (Complex.I * (θ : ℂ))) =
        (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 + 1) ^ d * ((evalBiv R (Real.tan θ) y : ℝ) : ℂ) := by
    intro θ y hcos
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz2_ne : z ^ 2 + 1 ≠ 0 := by
      intro h0
      have hcos_c : ((Real.cos θ : ℝ) : ℂ) = (z + z⁻¹) / 2 := by
        rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
        have h1 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
        have h2 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
        rw [h1, h2]
      have hzz : z + z⁻¹ = (z ^ 2 + 1) * z⁻¹ := by field_simp [hz_ne]
      rw [h0, zero_mul] at hzz
      rw [hzz, zero_div] at hcos_c
      exact hcos (Complex.ofReal_eq_zero.mp hcos_c)
    have htan_c : ((Real.tan θ : ℝ) : ℂ) = -Complex.I * (z ^ 2 - 1) / (z ^ 2 + 1) := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos,
        Complex.sin, Complex.cos]
      have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
      have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
      rw [h1, h2, Complex.exp_neg]
      change ((z⁻¹ - z) * Complex.I / 2) / ((z + z⁻¹) / 2) = -Complex.I * (z ^ 2 - 1) / (z ^ 2 + 1)
      field_simp [hz_ne, hz2_ne]
      ring
    unfold evalBivC W evalBiv
    simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (n := (R.coeff j).natDegree + 1) (Nat.lt_succ_self _)]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k ≤ d := by
      have hk1 : k ≤ (R.coeff j).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact le_trans hk1 (Finset.le_sup (f := fun j => (R.coeff j).natDegree) hj)
    rw [← Complex.ofReal_tan, htan_c, div_pow, mul_pow]
    have hsplit : (z ^ 2 + 1) ^ d = (z ^ 2 + 1) ^ k * (z ^ 2 + 1) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd]
    rw [hsplit]
    have hzk : (z ^ 2 + 1) ^ k ≠ 0 := pow_ne_zero _ hz2_ne
    field_simp [hzk]
  have hWne : W ≠ 0 := by
    intro hW0
    apply hRne
    apply eq_zero_of_evalBiv_eq_zero
    intro x y
    let θ := Real.arctan x
    have hθ_lo : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan x
    have hθ_hi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩).ne'
    have hev := hWeval θ y hcos_ne
    rw [Real.tan_arctan, hW0, evalBivC, Polynomial.map_zero, Polynomial.eval_zero] at hev
    have hz2_ne : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 + 1 ≠ 0 := by
      intro h0
      set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hcos_c : ((Real.cos θ : ℝ) : ℂ) = (z + z⁻¹) / 2 := by
        rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
        have h1 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
        have h2 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
        rw [h1, h2]
      have hzz : z + z⁻¹ = (z ^ 2 + 1) * z⁻¹ := by field_simp [hz_ne]
      rw [h0, zero_mul] at hzz
      rw [hzz, zero_div] at hcos_c
      exact hcos_ne (Complex.ofReal_eq_zero.mp hcos_c)
    rcases mul_eq_zero.mp hev.symm with h1 | h2
    · exact absurd h1 (pow_ne_zero _ hz2_ne)
    · exact Complex.ofReal_eq_zero.mp h2
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero a b hab W.natDegree W le_rfl hWne ?_
  intro θ hθ
  have hθ_lo : -(Real.pi / 2) < θ := lt_trans ha_lo hθ.1
  have hθ_hi : θ < Real.pi / 2 := lt_trans hθ.2 hb_hi
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩).ne'
  rw [hWeval θ θ hcos_ne]
  have htan_mem : Real.tan θ ∈ Set.Ioo u v := by
    have h1 : Real.tan a < Real.tan θ :=
      Real.strictMonoOn_tan ⟨ha_lo, lt_trans hab hb_hi⟩ ⟨hθ_lo, hθ_hi⟩ hθ.1
    have h2 : Real.tan θ < Real.tan b :=
      Real.strictMonoOn_tan ⟨hθ_lo, hθ_hi⟩ ⟨lt_trans ha_lo hab, hb_hi⟩ hθ.2
    simpa [a, b, Real.tan_arctan] using And.intro h1 h2
  have hvan := hRvan (Real.tan θ) htan_mem
  rw [Real.arctan_tan hθ_lo hθ_hi] at hvan
  rw [hvan, Complex.ofReal_zero, mul_zero]

/-- m = 1 rational iteration cannot reach `arctan` on any non-empty open interval. -/
theorem familyA_cannot_reach_arctan (e : RatExpr) (a0 : ℝ) (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.arctan x)) :
    False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.arctan x ≠ a0 := by
    let x1 : ℝ := (2 * u + v) / 3
    let x2 : ℝ := (u + 2 * v) / 3
    have hx1 : x1 ∈ Set.Ioo u v := ⟨by dsimp [x1]; linarith, by dsimp [x1]; linarith⟩
    have hx2 : x2 ∈ Set.Ioo u v := ⟨by dsimp [x2]; linarith, by dsimp [x2]; linarith⟩
    have hlt : x1 < x2 := by dsimp [x1, x2]; linarith
    by_cases h : Real.arctan x1 = a0
    · refine ⟨x2, hx2, ?_⟩
      intro h2
      exact (Real.arctan_strictMono hlt).ne (h.trans h2.symm)
    · exact ⟨x1, hx1, h⟩
  exact no_alg_arctan u v huv (familyA_limit_algebraic e a0 Real.arctan (Set.Ioo u v) hnonconst hconv)

/-- `arcsin` satisfies no nonzero bivariate polynomial equation on any open subinterval of `[-1, 1]`. -/
theorem no_alg_arcsin (u v : ℝ) (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    ¬ ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.arcsin x) = 0 := by
  rintro ⟨R, hRne, hRvan⟩
  -- Substitute x = sin θ on (arcsin u, arcsin v): R(sin θ, θ) = 0, then apply complex_exp_transcendental_on_Ioo.
  let a := Real.arcsin u
  let b := Real.arcsin v
  have hab : a < b := Real.arcsin_lt_arcsin hu huv hv
  have ha_lo : -(Real.pi / 2) ≤ a := Real.neg_pi_div_two_le_arcsin u
  have hb_hi : b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two v
  let d := Finset.sup (Finset.range (R.natDegree + 1)) (fun j => (R.coeff j).natDegree)
  let W : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (R.natDegree + 1),
      ∑ k ∈ Finset.range ((R.coeff j).natDegree + 1),
        Polynomial.C (Polynomial.C (((R.coeff j).coeff k : ℝ) : ℂ) * Polynomial.X ^ j) *
          (Polynomial.X ^ 2 - 1) ^ k *
          (Polynomial.C (Polynomial.C (2 * Complex.I)) * Polynomial.X) ^ (d - k)
  have hWeval : ∀ θ y : ℝ,
      evalBivC W y (Complex.exp (Complex.I * (θ : ℂ))) =
        (2 * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) ^ d * ((evalBiv R (Real.sin θ) y : ℝ) : ℂ) := by
    intro θ y
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have h2iz : 2 * Complex.I * z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz_ne
    have hsin_c : ((Real.sin θ : ℝ) : ℂ) = (z ^ 2 - 1) / (2 * Complex.I * z) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
      have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
      rw [h1, h2, Complex.exp_neg]
      change (z⁻¹ - z) * Complex.I / 2 = (z ^ 2 - 1) / (2 * Complex.I * z)
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hz_ne, Complex.I_ne_zero]
      linear_combination (1 - z ^ 2) * hI2
    unfold evalBivC W evalBiv
    simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (n := (R.coeff j).natDegree + 1) (Nat.lt_succ_self _)]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k ≤ d := by
      have hk1 : k ≤ (R.coeff j).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact le_trans hk1 (Finset.le_sup (f := fun j => (R.coeff j).natDegree) hj)
    rw [← Complex.ofReal_sin, hsin_c, div_pow]
    have hsplit : (2 * Complex.I * z) ^ d = (2 * Complex.I * z) ^ k * (2 * Complex.I * z) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd]
    rw [hsplit]
    have hzk : (2 * Complex.I * z) ^ k ≠ 0 := pow_ne_zero _ h2iz
    field_simp [hzk]
  have hWne : W ≠ 0 := by
    intro hW0
    apply hRne
    -- W = 0 implies evalBiv R x y = 0 for all x ∈ [-1, 1] and all y ∈ ℝ, hence R = 0!
    ext j
    simp only [Polynomial.coeff_zero]
    have hpoly : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (R.map (Polynomial.evalRingHom x)) = 0 := by
      intro x hx
      refine Polynomial.funext fun y => ?_
      have hev := hWeval (Real.arcsin x) y
      rw [Real.sin_arcsin hx.1 hx.2, hW0, evalBivC, Polynomial.map_zero, Polynomial.eval_zero] at hev
      have h2iz : 2 * Complex.I * Complex.exp (Complex.I * (Real.arcsin x : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)
      rcases mul_eq_zero.mp hev.symm with h1 | h2
      · exact absurd h1 (pow_ne_zero _ h2iz)
      · simpa [evalBiv] using Complex.ofReal_eq_zero.mp h2
    have hcoeff_inf : Set.Infinite {x : ℝ | (R.coeff j).eval x = 0} := by
      refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
      intro x hx
      have := congr_arg (fun p => p.coeff j) (hpoly x hx)
      simpa [Polynomial.coeff_map] using this
    have hcoeff0 : R.coeff j = 0 := by
      by_contra hne
      have hfin : {x : ℝ | (R.coeff j).eval x = 0}.Finite :=
        (R.coeff j).roots.toFinset.finite_toSet.subset fun x hx => by
          simpa [Polynomial.mem_roots hne, Polynomial.IsRoot.def] using hx
      exact hcoeff_inf hfin
    rw [hcoeff0]; rfl
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero a b hab W.natDegree W le_rfl hWne ?_
  intro θ hθ
  have hθ_lo : -(Real.pi / 2) ≤ θ := le_trans ha_lo hθ.1.le
  have hθ_hi : θ ≤ Real.pi / 2 := le_trans hθ.2.le hb_hi
  rw [hWeval θ θ]
  have hsin_mem : Real.sin θ ∈ Set.Ioo u v := by
    have h1 : Real.sin a < Real.sin θ :=
      Real.strictMonoOn_sin ⟨ha_lo, le_trans hab.le hb_hi⟩ ⟨hθ_lo, hθ_hi⟩ hθ.1
    have h2 : Real.sin θ < Real.sin b :=
      Real.strictMonoOn_sin ⟨hθ_lo, hθ_hi⟩ ⟨le_trans ha_lo hab.le, hb_hi⟩ hθ.2
    simpa [a, b, Real.sin_arcsin hu (le_trans huv.le hv), Real.sin_arcsin (le_trans hu huv.le) hv] using
      And.intro h1 h2
  have hvan := hRvan (Real.sin θ) hsin_mem
  rw [Real.arcsin_sin hθ_lo hθ_hi] at hvan
  rw [hvan, Complex.ofReal_zero, mul_zero]

/-- m = 1 rational iteration cannot reach `arcsin` on any open subinterval of `[-1, 1]`. -/
theorem familyA_cannot_reach_arcsin (e : RatExpr) (a0 u v : ℝ)
    (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.arcsin x)) :
    False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.arcsin x ≠ a0 := by
    let x1 : ℝ := (2 * u + v) / 3
    let x2 : ℝ := (u + 2 * v) / 3
    have hx1 : x1 ∈ Set.Ioo u v := ⟨by dsimp [x1]; linarith, by dsimp [x1]; linarith⟩
    have hx2 : x2 ∈ Set.Ioo u v := ⟨by dsimp [x2]; linarith, by dsimp [x2]; linarith⟩
    have hlt : x1 < x2 := by dsimp [x1, x2]; linarith
    by_cases h : Real.arcsin x1 = a0
    · refine ⟨x2, hx2, ?_⟩
      intro h2
      have hmono := Real.arcsin_lt_arcsin (by dsimp [x1]; linarith : -1 ≤ x1) hlt (by dsimp [x2]; linarith : x2 ≤ 1)
      exact hmono.ne (h.trans h2.symm)
    · exact ⟨x1, hx1, h⟩
  exact no_alg_arcsin u v hu hv huv (familyA_limit_algebraic e a0 Real.arcsin (Set.Ioo u v) hnonconst hconv)

/-- `arccos` satisfies no nonzero bivariate polynomial equation on any open subinterval of `[-1, 1]`. -/
theorem no_alg_arccos (u v : ℝ) (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    ¬ ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.arccos x) = 0 := by
  rintro ⟨R, hRne, hRvan⟩
  -- Substitute Y ↦ π/2 - Y to reduce to no_alg_arcsin!
  let S : Polynomial (Polynomial ℝ) := R.comp (Polynomial.C (Polynomial.C (Real.pi / 2)) - Polynomial.X)
  have hSne : S ≠ 0 := by
    intro hS0
    apply hRne
    apply eq_zero_of_evalBiv_eq_zero
    intro x y
    have h1 : evalBiv S x (Real.pi / 2 - y) = 0 := by
      rw [hS0, evalBiv, Polynomial.map_zero, Polynomial.eval_zero]
    have h2 : evalBiv S x (Real.pi / 2 - y) = evalBiv R x y := by
      unfold evalBiv S
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp [sub_sub_cancel]
    linarith
  refine no_alg_arcsin u v hu hv huv ⟨S, hSne, fun x hx => ?_⟩
  have h2 : evalBiv S x (Real.arcsin x) = evalBiv R x (Real.arccos x) := by
    unfold evalBiv S
    rw [Polynomial.map_comp, Polynomial.eval_comp, Real.arccos_eq_pi_div_two_sub_arcsin]
    simp
  rw [h2]
  exact hRvan x hx

/-- m = 1 rational iteration cannot reach `arccos` on any open subinterval of `[-1, 1]`. -/
theorem familyA_cannot_reach_arccos (e : RatExpr) (a0 u v : ℝ)
    (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.arccos x)) :
    False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.arccos x ≠ a0 := by
    let x1 : ℝ := (2 * u + v) / 3
    let x2 : ℝ := (u + 2 * v) / 3
    have hx1 : x1 ∈ Set.Ioo u v := ⟨by dsimp [x1]; linarith, by dsimp [x1]; linarith⟩
    have hx2 : x2 ∈ Set.Ioo u v := ⟨by dsimp [x2]; linarith, by dsimp [x2]; linarith⟩
    have hlt : x1 < x2 := by dsimp [x1, x2]; linarith
    by_cases h : Real.arccos x1 = a0
    · refine ⟨x2, hx2, ?_⟩
      intro h2
      have hmono := Real.arcsin_lt_arcsin (by dsimp [x1]; linarith : -1 ≤ x1) hlt (by dsimp [x2]; linarith : x2 ≤ 1)
      have harc : Real.arccos x2 < Real.arccos x1 := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
        linarith
      exact harc.ne' (h.trans h2.symm)
    · exact ⟨x1, hx1, h⟩
  exact no_alg_arccos u v hu hv huv (familyA_limit_algebraic e a0 Real.arccos (Set.Ioo u v) hnonconst hconv)

-- ----------------------------------------------------------------------------
-- 2c. m = 2 Obstruction (Convergent Fixed-Point & Counter Leading-Term)
-- ----------------------------------------------------------------------------

/-- Any convergent 2-variable rational iteration `(a', b') = (P1/Q1, P2/Q2)` satisfies
the bivariate fixed-point equations `L1 * Q1(x, L1, L2) = P1(x, L1, L2)` and
`L2 * Q2(x, L1, L2) = P2(x, L1, L2)` at the limit. -/
theorem coupled2_convergent_fixed_point
    (P1 Q1 P2 Q2 : ℝ → ℝ → ℝ → ℝ)
    (hP1 : ∀ x, Continuous (fun p : ℝ × ℝ => P1 x p.1 p.2))
    (hQ1 : ∀ x, Continuous (fun p : ℝ × ℝ => Q1 x p.1 p.2))
    (hP2 : ∀ x, Continuous (fun p : ℝ × ℝ => P2 x p.1 p.2))
    (hQ2 : ∀ x, Continuous (fun p : ℝ × ℝ => Q2 x p.1 p.2))
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (L1 L2 : ℝ → ℝ)
    (x : ℝ)
    (hstep : ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 ∧
      (step x (iter2 (step x) m (s0 x))).2 *
          Q2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        P2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (hconv : Tendsto (fun m => iter2 (step x) m (s0 x)) atTop (𝓝 (L1 x, L2 x))) :
    L1 x * Q1 x (L1 x) (L2 x) = P1 x (L1 x) (L2 x) ∧
    L2 x * Q2 x (L1 x) (L2 x) = P2 x (L1 x) (L2 x) := by
  have hs : Tendsto (fun m => iter2 (step x) (m + 1) (s0 x)) atTop (𝓝 (L1 x, L2 x)) :=
    (tendsto_add_atTop_iff_nat 1).2 hconv
  have hs1 : Tendsto (fun m => (iter2 (step x) (m + 1) (s0 x)).1) atTop (𝓝 (L1 x)) :=
    (continuous_fst.tendsto _).comp hs
  have hs2 : Tendsto (fun m => (iter2 (step x) (m + 1) (s0 x)).2) atTop (𝓝 (L2 x)) :=
    (continuous_snd.tendsto _).comp hs
  constructor
  · have hl : Tendsto (fun m => (iter2 (step x) (m + 1) (s0 x)).1 *
        Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
        atTop (𝓝 (L1 x * Q1 x (L1 x) (L2 x))) :=
      hs1.mul (((hQ1 x).tendsto _).comp hconv)
    have hr : Tendsto (fun m => P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
        atTop (𝓝 (P1 x (L1 x) (L2 x))) :=
      ((hP1 x).tendsto _).comp hconv
    exact tendsto_nhds_unique (hl.congr fun m => by simpa [iter2] using (hstep m).1) hr
  · have hl : Tendsto (fun m => (iter2 (step x) (m + 1) (s0 x)).2 *
        Q2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
        atTop (𝓝 (L2 x * Q2 x (L1 x) (L2 x))) :=
      hs2.mul (((hQ2 x).tendsto _).comp hconv)
    have hr : Tendsto (fun m => P2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
        atTop (𝓝 (P2 x (L1 x) (L2 x))) :=
      ((hP2 x).tendsto _).comp hconv
    exact tendsto_nhds_unique (hl.congr fun m => by simpa [iter2] using (hstep m).2) hr

/-- Counter-driven m = 2 obstruction:
For `(a', b') = (step1(a, b, x), b + 1)` with `step1` rational in `(a, b, x)` of `b`-degree `≤ d`,
if `a_m → F(x)` on `I`, then `F(x)` satisfies `P_d(x, F(x)) - F(x) * Q_d(x, F(x)) = 0`.
Unless `P_d = Y * Q_d` identically (i.e. `a' = a + O(1/b)`), `F(x)` is algebraic on `I`. -/
theorem coupled2_counter_leading_obstruction
    (d : ℕ) (P Q : Fin (d + 1) → Polynomial (Polynomial ℝ))
    (step1 : ℝ → ℝ → ℝ → ℝ)
    (a0 F : ℝ → ℝ) (I : Set ℝ)
    (hstep : ∀ x ∈ I, ∀ m : ℕ,
      step1 x ((iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).1) ((m : ℝ) + 1) *
          (∑ i : Fin (d + 1), evalBiv (Q i) x
            ((iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).1) * ((m : ℝ) + 1) ^ (i : ℕ)) =
        ∑ i : Fin (d + 1), evalBiv (P i) x
            ((iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).1) * ((m : ℝ) + 1) ^ (i : ℕ))
    (hconv : ∀ x ∈ I,
      Tendsto (fun m => (iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).1)
        atTop (𝓝 (F x))) :
    ∀ x ∈ I, evalBiv (P ⟨d, Nat.lt_succ_self d⟩ - Polynomial.X * Q ⟨d, Nat.lt_succ_self d⟩) x (F x) = 0 := by
  intro x hxI
  let seq : ℕ → ℝ := fun m => (iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).1
  have hb : ∀ m, (iter2 (fun s => (step1 x s.1 s.2, s.2 + 1)) m (a0 x, 1)).2 = (m : ℝ) + 1 := by
    intro m
    induction m with
    | zero => simp [iter2]
    | succ m ih => simp [iter2, ih, Nat.cast_succ]
  have hseq_lim : Tendsto seq atTop (𝓝 (F x)) := hconv x hxI
  have hseq_succ : Tendsto (fun m => seq (m + 1)) atTop (𝓝 (F x)) :=
    (tendsto_add_atTop_iff_nat 1).2 hseq_lim
  have hinv_b : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hterm : ∀ (R : Fin (d + 1) → Polynomial (Polynomial ℝ)) (i : Fin (d + 1)),
      Tendsto (fun m : ℕ => evalBiv (R i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ)))
        atTop (𝓝 (if (i : ℕ) = d then evalBiv (R i) x (F x) else 0)) := by
    intro R i
    have hRlim : Tendsto (fun m => evalBiv (R i) x (seq m)) atTop (𝓝 (evalBiv (R i) x (F x))) :=
      (((R i).map (Polynomial.evalRingHom x)).continuous.tendsto (F x)).comp hseq_lim
    by_cases hi : (i : ℕ) = d
    · simp only [hi, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      exact hRlim
    · simp only [hi, ↓reduceIte]
      have hpos : 0 < d - (i : ℕ) := Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi)
      have hpow0 : Tendsto (fun m : ℕ => (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ))) atTop (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using hinv_b.pow (d - (i : ℕ))
      simpa using hRlim.mul hpow0
  have hQlim : Tendsto (fun m : ℕ => ∑ i : Fin (d + 1),
        evalBiv (Q i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ)))
      atTop (𝓝 (evalBiv (Q ⟨d, Nat.lt_succ_self d⟩) x (F x))) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hterm Q i)
    convert h using 2
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · simp
    · intro i _ hne
      have : (i : ℕ) ≠ d := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPlim : Tendsto (fun m : ℕ => ∑ i : Fin (d + 1),
        evalBiv (P i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ)))
      atTop (𝓝 (evalBiv (P ⟨d, Nat.lt_succ_self d⟩) x (F x))) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hterm P i)
    convert h using 2
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · simp
    · intro i _ hne
      have : (i : ℕ) ≠ d := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heq_m : ∀ m : ℕ,
      seq (m + 1) * (∑ i : Fin (d + 1), evalBiv (Q i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ))) =
      ∑ i : Fin (d + 1), evalBiv (P i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ)) := by
    intro m
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hrel := hstep x hxI m
    have hseq1 : step1 x (seq m) ((m : ℝ) + 1) = seq (m + 1) := by
      simp [seq, iter2, hb m]
    rw [hseq1] at hrel
    have hdiv : ∀ (R : Fin (d + 1) → Polynomial (Polynomial ℝ)),
        (∑ i : Fin (d + 1), evalBiv (R i) x (seq m) * ((m : ℝ) + 1) ^ (i : ℕ)) / ((m : ℝ) + 1) ^ d =
        ∑ i : Fin (d + 1), evalBiv (R i) x (seq m) * (((m : ℝ) + 1)⁻¹) ^ (d - (i : ℕ)) := by
      intro R
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.2
      have hsp : ((m : ℝ) + 1) ^ d = ((m : ℝ) + 1) ^ (i : ℕ) * ((m : ℝ) + 1) ^ (d - (i : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi]
      rw [hsp, inv_pow]
      have hpi : ((m : ℝ) + 1) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hm1
      have hpd : ((m : ℝ) + 1) ^ (d - (i : ℕ)) ≠ 0 := pow_ne_zero _ hm1
      field_simp [hpi, hpd]
    have hrel_div := congr_arg (fun t => t / ((m : ℝ) + 1) ^ d) hrel
    rw [mul_div_assoc, hdiv Q, hdiv P] at hrel_div
    exact hrel_div
  have hlim_eq := tendsto_nhds_unique ((hseq_succ.mul hQlim).congr heq_m) hPlim
  simp only [evalBiv_sub, evalBiv_mul, evalBiv_X]
  linarith

-- ----------------------------------------------------------------------------
-- 2d. m = 2 Transcendental Witness: m = 2 strictly escapes the algebraic barrier
-- ----------------------------------------------------------------------------

/-- Autonomous 2-variable coupled rational system (m = 2):
  `(a', b') = (a * (1 - x^2 / b^2), b + 1)` from `(1, 1)`.
Its limit is Euler's sine product `∏_{k=1}^∞ (1 - x^2 / k^2) = sin(π x) / (π x)`. -/
noncomputable def eulerProd2Step (x : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 * (1 - (x * x) / (s.2 * s.2)), s.2 + 1)

lemma eulerProd2_state (x : ℝ) :
    ∀ m, iter2 (eulerProd2Step x) m (1, 1) =
      (∏ j ∈ Finset.range m, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2), (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter2]
  | succ m ih =>
    simp only [iter2, ih, eulerProd2Step, Finset.prod_range_succ, Nat.cast_succ,
      Prod.mk.injEq, and_true]
    ring

lemma eulerProd2_cauchy (x : ℝ) :
    ∃ L : ℝ, Tendsto (fun m => ∏ j ∈ Finset.range m, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  have htail_pos : ∀ j, N ≤ j → 0 < 1 - x ^ 2 / ((j : ℝ) + 1) ^ 2 := by
    intro j hj
    have hxj : |x| < (j : ℝ) + 1 := by
      have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
      linarith
    have hsq : x ^ 2 < ((j : ℝ) + 1) ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have hdiv : x ^ 2 / ((j : ℝ) + 1) ^ 2 < 1 := (div_lt_one (by positivity)).2 hsq
    linarith
  have htail_le1 : ∀ j : ℕ, 1 - x ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
    intro j
    have : 0 ≤ x ^ 2 / ((j : ℝ) + 1) ^ 2 := by positivity
    linarith
  let tail : ℕ → ℝ := fun k => ∏ j ∈ Finset.Ico N (N + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)
  have htail_nonneg : ∀ k, 0 ≤ tail k := fun k =>
    Finset.prod_nonneg fun j hj => (htail_pos j (Finset.mem_Ico.mp hj).1).le
  have htail_anti : Antitone tail := by
    refine antitone_nat_of_succ_le fun k => ?_
    dsimp [tail]
    have hsplit : Finset.Ico N (N + (k + 1)) = insert (N + k) (Finset.Ico N (N + k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    exact mul_le_of_le_one_left (htail_nonneg k) (htail_le1 (N + k))
  have htail_conv : Tendsto tail atTop (𝓝 (⨅ k, tail k)) :=
    tendsto_atTop_ciInf htail_anti ⟨0, fun _ ⟨k, hk⟩ => hk ▸ htail_nonneg k⟩
  let head : ℝ := ∏ j ∈ Finset.range N, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)
  refine ⟨head * ⨅ k, tail k, ?_⟩
  have hmul := htail_conv.const_mul head
  rw [← tendsto_add_atTop_iff_nat N]
  refine hmul.congr fun k => ?_
  dsimp [head, tail]
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The limit function of `eulerProd2Step`. -/
noncomputable def eulerProdLimit (x : ℝ) : ℝ :=
  (eulerProd2_cauchy x).choose

theorem coupled2_eulerProd_tendsto (x : ℝ) :
    Tendsto (fun m => (iter2 (eulerProd2Step x) m (1, 1)).1) atTop (𝓝 (eulerProdLimit x)) := by
  have h : (fun m => (iter2 (eulerProd2Step x) m (1, 1)).1) =
      (fun m => ∏ j ∈ Finset.range m, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)) := by
    funext m; rw [eulerProd2_state]
  rw [h]
  exact (eulerProd2_cauchy x).choose_spec

lemma eulerProdLimit_nat_zero (n : ℕ) (hn : 1 ≤ n) : eulerProdLimit (n : ℝ) = 0 := by
  have h0 : ∀ m, n ≤ m → (iter2 (eulerProd2Step (n : ℝ)) m (1, 1)).1 = 0 := by
    intro m hm
    rw [eulerProd2_state]
    dsimp
    apply Finset.prod_eq_zero (i := n - 1)
    · exact Finset.mem_range.mpr (by omega)
    · have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rw [hcast, div_self (by positivity : ((n : ℝ) ^ 2) ≠ 0), sub_self]
  have hev : Tendsto (fun m => (iter2 (eulerProd2Step (n : ℝ)) m (1, 1)).1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => (h0 m hm).symm⟩)
  exact tendsto_nhds_unique (coupled2_eulerProd_tendsto (n : ℝ)) hev

/-- For any `x > 0` not equal to a positive integer, `eulerProdLimit x ≠ 0`. -/
lemma eulerProdLimit_ne_zero_of_not_nat (x : ℝ) (hxpos : 0 < x) (hnot : ∀ j : ℕ, x ≠ (j : ℝ) + 1) :
    eulerProdLimit x ≠ 0 := by
  have hx_ne : ∀ j : ℕ, 1 - x ^ 2 / ((j : ℝ) + 1) ^ 2 ≠ 0 := by
    intro j h0
    have hsq : x ^ 2 = ((j : ℝ) + 1) ^ 2 := by
      have hden : ((j : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      exact (div_eq_one_iff_eq hden).mp (sub_eq_zero.mp h0).symm
    have hjpos : 0 < (j : ℝ) + 1 := by positivity
    exact hnot j (by nlinarith)
  let M : ℕ := max (Nat.ceil x + 1) (Nat.ceil (2 * x ^ 2) + 1)
  have hM_pos : 0 < M := by omega
  have hM_gt_x : x < (M : ℝ) := by
    have h1 : (Nat.ceil x + 1 : ℕ) ≤ M := le_max_left _ _
    have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h3 : ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 h1
    push_cast at h3; linarith
  have hM_sum : x ^ 2 / (M : ℝ) ≤ 1 / 2 := by
    have h1 : (Nat.ceil (2 * x ^ 2) + 1 : ℕ) ≤ M := le_max_right _ _
    have h2 : 2 * x ^ 2 ≤ (M : ℝ) := by
      have hceil : 2 * x ^ 2 ≤ (Nat.ceil (2 * x ^ 2) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (2 * x ^ 2) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 h1
      push_cast at hcast; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hprod_lb : ∀ k : ℕ, 1 - ∑ j ∈ Finset.Ico M (M + k), x ^ 2 / ((j : ℝ) + 1) ^ 2 ≤
      ∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico M (M + (k + 1)) = insert (M + k) (Finset.Ico M (M + k)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.prod_insert (by simp)]
      set a := x ^ 2 / (((M + k : ℕ) : ℝ) + 1) ^ 2
      set S := ∑ j ∈ Finset.Ico M (M + k), x ^ 2 / ((j : ℝ) + 1) ^ 2
      set P := ∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)
      have ha_nonneg : 0 ≤ a := by positivity
      have ha_le1 : a ≤ 1 := by
        have hlt : x < ((M + k : ℕ) : ℝ) + 1 := by push_cast; linarith
        have hsq : x ^ 2 ≤ (((M + k : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
        exact (div_le_one (by positivity)).2 hsq
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
  have hsum_ub : ∀ k : ℕ, ∑ j ∈ Finset.Ico M (M + k), x ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ x ^ 2 / (M : ℝ) := by
    intro k
    calc ∑ j ∈ Finset.Ico M (M + k), x ^ 2 / ((j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.Ico M (M + k), x ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
          have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hM_pos hjM)
          have h1 : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          have h2 : 1 / ((j : ℝ) * ((j : ℝ) + 1)) = 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
            field_simp [hjpos.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
            ring
          rw [← h2, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
      _ = x ^ 2 * ∑ j ∈ Finset.Ico M (M + k), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = x ^ 2 * (1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ)) := by
          congr 1
          induction k with
          | zero => simp
          | succ k ih =>
            have hsplit : Finset.Ico M (M + (k + 1)) = insert (M + k) (Finset.Ico M (M + k)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih]
            push_cast; ring
      _ ≤ x ^ 2 / (M : ℝ) := by
          have : 0 ≤ 1 / ((M + k : ℕ) : ℝ) := by positivity
          have : x ^ 2 * (1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ)) =
              x ^ 2 / (M : ℝ) - x ^ 2 * (1 / ((M + k : ℕ) : ℝ)) := by ring
          rw [this]
          nlinarith [sq_nonneg x]
  have htail_ge_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    intro k
    linarith [hprod_lb k, hsum_ub k, hM_sum]
  let head := ∏ j ∈ Finset.range M, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)
  have hhead_ne : head ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx_ne j
  have hlim_abs : |head| * (1 / 2) ≤ |eulerProdLimit x| := by
    have hlim := (coupled2_eulerProd_tendsto x).abs
    rw [← tendsto_add_atTop_iff_nat M] at hlim
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun k _ => ?_⟩)
    rw [add_comm, eulerProd2_state]
    dsimp
    have hsplit : ∏ j ∈ Finset.range (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) =
        head * ∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
      dsimp [head]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, abs_mul]
    have hpos := htail_ge_half k
    rw [abs_of_nonneg (le_trans (by norm_num) hpos)]
    exact mul_le_mul_of_nonneg_left hpos (abs_nonneg head)
  intro h0
  rw [h0, abs_zero] at hlim_abs
  have : 0 < |head| := abs_pos.2 hhead_ne
  linarith

lemma eulerProdLimit_continuous_at_pos_nat (n : ℕ) (hn : 1 ≤ n) :
    ContinuousAt eulerProdLimit (n : ℝ) := by
  rw [ContinuousAt, eulerProdLimit_nat_zero n hn]
  let M : ℕ := n + 2
  let head : ℝ → ℝ := fun x => ∏ j ∈ Finset.range M, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)
  have hhead_cont : Continuous head := by
    apply continuous_finsetProd
    intro j _
    exact continuous_const.sub ((continuous_pow 2).div_const _)
  have hhead_zero : head (n : ℝ) = 0 := by
    apply Finset.prod_eq_zero (i := n - 1)
    · exact Finset.mem_range.mpr (by omega)
    · have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rw [hcast, div_self (by positivity : ((n : ℝ) ^ 2) ≠ 0), sub_self]
  have hbound : ∀ x, |x - (n : ℝ)| ≤ 1 / 2 → |eulerProdLimit x| ≤ |head x| := by
    intro x hx
    have hx_le : |x| ≤ (n : ℝ) + 1 := by
      have h1 := abs_sub_abs_le_abs_sub x (n : ℝ)
      have hn0 : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      linarith
    have hlim := (coupled2_eulerProd_tendsto x).abs
    rw [← tendsto_add_atTop_iff_nat M] at hlim
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨0, fun k _ => ?_⟩)
    rw [add_comm, eulerProd2_state]
    dsimp
    have hsplit : ∏ j ∈ Finset.range (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) =
        head x * ∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
      dsimp [head]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, abs_mul]
    have htail_le1 : |∏ j ∈ Finset.Ico M (M + k), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)| ≤ 1 := by
      rw [Finset.abs_prod]
      have hterm_le : ∀ j ∈ Finset.Ico M (M + k), |1 - x ^ 2 / ((j : ℝ) + 1) ^ 2| ≤ 1 := by
        intro j hj
        have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
        have hlt : |x| < (j : ℝ) + 1 := by
          have : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hjM
          dsimp [M] at this; push_cast at this; linarith
        have hsq : x ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
        have hdiv_nonneg : 0 ≤ x ^ 2 / ((j : ℝ) + 1) ^ 2 := by positivity
        have hdiv_le1 : x ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := ((div_lt_one (by positivity)).2 hsq).le
        rw [abs_of_nonneg (by linarith)]
        linarith
      revert hterm_le
      refine Finset.induction_on (Finset.Ico M (M + k)) (fun _ => by simp) (fun a s ha ih hterm_le => ?_)
      rw [Finset.prod_insert ha]
      have ha1 : |1 - x ^ 2 / ((a : ℝ) + 1) ^ 2| ≤ 1 := hterm_le a (Finset.mem_insert_self a s)
      have hs1 : ∏ j ∈ s, |1 - x ^ 2 / ((j : ℝ) + 1) ^ 2| ≤ 1 :=
        ih (fun j hj => hterm_le j (Finset.mem_insert_of_mem hj))
      have hs0 : 0 ≤ ∏ j ∈ s, |1 - x ^ 2 / ((j : ℝ) + 1) ^ 2| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      nlinarith [abs_nonneg (1 - x ^ 2 / ((a : ℝ) + 1) ^ 2)]
    exact mul_le_of_le_one_right (abs_nonneg _) htail_le1
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hcont0 : Tendsto (fun x => |head x|) (𝓝 (n : ℝ)) (𝓝 0) := by
    simpa [hhead_zero] using (hhead_cont.abs.tendsto (n : ℝ))
  rw [Metric.tendsto_nhds_nhds] at hcont0
  obtain ⟨δ, hδpos, hδ⟩ := hcont0 ε hε
  refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hx1 : |x - (n : ℝ)| ≤ 1 / 2 := by
    rw [Real.dist_eq] at hx; linarith [min_le_right δ (1 / 2)]
  have hx2 : dist x (n : ℝ) < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have h3 := hδ hx2
  rw [Real.dist_eq, sub_zero, abs_abs] at h3
  exact lt_of_le_of_lt (hbound x hx1) h3

lemma evalBiv_continuous (R : Polynomial (Polynomial ℝ)) :
    Continuous (fun p : ℝ × ℝ => evalBiv R p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => evalBiv R p.1 p.2) =
      fun p => ∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i).eval p.1 * p.2 ^ i := by
    funext p
    unfold evalBiv
    rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.coeff_map]
  rw [h]
  apply continuous_finsetSum
  intro i _
  exact ((R.coeff i).continuous.comp continuous_fst).mul ((continuous_pow i).comp continuous_snd)

/-- Priority 2 (supplied, m = 2): `eulerProdLimit` (the limit of the 2-variable coupled rational
system `eulerProd2Step`) is **NOT algebraic** on `ℝ`.
Thus m = 2 strictly escapes the m = 1 algebraic barrier. -/
theorem coupled2_eulerProd_not_algebraic :
    ¬ ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x : ℝ, evalBiv R x (eulerProdLimit x) = 0 := by
  have haux : ∀ d : ℕ, ∀ R : Polynomial (Polynomial ℝ), R.natDegree ≤ d → R ≠ 0 →
      ¬ (∀ x : ℝ, 0 < x → (∀ j : ℕ, x ≠ (j : ℝ) + 1) → evalBiv R x (eulerProdLimit x) = 0) := by
    intro d
    induction d with
    | zero =>
      intro R hd hR hvan
      have hR0 : R = Polynomial.C (R.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      have hp0 : R.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hR0; exact hR hR0
      have hpvan : ∀ n : ℕ, (R.coeff 0).eval ((n : ℝ) + 1 / 2) = 0 := fun n => by
        have hnot : ∀ j : ℕ, (n : ℝ) + 1 / 2 ≠ (j : ℝ) + 1 := by
          intro j heq
          have h2 : (2 * n + 1 : ℕ) = 2 * (j + 1) := by
            have : (2 * (n : ℝ) + 1) = 2 * ((j : ℝ) + 1) := by linarith
            exact_mod_cast this
          omega
        have h1 := hvan ((n : ℝ) + 1 / 2) (by positivity) hnot
        rw [hR0, evalBiv, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at h1
        exact h1
      have hinf : Set.Infinite {x : ℝ | (R.coeff 0).eval x = 0} :=
        Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ) + 1 / 2)
          (fun a b h => by exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))) hpvan
      have hfin : {x : ℝ | (R.coeff 0).eval x = 0}.Finite :=
        (R.coeff 0).roots.toFinset.finite_toSet.subset fun x hx => by
          simpa [Polynomial.mem_roots hp0, Polynomial.IsRoot.def] using hx
      exact hinf hfin
    | succ d ih =>
      intro R hd hR hvan
      by_cases h0 : R.coeff 0 = 0
      · obtain ⟨Q, hRQ⟩ : Polynomial.X ∣ R := by rw [Polynomial.X_dvd_iff]; exact h0
        have hQne : Q ≠ 0 := by intro h; rw [h, mul_zero] at hRQ; exact hR hRQ
        have hQdeg : Q.natDegree ≤ d := by
          have := Polynomial.natDegree_X_mul hQne
          rw [← hRQ] at this
          omega
        refine ih Q hQdeg hQne fun x hxpos hnot => ?_
        have h1 := hvan x hxpos hnot
        rw [hRQ, evalBiv_mul, evalBiv_X] at h1
        exact (mul_eq_zero.mp h1).resolve_left (eulerProdLimit_ne_zero_of_not_nat x hxpos hnot)
      · have hpvan : ∀ n : ℕ, 1 ≤ n → (R.coeff 0).eval (n : ℝ) = 0 := by
          intro n hn
          let seq : ℕ → ℝ := fun k => (n : ℝ) + 1 / ((k : ℝ) + 2)
          have hseq_lim : Tendsto seq atTop (𝓝 (n : ℝ)) := by
            have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
              have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
              exact h1.congr fun k => (one_div _).symm
            simpa [seq] using (tendsto_const_nhds (x := (n : ℝ))).add hinv
          have hpair : Tendsto (fun k => (seq k, eulerProdLimit (seq k))) atTop
              (𝓝 ((n : ℝ), eulerProdLimit (n : ℝ))) :=
            hseq_lim.prodMk_nhds ((eulerProdLimit_continuous_at_pos_nat n hn).tendsto.comp hseq_lim)
          have hev_lim : Tendsto (fun k => evalBiv R (seq k) (eulerProdLimit (seq k))) atTop
              (𝓝 (evalBiv R (n : ℝ) (eulerProdLimit (n : ℝ)))) :=
            ((evalBiv_continuous R).tendsto _).comp hpair
          have hev_zero : ∀ k : ℕ, evalBiv R (seq k) (eulerProdLimit (seq k)) = 0 := by
            intro k
            refine hvan (seq k) (by dsimp [seq]; positivity) (fun j heq => ?_)
            dsimp [seq] at heq
            have hfrac_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            have hfrac_lt1 : 1 / ((k : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            have hj_gt : (n : ℝ) < (j : ℝ) + 1 := by linarith
            have hj_lt : (j : ℝ) + 1 < (n : ℝ) + 1 := by linarith
            have hnat1 : n < j + 1 := by exact_mod_cast hj_gt
            have hnat2 : j + 1 < n + 1 := by exact_mod_cast hj_lt
            omega
          have hzero : evalBiv R (n : ℝ) (eulerProdLimit (n : ℝ)) = 0 :=
            tendsto_nhds_unique hev_lim (tendsto_const_nhds.congr fun k => (hev_zero k).symm)
          rw [eulerProdLimit_nat_zero n hn] at hzero
          unfold evalBiv at hzero
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hzero
          exact hzero
        have hinf : Set.Infinite {x : ℝ | (R.coeff 0).eval x = 0} :=
          Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
            (fun a b h => by
              dsimp at h
              have : a + 1 = b + 1 := by exact_mod_cast h
              omega)
            (fun n => hpvan (n + 1) (by omega))
        have hfin : {x : ℝ | (R.coeff 0).eval x = 0}.Finite :=
          (R.coeff 0).roots.toFinset.finite_toSet.subset fun x hx => by
            simpa [Polynomial.mem_roots h0, Polynomial.IsRoot.def] using hx
        exact hinf hfin
  rintro ⟨R, hR, hvan⟩
  exact haux R.natDegree R le_rfl hR fun x _ _ => hvan x


-- ============================================================================
-- Partial-function routes for arcsin and arccos (refusal outside [-1, 1])
-- ============================================================================

/-- Partial real square root: refuses negative inputs. This is the partial `sqrt` of
`OperatorMapDomains.rt`; it is defined here so this file does not depend on that module. -/
noncomputable def partialSqrt (t : ℝ) : Option ℝ :=
  if 0 ≤ t then some (Real.sqrt t) else none

/-- The whole arcsin route as a partial function:
`2 * arctan(x / (1 + sqrt(1 - x^2)))`, with `sqrt` partial and division refusing a zero denominator. -/
noncomputable def arcsinPartialRoute (x : ℝ) : Option ℝ :=
  (partialSqrt (1 - x * x)).bind fun s =>
    if 1 + s = 0 then none else some (2 * Real.arctan (x / (1 + s)))

/-- The arcsin partial route returns `Real.arcsin x` exactly on `[-1, 1]` and refuses outside it. -/
theorem arcsin_partial_route_exact (x : ℝ) :
    (x ∈ Set.Icc (-1 : ℝ) 1 → arcsinPartialRoute x = some (Real.arcsin x)) ∧
    (x ∉ Set.Icc (-1 : ℝ) 1 → arcsinPartialRoute x = none) := by
  constructor
  · intro hx
    have hnn : 0 ≤ 1 - x * x := (arcsin_domain_iff x).2 hx
    have hs : 1 ≤ 1 + Real.sqrt (1 - x * x) := arcsin_comp_denom_pos x
    have hne : 1 + Real.sqrt (1 - x * x) ≠ 0 := by linarith
    simp [arcsinPartialRoute, partialSqrt, hnn, hne, arcsin_via_arctan_sqrt_strict x hx]
  · intro hx
    have hneg : ¬ 0 ≤ 1 - x * x := fun h => hx ((arcsin_domain_iff x).1 h)
    simp [arcsinPartialRoute, partialSqrt, hneg]

/-- The whole arccos route `arcsin(1) - arcsin(x)` as a partial function, using the partial arcsin route. -/
noncomputable def arccosPartialRoute (x : ℝ) : Option ℝ :=
  (arcsinPartialRoute x).map fun y => Real.arcsin 1 - y

/-- The arccos partial route returns `Real.arccos x` exactly on `[-1, 1]` and refuses outside it. -/
theorem arccos_partial_route_exact (x : ℝ) :
    (x ∈ Set.Icc (-1 : ℝ) 1 → arccosPartialRoute x = some (Real.arccos x)) ∧
    (x ∉ Set.Icc (-1 : ℝ) 1 → arccosPartialRoute x = none) := by
  obtain ⟨hin, hout⟩ := arcsin_partial_route_exact x
  constructor
  · intro hx
    simp only [arccosPartialRoute, hin hx, Option.map_some]
    rw [arccos_via_arcsin_strict x]
  · intro hx
    simp [arccosPartialRoute, hout hx]

/-- Alternative arccos route `2 * arctan(1) - arcsin(x)` as a partial function. -/
noncomputable def arccosPartialRouteAlt (x : ℝ) : Option ℝ :=
  (arcsinPartialRoute x).map fun y => 2 * Real.arctan 1 - y

theorem arccos_partial_route_alt_exact (x : ℝ) :
    (x ∈ Set.Icc (-1 : ℝ) 1 → arccosPartialRouteAlt x = some (Real.arccos x)) ∧
    (x ∉ Set.Icc (-1 : ℝ) 1 → arccosPartialRouteAlt x = none) := by
  obtain ⟨hin, hout⟩ := arcsin_partial_route_exact x
  constructor
  · intro hx
    simp only [arccosPartialRouteAlt, hin hx, Option.map_some]
    rw [arccos_via_arctan_arcsin_strict x]
  · intro hx
    simp [arccosPartialRouteAlt, hout hx]

end OperatorMapStage6
