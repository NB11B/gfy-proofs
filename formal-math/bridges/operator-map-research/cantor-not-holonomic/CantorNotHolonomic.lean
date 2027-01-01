import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Impossibility Proof: Cantor Moments Are Not P-Recursive (EGF Is Not D-Finite)

We formalize:
1. Exact Cantor moments `cantorMoment : ℕ → ℚ`, bounds `0 ≤ μ_n ≤ 1`, exact values,
   and the OGF Möbius coefficient identity.
2. Exact 3-exponent identity used in the mixed `ℂ[n, 3^n, 3^{-n}]` extension.
3. The entire Cantor EGF `cantorEGF : ℂ → ℂ`, its functional equation
   `Φ(x) = ((1 + exp(2x/3))/2) * Φ(x/3)`, and finite-product iteration.
4. Unbounded zero multiplicities at `z_r = 3^r * π * i / 2`: `iteratedDeriv m Φ (z_r) = 0`
   for all `m < r`.
5. Main theorem `cantorEGF_not_D_finite`: `Φ` satisfies no nontrivial homogeneous linear ODE
   with polynomial coefficients over `ℂ`.
-/

namespace CantorNotHolonomic

open scoped BigOperators Topology
open Complex

/-! ## Section 1: Exact Cantor Moments, Bounds, and OGF Möbius Identity -/

/-- The exact moments `μ_n = ∫_0^1 t^n dμ_C(t)` of the Cantor measure, defined by the
self-similar recurrence `(2 * 3^n - 2) μ_n = ∑_{k < n} C(n, k) 2^{n-k} μ_k`, `μ_0 = 1`. -/
def cantorMoment : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (∑ k : Fin (n + 1),
      ((n + 1).choose k.1 : ℚ) * (2 : ℚ) ^ (n + 1 - k.1) * cantorMoment k.1) /
      (2 * (3 : ℚ) ^ (n + 1) - 2)

lemma cantorMoment_zero : cantorMoment 0 = 1 := by simp [cantorMoment]

lemma denom_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℚ) < 2 * (3 : ℚ) ^ n - 2 := by
  have h3 : (3 : ℚ) ^ 1 ≤ (3 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

lemma denom_ne_zero (n : ℕ) (hn : 1 ≤ n) : (2 * (3 : ℚ) ^ n - 2) ≠ 0 :=
  ne_of_gt (denom_pos n hn)

/-- Exact Cantor moment recurrence for all `n ≥ 1`. -/
theorem cantorMoment_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (2 * (3 : ℚ) ^ n - 2) * cantorMoment n =
      ∑ k ∈ Finset.range n, (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) * cantorMoment k := by
  cases n with
  | zero => omega
  | succ m =>
    rw [cantorMoment, mul_div_cancel₀ _ (denom_ne_zero (m + 1) (by omega))]
    exact Fin.sum_univ_eq_sum_range
      (fun k => ((m + 1).choose k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k) (m + 1)

/-- Full-sum form of the Cantor moment recurrence, valid for all `n : ℕ` (including `n = 0`):
`2 * 3^n * μ_n = μ_n + ∑_{k=0}^n C(n, k) 2^{n-k} μ_k`. -/
theorem cantorMoment_full_recurrence (n : ℕ) :
    2 * (3 : ℚ) ^ n * cantorMoment n =
      cantorMoment n +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) * cantorMoment k := by
  cases n with
  | zero => simp [cantorMoment_zero]; ring
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
      one_mul]
    have h := cantorMoment_recurrence (m + 1) (by omega)
    linarith

/-- Coefficient-level OGF Möbius functional equation:
`F(x) = (1/2) F(x/3) + (1/2) * (3/(3 - 2x)) * F(x/(3 - 2x))`. -/
theorem cantorMoment_mobius_coeff (n : ℕ) :
    cantorMoment n =
      (1 / 2 : ℚ) * (1 / 3 : ℚ) ^ n * cantorMoment n +
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) * (1 / 3 : ℚ) ^ n * cantorMoment k := by
  have h := cantorMoment_full_recurrence n
  have h3 : ((3 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) * (1 / 3 : ℚ) ^ n * cantorMoment k =
      (1 / 3 : ℚ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) * cantorMoment k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, one_div_pow]
  field_simp [h3]
  linarith

theorem cantorMoment_one : cantorMoment 1 = 1 / 2 := by
  have h := cantorMoment_recurrence 1 (by omega)
  simp [cantorMoment_zero] at h
  linarith

theorem cantorMoment_two : cantorMoment 2 = 3 / 8 := by
  have h := cantorMoment_recurrence 2 (by omega)
  simp [Finset.sum_range_succ, cantorMoment_zero, cantorMoment_one] at h
  linarith

theorem cantorMoment_three : cantorMoment 3 = 5 / 16 := by
  have h := cantorMoment_recurrence 3 (by omega)
  simp [Finset.sum_range_succ, cantorMoment_zero, cantorMoment_one, cantorMoment_two] at h
  linarith

lemma sum_choose_two_pow_lt (n : ℕ) :
    ∑ k ∈ Finset.range n, (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) = (3 : ℚ) ^ n - 1 := by
  have h := add_pow (1 : ℚ) (2 : ℚ) n
  have h3 : (1 : ℚ) + 2 = 3 := by norm_num
  rw [h3, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self] at h
  simp only [one_pow, one_mul, pow_zero, Nat.cast_one, mul_one] at h
  have hrew :
      ∑ k ∈ Finset.range n, (n.choose k : ℚ) * (2 : ℚ) ^ (n - k) =
      ∑ k ∈ Finset.range n, (2 : ℚ) ^ (n - k) * (n.choose k : ℚ) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Nonnegativity and upper bound `0 ≤ μ_n ≤ 1` for all `n : ℕ`. -/
theorem cantorMoment_bounds (n : ℕ) : 0 ≤ cantorMoment n ∧ cantorMoment n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [cantorMoment_zero]
    | succ m =>
      have hpos := denom_pos (m + 1) (by omega)
      have hrec := cantorMoment_recurrence (m + 1) (by omega)
      have hlow : (0 : ℚ) ≤
          ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk' : k < m + 1 := Finset.mem_range.mp hk
        have hμ := (ih k hk').1
        positivity
      have hhigh :
          ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k ≤
          (3 : ℚ) ^ (m + 1) - 1 := by
        calc
          ∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k
            ≤ ∑ k ∈ Finset.range (m + 1),
                ((m + 1).choose k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * 1 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk' : k < m + 1 := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (ih k hk').2 (by positivity)
          _ = (3 : ℚ) ^ (m + 1) - 1 := by
              simp only [mul_one]
              exact sum_choose_two_pow_lt (m + 1)
      have h3ge : (1 : ℚ) ≤ (3 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      constructor
      · nlinarith
      · nlinarith

lemma cantorMoment_nonneg (n : ℕ) : 0 ≤ cantorMoment n := (cantorMoment_bounds n).1
lemma cantorMoment_le_one (n : ℕ) : cantorMoment n ≤ 1 := (cantorMoment_bounds n).2

/-! ## Section 2: Exact 3-Exponent Identity (for Mixed `ℂ[n, 3^n, 3^{-n}]` Extension) -/

/-- Exact rational exponent identity showing the `t * r` cross-terms cancel in the
leading Taylor coefficient of `Φ^{(k)}(3^{-t}(z_r + u))` when `t + k = M`. -/
theorem three_exponent_identity (r t M : ℚ) :
    -((r - t) * (r - t + 1)) / 2 - t * (r - M) =
      -(r ^ 2 + r) / 2 + t * M - t * (t - 1) / 2 := by
  ring

/-! ## Section 3: The Entire Cantor EGF `Φ(x)` and Its Functional Equation -/

/-- The `n`-th Taylor coefficient of the Cantor EGF: `a_n = μ_n / n!`. -/
noncomputable def cantorCoeff (n : ℕ) : ℂ :=
  (cantorMoment n : ℂ) / (n.factorial : ℂ)

/-- The exponential generating function `Φ(x) = ∑_{n=0}^∞ (μ_n / n!) x^n` on `ℂ`. -/
noncomputable def cantorEGF (x : ℂ) : ℂ :=
  ∑' n : ℕ, cantorCoeff n * x ^ n

lemma norm_cantorCoeff_le (n : ℕ) : ‖cantorCoeff n‖ ≤ 1 / (n.factorial : ℝ) := by
  rw [cantorCoeff, norm_div, Complex.norm_ratCast, Complex.norm_natCast]
  have h0 : (0 : ℝ) ≤ (cantorMoment n : ℝ) := by exact_mod_cast cantorMoment_nonneg n
  have h1 : (cantorMoment n : ℝ) ≤ 1 := by exact_mod_cast cantorMoment_le_one n
  rw [abs_of_nonneg h0]
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

lemma cantorEGF_summable_norm (x : ℂ) : Summable fun n : ℕ => ‖cantorCoeff n * x ^ n‖ := by
  have hdom : Summable fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖x‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
  rw [norm_mul, norm_pow]
  calc
    ‖cantorCoeff n‖ * ‖x‖ ^ n ≤ (1 / (n.factorial : ℝ)) * ‖x‖ ^ n :=
      mul_le_mul_of_nonneg_right (norm_cantorCoeff_le n) (pow_nonneg (norm_nonneg _) _)
    _ = ‖x‖ ^ n / (n.factorial : ℝ) := by ring

lemma cantorEGF_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall cantorEGF (FormalMultilinearSeries.ofScalars ℂ cantorCoeff) 0 ⊤ := by
  refine ⟨?_, ENNReal.zero_lt_top, ?_⟩
  · refine ge_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
    refine FormalMultilinearSeries.le_radius_of_bound _ (Real.exp (r : ℝ)) fun n => ?_
    have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ cantorCoeff n‖ ≤ ‖cantorCoeff n‖ := by
      rw [FormalMultilinearSeries.ofScalars, norm_smul]
      have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ 1 :=
        ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => by
          simp [List.prod_ofFn]
      calc
        ‖cantorCoeff n‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖
          ≤ ‖cantorCoeff n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖cantorCoeff n‖ := mul_one _
    calc
      ‖FormalMultilinearSeries.ofScalars ℂ cantorCoeff n‖ * (r : ℝ) ^ n
        ≤ (1 / (n.factorial : ℝ)) * (r : ℝ) ^ n :=
          mul_le_mul (hnorm.trans (norm_cantorCoeff_le n)) le_rfl (pow_nonneg r.coe_nonneg n)
            (by positivity)
      _ = (r : ℝ) ^ n / (n.factorial : ℝ) := by ring
      _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) r.coe_nonneg n
  · intro y _
    have hsum : HasSum (fun n : ℕ => cantorCoeff n * y ^ n) (cantorEGF y) :=
      (cantorEGF_summable_norm y).of_norm.hasSum
    simpa [FormalMultilinearSeries.ofScalars, List.prod_ofFn, zero_add] using hsum

/-- `cantorEGF` is an entire analytic function on `ℂ`. -/
theorem cantorEGF_analyticOnNhd : AnalyticOnNhd ℂ cantorEGF Set.univ := fun z _ =>
  cantorEGF_hasFPowerSeriesOnBall.analyticAt_of_mem (by simp)

/-- `Φ(0) = μ_0 = 1`. -/
theorem cantorEGF_zero : cantorEGF 0 = 1 := by
  rw [cantorEGF, tsum_eq_single 0]
  · simp [cantorCoeff, cantorMoment_zero]
  · intro n hn
    simp [zero_pow hn]

/-- Exact functional equation for the Cantor EGF on all of `ℂ`:
`Φ(x) = ((1 + exp(2x/3)) / 2) * Φ(x/3)`. -/
theorem cantorEGF_functional_eq (x : ℂ) :
    cantorEGF x = ((1 + Complex.exp (2 * x / 3)) / 2) * cantorEGF (x / 3) := by
  have hexp_eq : Complex.exp (2 * x / 3) = ∑' n : ℕ, (2 * x / 3) ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsumm_exp : Summable fun n : ℕ => ‖(2 * x / 3) ^ n / (n.factorial : ℂ)‖ := by
    have hdom := Real.summable_pow_div_factorial ‖2 * x / 3‖
    refine hdom.congr fun n => ?_
    simp only [norm_div, norm_pow, Complex.norm_natCast]
  have hsumm_phi : Summable fun n : ℕ => ‖cantorCoeff n * (x / 3) ^ n‖ :=
    cantorEGF_summable_norm (x / 3)
  have hprod :
      Complex.exp (2 * x / 3) * cantorEGF (x / 3) =
        ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
          ((2 * x / 3) ^ kl.1 / (kl.1.factorial : ℂ)) * (cantorCoeff kl.2 * (x / 3) ^ kl.2) := by
    rw [hexp_eq, cantorEGF]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumm_exp hsumm_phi
  have hanti : ∀ n : ℕ,
      ∑ kl ∈ Finset.antidiagonal n,
        ((2 * x / 3) ^ kl.1 / (kl.1.factorial : ℂ)) * (cantorCoeff kl.2 * (x / 3) ^ kl.2) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (2 : ℂ) ^ (n - k) * (cantorMoment k : ℂ)) /
          ((3 : ℂ) ^ n * (n.factorial : ℂ)) * x ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((2 * x / 3) ^ a / (a.factorial : ℂ)) * (cantorCoeff b * (x / 3) ^ b))]
    rw [← Finset.sum_flip]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_sub_self hk']
    have hfac : (n.choose k : ℂ) * ((n - k).factorial : ℂ) * (k.factorial : ℂ) = (n.factorial : ℂ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hk'
      have hnat' : n.choose k * (n - k).factorial * k.factorial = n.factorial := by
        linarith [mul_comm (k.factorial) ((n - k).factorial),
          mul_assoc (n.choose k) (k.factorial) ((n - k).factorial),
          mul_assoc (n.choose k) ((n - k).factorial) (k.factorial)]
      exact_mod_cast hnat'
    have hne1 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3p : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hpow : x ^ (n - k) * x ^ k = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hk']
    have hpow3 : (3 : ℂ) ^ (n - k) * (3 : ℂ) ^ k = (3 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk']
    simp only [cantorCoeff, div_pow, mul_pow]
    field_simp [hne1, hne2, hne3, hne3p]
    rw [← hfac, ← hpow, ← hpow3]
    ring
  have hterm : ∀ n : ℕ,
      (2 : ℂ) * (cantorCoeff n * x ^ n) =
        cantorCoeff n * (x / 3) ^ n +
        ∑ kl ∈ Finset.antidiagonal n,
          ((2 * x / 3) ^ kl.1 / (kl.1.factorial : ℂ)) * (cantorCoeff kl.2 * (x / 3) ^ kl.2) := by
    intro n
    rw [hanti n]
    have hrec_q := cantorMoment_full_recurrence n
    have hrec_c :
        (2 : ℂ) * (3 : ℂ) ^ n * (cantorMoment n : ℂ) =
          (cantorMoment n : ℂ) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * (2 : ℂ) ^ (n - k) * (cantorMoment k : ℂ) := by
      exact_mod_cast hrec_q
    have hne_f : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_3 : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [cantorCoeff, div_pow]
    field_simp [hne_f, hne_3]
    linear_combination x ^ n * hrec_c
  have hsumm_anti : Summable fun n : ℕ =>
      ∑ kl ∈ Finset.antidiagonal n,
        ((2 * x / 3) ^ kl.1 / (kl.1.factorial : ℂ)) * (cantorCoeff kl.2 * (x / 3) ^ kl.2) := by
    have h2 : Summable fun n : ℕ => (2 : ℂ) * (cantorCoeff n * x ^ n) :=
      ((cantorEGF_summable_norm x).of_norm).mul_left 2
    have h1 : Summable fun n : ℕ => cantorCoeff n * (x / 3) ^ n := hsumm_phi.of_norm
    refine (h2.sub h1).congr fun n => ?_
    exact (eq_sub_of_add_eq' (hterm n).symm).symm
  have h2phi : (2 : ℂ) * cantorEGF x = cantorEGF (x / 3) + Complex.exp (2 * x / 3) * cantorEGF (x / 3) := by
    rw [hprod, cantorEGF, cantorEGF, ← tsum_mul_left, ← Summable.tsum_add hsumm_phi.of_norm hsumm_anti]
    exact tsum_congr hterm
  linear_combination h2phi / 2

/-- The `k`-th exponential factor `f_k(x) = (1 + exp(2x / 3^{k+1})) / 2`. -/
noncomputable def cantorFactor (k : ℕ) (x : ℂ) : ℂ :=
  (1 + Complex.exp (2 * x / (3 : ℂ) ^ (k + 1))) / 2

lemma cantorFactor_analyticAt (k : ℕ) (z : ℂ) : AnalyticAt ℂ (cantorFactor k) z := by
  unfold cantorFactor
  have hlin : AnalyticAt ℂ (fun x : ℂ => 2 * x / (3 : ℂ) ^ (k + 1)) z :=
    ((analyticAt_const.mul analyticAt_id).div analyticAt_const (pow_ne_zero _ (by norm_num)))
  exact (analyticAt_const.add (hlin.cexp)).div analyticAt_const (by norm_num)

lemma prod_cantorFactor_analyticAt (s : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun x => ∏ k ∈ Finset.range s, cantorFactor k x) z := by
  induction s with
  | zero => simpa using analyticAt_const
  | succ t iht =>
    have h : (fun x => ∏ k ∈ Finset.range (t + 1), cantorFactor k x) =
        (fun x => (∏ k ∈ Finset.range t, cantorFactor k x) * cantorFactor t x) := by
      ext x; simp [Finset.prod_range_succ]
    rw [h]
    exact iht.mul (cantorFactor_analyticAt t z)

/-- Finite-product iteration of the Cantor EGF functional equation:
`Φ(x) = (∏_{k=0}^{r-1} (1 + exp(2x / 3^{k+1})) / 2) * Φ(x / 3^r)`. -/
theorem cantorEGF_finite_product (r : ℕ) :
    ∀ x : ℂ, cantorEGF x =
      (∏ k ∈ Finset.range r, cantorFactor k x) * cantorEGF (x / (3 : ℂ) ^ r) := by
  induction r with
  | zero =>
    intro x
    simp
  | succ r ih =>
    intro x
    rw [ih x, cantorEGF_functional_eq (x / (3 : ℂ) ^ r), Finset.prod_range_succ]
    have harg1 : 2 * (x / (3 : ℂ) ^ r) / 3 = 2 * x / (3 : ℂ) ^ (r + 1) := by
      rw [pow_succ]; ring
    have harg2 : x / (3 : ℂ) ^ r / 3 = x / (3 : ℂ) ^ (r + 1) := by
      rw [pow_succ]; ring
    rw [harg1, harg2]
    unfold cantorFactor
    ring

/-! ## Section 4: Unbounded Zero Multiplicities at `z_r = 3^r * π * i / 2` -/

/-- The sequence of high-multiplicity zeros `z_r = 3^r * π * i / 2`. -/
noncomputable def zZero (r : ℕ) : ℂ :=
  (3 : ℂ) ^ r * (Real.pi : ℂ) * Complex.I / 2

lemma zZero_injective : Function.Injective zZero := by
  intro r₁ r₂ h
  have him : (zZero r₁).im = (zZero r₂).im := congrArg Complex.im h
  simp only [zZero, div_ofNat_im, mul_I_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at him
  have hre : ((3 : ℂ) ^ r₁).re = (3 : ℝ) ^ r₁ := by norm_cast
  have hre2 : ((3 : ℂ) ^ r₂).re = (3 : ℝ) ^ r₂ := by norm_cast
  rw [hre, hre2] at him
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hpow : (3 : ℝ) ^ r₁ = (3 : ℝ) ^ r₂ := by
    have : (3 : ℝ) ^ r₁ * Real.pi = (3 : ℝ) ^ r₂ * Real.pi := by linarith
    exact mul_right_cancel₀ hpi this
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by exact_mod_cast hpow)

/-- For every `k < r`, the `k`-th factor vanishes at `z_r`. -/
theorem cantorFactor_eq_zero {r k : ℕ} (hk : k < r) : cantorFactor k (zZero r) = 0 := by
  unfold cantorFactor zZero
  have hpow_eq : (3 : ℂ) ^ r / (3 : ℂ) ^ (k + 1) = (3 : ℂ) ^ (r - (k + 1)) := by
    have hle : k + 1 ≤ r := hk
    have hne : ((3 : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_iff hne, ← pow_add, Nat.sub_add_cancel hle]
  have harg :
      2 * ((3 : ℂ) ^ r * (Real.pi : ℂ) * Complex.I / 2) / (3 : ℂ) ^ (k + 1) =
        ((3 ^ (r - (k + 1)) : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have : 2 * ((3 : ℂ) ^ r * (Real.pi : ℂ) * Complex.I / 2) / (3 : ℂ) ^ (k + 1) =
        ((3 : ℂ) ^ r / (3 : ℂ) ^ (k + 1)) * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [this, hpow_eq]
    norm_cast
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hodd : Odd (3 ^ (r - (k + 1))) := Odd.pow (by decide : Odd 3)
  rw [hodd.neg_one_pow]
  norm_num

/-- Every factor `k < r` has analytic order at least `1` at `z_r`. -/
lemma cantorFactor_analyticOrderAt_ge_one {r k : ℕ} (hk : k < r) :
    ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (cantorFactor k) (zZero r) := by
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (cantorFactor_analyticAt k (zZero r))]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using cantorFactor_eq_zero hk

/-- Product of the first `r` factors has analytic order at least `r` at `z_r`. -/
lemma prod_cantorFactor_analyticOrderAt_ge (r : ℕ) :
    ∀ s ≤ r, (s : ℕ∞) ≤ analyticOrderAt (fun x => ∏ k ∈ Finset.range s, cantorFactor k x) (zZero r) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp
  | succ s ih =>
    intro hs
    have hprod_eq : (fun x => ∏ k ∈ Finset.range (s + 1), cantorFactor k x) =
        (fun x => ∏ k ∈ Finset.range s, cantorFactor k x) * cantorFactor s := by
      ext x; simp [Finset.prod_range_succ]
    rw [hprod_eq]
    have ha1 := prod_cantorFactor_analyticAt s (zZero r)
    have ha2 := cantorFactor_analyticAt s (zZero r)
    rw [analyticOrderAt_mul ha1 ha2]
    have h1 := ih (by omega)
    have h2 := cantorFactor_analyticOrderAt_ge_one (show s < r by omega)
    push_cast
    exact add_le_add h1 h2

/-- `Φ` has analytic order at least `r` at `z_r = 3^r * π * i / 2`. -/
theorem cantorEGF_analyticOrderAt_ge (r : ℕ) :
    (r : ℕ∞) ≤ analyticOrderAt cantorEGF (zZero r) := by
  have heq : cantorEGF =
      (fun x => ∏ k ∈ Finset.range r, cantorFactor k x) *
      (fun x => cantorEGF (x / (3 : ℂ) ^ r)) := by
    ext x
    exact cantorEGF_finite_product r x
  rw [heq]
  have ha1 := prod_cantorFactor_analyticAt r (zZero r)
  have hdiv : AnalyticAt ℂ (fun x : ℂ => x / (3 : ℂ) ^ r) (zZero r) :=
    analyticAt_id.div analyticAt_const (pow_ne_zero _ (by norm_num))
  have ha2 : AnalyticAt ℂ (fun x : ℂ => cantorEGF (x / (3 : ℂ) ^ r)) (zZero r) :=
    (cantorEGF_analyticOnNhd _ (Set.mem_univ _)).comp hdiv
  rw [analyticOrderAt_mul ha1 ha2]
  exact le_add_right (prod_cantorFactor_analyticOrderAt_ge r r le_rfl)

/-- Every derivative of `Φ` of order `m < r` vanishes at `z_r = 3^r * π * i / 2`. -/
theorem cantorEGF_iteratedDeriv_eq_zero (r m : ℕ) (hm : m < r) :
    iteratedDeriv m cantorEGF (zZero r) = 0 := by
  have hord := cantorEGF_analyticOrderAt_ge r
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (cantorEGF_analyticOnNhd (zZero r) (Set.mem_univ _))] at hord
  exact hord m hm

/-! ## Section 5: Main Theorem — `cantorEGF` Is Not D-Finite -/

lemma exists_zZero_not_root (L : ℕ) (q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ r ≥ L, Polynomial.eval (zZero r) q ≠ 0 := by
  classical
  let N := q.roots.toFinset.card + 1
  let S := (Finset.range N).image (fun i => zZero (L + i))
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      have := zZero_injective hij; omega), Finset.card_range]
  have hnot_sub : ¬ S ⊆ q.roots.toFinset := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨z, hzS, hz_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzS
  refine ⟨L + i, by omega, ?_⟩
  intro heval
  apply hz_not
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
  exact heval

lemma poly_contDiffAt (q : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    ContDiffAt ℂ n (fun x : ℂ => Polynomial.eval x q) z := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have h : (fun x => Polynomial.eval x (p₁ + p₂)) =
        (fun x => Polynomial.eval x p₁ + Polynomial.eval x p₂) := by
      ext x; simp [Polynomial.eval_add]
    rw [h]; exact ih₁.add ih₂
  | monomial k a =>
    have h : (fun x => Polynomial.eval x (Polynomial.monomial k a)) =
        (fun x => a * x ^ k) := by
      ext x; simp [Polynomial.eval_monomial]
    rw [h]
    exact contDiffAt_const.mul (contDiffAt_id.pow k)

lemma iteratedDeriv_add_eq (a b : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  induction a with
  | zero => simp [iteratedDeriv_zero]
  | succ a ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

lemma cantorEGF_iteratedDeriv_analyticOnNhd (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k cantorEGF) Set.univ := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using cantorEGF_analyticOnNhd
  | succ k ih =>
    rw [iteratedDeriv_succ]
    intro z _
    exact (ih z (Set.mem_univ _)).deriv

/-- **Main Theorem (Non-D-finiteness of the Cantor EGF)**:
`cantorEGF` satisfies no nontrivial homogeneous linear ODE with polynomial coefficients
of any finite order `L`. -/
theorem cantorEGF_not_D_finite (L : ℕ) (p : Fin (L + 1) → Polynomial ℂ)
    (hpL : p (Fin.last L) ≠ 0) :
    ¬ (∀ x : ℂ, ∑ k : Fin (L + 1), Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x = 0) := by
  intro hode
  obtain ⟨r, hrL, hpL_ne⟩ := exists_zZero_not_root L (p (Fin.last L)) hpL
  -- Strong induction: every derivative of Φ vanishes at zZero r
  have hall : ∀ m : ℕ, iteratedDeriv m cantorEGF (zZero r) = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < L
      · exact cantorEGF_iteratedDeriv_eq_zero r m (lt_of_lt_of_le hm hrL)
      · push Not at hm
        set s := m - L with hs_def
        have hm_eq : L + s = m := by omega
        -- Differentiate the ODE `s` times at `zZero r`
        have hFzero : (fun x : ℂ =>
            ∑ k : Fin (L + 1), Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) = 0 := by
          ext x; exact hode x
        have hderiv0 : iteratedDeriv s (fun x : ℂ =>
            ∑ k : Fin (L + 1), Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) (zZero r) = 0 := by
          rw [hFzero]; simp
        have hcontPhi : ∀ k : ℕ, ContDiffAt ℂ s (iteratedDeriv k cantorEGF) (zZero r) := by
          intro k
          exact (cantorEGF_iteratedDeriv_analyticOnNhd k (zZero r) (Set.mem_univ _)).contDiffAt.of_le le_top
        have hsum_deriv :
            iteratedDeriv s (fun x : ℂ =>
              ∑ k : Fin (L + 1), Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) (zZero r) =
            ∑ k : Fin (L + 1),
              iteratedDeriv s (fun x : ℂ => Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) (zZero r) := by
          have h1 : ∀ k ∈ (Finset.univ : Finset (Fin (L + 1))),
              ContDiffAt ℂ s (fun x : ℂ => Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) (zZero r) := by
            intro k _
            exact (poly_contDiffAt (p k) s (zZero r)).mul (hcontPhi k)
          have hfun :
              (fun x : ℂ => ∑ k : Fin (L + 1), Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) =
              ∑ k : Fin (L + 1), (fun x : ℂ => Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) := by
            ext x; simp [Finset.sum_apply]
          rw [hfun]
          exact iteratedDeriv_sum (I := Finset.univ) h1
        rw [hsum_deriv] at hderiv0
        -- Expand each summand by Leibniz rule and isolate (k = Fin.last L, i = 0)
        have hterm_eq : ∀ k : Fin (L + 1),
            iteratedDeriv s (fun x : ℂ => Polynomial.eval x (p k) * iteratedDeriv k cantorEGF x) (zZero r) =
            if k = Fin.last L then
              Polynomial.eval (zZero r) (p (Fin.last L)) * iteratedDeriv m cantorEGF (zZero r)
            else 0 := by
          intro k
          have hleib := iteratedDeriv_mul (poly_contDiffAt (p k) s (zZero r))
            (hcontPhi k)
          change iteratedDeriv s ((fun x => Polynomial.eval x (p k)) * iteratedDeriv k cantorEGF) (zZero r) = _
          rw [hleib]
          by_cases hk : k = Fin.last L
          · subst hk
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single 0]
            · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
                Nat.sub_zero, iteratedDeriv_add_eq]
              have : s + (Fin.last L : ℕ) = m := by simp; omega
              rw [this]
            · intro i hi hi0
              have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
              have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [iteratedDeriv_add_eq]
              have hlt : s - i + (Fin.last L : ℕ) < m := by simp; omega
              rw [ih _ hlt, mul_zero]
            · intro h0; simp at h0
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [iteratedDeriv_add_eq]
            have hk_lt : (k : ℕ) < L := by
              have hle : (k : ℕ) ≤ L := Nat.lt_succ_iff.mp k.2
              have hne : (k : ℕ) ≠ L := fun h => hk (Fin.ext h)
              omega
            have hlt : s - i + (k : ℕ) < m := by omega
            rw [ih _ hlt, mul_zero]
        simp_rw [hterm_eq] at hderiv0
        simp at hderiv0
        exact hderiv0.resolve_left hpL_ne
  -- All derivatives vanish at zZero r => analyticOrderAt = ⊤ => Φ ≡ 0 on ℂ => Φ(0) = 0, contradiction!
  have htop : analyticOrderAt cantorEGF (zZero r) = ⊤ := by
    by_contra hne
    lift analyticOrderAt cantorEGF (zZero r) to ℕ using hne with N hN
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt cantorEGF (zZero r) := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (cantorEGF_analyticOnNhd (zZero r) (Set.mem_univ _))]
      intro i _
      exact hall i
    rw [← hN] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hev : cantorEGF =ᶠ[𝓝 (zZero r)] 0 := analyticOrderAt_eq_top.mp htop
  have hzero_on : Set.EqOn cantorEGF 0 Set.univ :=
    cantorEGF_analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (zZero r)) hev
  have h0 : cantorEGF 0 = 0 := hzero_on (Set.mem_univ 0)
  rw [cantorEGF_zero] at h0
  exact one_ne_zero h0

end CantorNotHolonomic
