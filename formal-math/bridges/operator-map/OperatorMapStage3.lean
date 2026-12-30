import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-!
# Stage 3 Operator Map — Lean 4 Verification of Longer Routes & Domain-Match Proofs

Proves 18 routes (catalog `sigma` recipe + 17 routes discovered by the Stage-3
antichain bottom-up enumeration), including EVERY hop needed for the reported
6-operator strict minimal generating set `{arcsin, exp, logx, mul, sin, sqrt}`
(and `{arcsin, exp, logx, pow, sin, sqrt}`) as well as the 4-operator
domain-restricted generating set `{arcsin, exp, logx, sin}`.

Every `strict` edge proves BOTH the value identity on the real domain AND the
exact domain-match equivalence (using `Real.logb` for `logx`).
Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace OperatorMapStage3

open Real

noncomputable def opSigma (x : ℝ) : ℝ := (1 + exp (-x))⁻¹
noncomputable def opHypot (x y : ℝ) : ℝ := sqrt (x ^ 2 + y ^ 2)

/-- Real domain predicate of `logx(b, a) = Real.logb b a` from shadow.txt C.3: `b > 0, b ≠ 1, a > 0`. -/
def logxDom (b a : ℝ) : Prop := 0 < b ∧ b ≠ 1 ∧ 0 < a

/-- Real domain predicate of `tan(x)`: `cos x ≠ 0`. -/
def tanDom (x : ℝ) : Prop := cos x ≠ 0

/-- Real domain predicate of `arcsin(x)` and `arccos(x)`: `-1 ≤ x ≤ 1`. -/
def unitClosed (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1

/-- Real domain predicate of `artanh(x)`: `-1 < x < 1`. -/
def unitOpen (x : ℝ) : Prop := -1 < x ∧ x < 1

-- ============================================================================
-- 1. Catalog sigma recipe & Stage-3 sigma route (both strict / total on ℝ)
-- ============================================================================

theorem sigma_via_inv_add_exp_minus (x : ℝ) :
    (1 + exp (-x) ≠ 0) ∧ (1 + exp (-x))⁻¹ = opSigma x :=
  ⟨ne_of_gt (by positivity), rfl⟩

theorem sigma_via_avg_tanh_half (x : ℝ) :
    (1 + tanh (x / 2)) / 2 = opSigma x := by
  rw [opSigma, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have hpos : 0 < exp (x / 2) := exp_pos (x / 2)
  have hnpos : 0 < exp (-(x / 2)) := exp_pos (-(x / 2))
  have hden1 : exp (x / 2) + exp (-(x / 2)) ≠ 0 := ne_of_gt (add_pos hpos hnpos)
  have hden2 : 1 + exp (-x) ≠ 0 := ne_of_gt (by positivity)
  have hexp : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by
    rw [← exp_add]; ring_nf
  have hprod : exp (x / 2) * exp (-(x / 2)) = 1 := by
    rw [← exp_add]; simp
  field_simp [hden1, hden2]
  rw [hexp]
  nlinarith [hprod]

-- ============================================================================
-- 2. logx / exp / ln / div / inv / half / minus / sub / mul routes
--    (with explicit Real.logb and exact domain-match proofs!)
-- ============================================================================

theorem ln_via_logx_exp_one_dom (x : ℝ) :
    logxDom (exp 1) x ↔ 0 < x := by
  simp only [logxDom]
  have hpos : 0 < exp 1 := exp_pos 1
  have hne : exp 1 ≠ 1 := by
    intro h
    have : (1 : ℝ) = 0 := exp_injective (h.trans exp_zero.symm)
    norm_num at this
  exact ⟨fun h => h.2.2, fun hx => ⟨hpos, hne, hx⟩⟩

theorem ln_via_logx_exp_one (x : ℝ) :
    Real.logb (exp 1) x = log x := by
  rw [Real.logb, log_exp, div_one]

theorem div_via_logx_exp_dom (x y : ℝ) :
    logxDom (exp y) (exp x) ↔ y ≠ 0 := by
  simp only [logxDom]
  constructor
  · intro ⟨_, hne, _⟩ hy
    exact hne (by rw [hy, exp_zero])
  · intro hy
    refine ⟨exp_pos y, ?_, exp_pos x⟩
    intro h
    exact hy (exp_injective (h.trans exp_zero.symm))

theorem div_via_logx_exp (x y : ℝ) :
    (logxDom (exp y) (exp x) ↔ y ≠ 0) ∧ Real.logb (exp y) (exp x) = x / y := by
  refine ⟨div_via_logx_exp_dom x y, ?_⟩
  rw [Real.logb, log_exp, log_exp]

theorem inv_via_div_one (x : ℝ) :
    (x ≠ 0 ↔ x ≠ 0) ∧ (1 / x = x⁻¹) :=
  ⟨Iff.rfl, one_div x⟩

theorem half_via_div_two (x : ℝ) :
    x / 2 = x / 2 := rfl

theorem minus_via_ln_inv_exp (x : ℝ) :
    (exp x ≠ 0 ∧ 0 < (exp x)⁻¹) ∧ log (exp x)⁻¹ = -x := by
  refine ⟨⟨ne_of_gt (exp_pos x), inv_pos.mpr (exp_pos x)⟩, ?_⟩
  rw [log_inv, log_exp]

theorem sub_via_ln_div_exp (x y : ℝ) :
    (exp y ≠ 0 ∧ 0 < exp x / exp y) ∧ log (exp x / exp y) = x - y := by
  refine ⟨⟨ne_of_gt (exp_pos y), div_pos (exp_pos x) (exp_pos y)⟩, ?_⟩
  rw [log_div (ne_of_gt (exp_pos x)) (ne_of_gt (exp_pos y)), log_exp, log_exp]

theorem mul_via_ln_pow_exp (x y : ℝ) :
    (0 < exp x ∧ 0 < (exp x) ^ y) ∧ log ((exp x) ^ y) = x * y := by
  refine ⟨⟨exp_pos x, rpow_pos_of_pos (exp_pos x) y⟩, ?_⟩
  rw [log_rpow (exp_pos x), log_exp, mul_comm]

theorem avg_via_sub_half_sub (x y : ℝ) :
    x - (x - y) / 2 = (x + y) / 2 := by ring

-- ============================================================================
-- 3. Hyperbolic & Exponential routes (strict on ℝ)
-- ============================================================================

theorem cosh_via_hypot_sinh (x : ℝ) :
    opHypot 1 (sinh x) = cosh x := by
  rw [opHypot]
  have h : (1 : ℝ) ^ 2 + sinh x ^ 2 = cosh x ^ 2 := by
    have hc := cosh_sq_sub_sinh_sq x
    linarith
  rw [h, sqrt_sq (le_of_lt (cosh_pos x))]

theorem exp_via_add_sinh_cosh (x : ℝ) :
    sinh x + cosh x = exp x := by
  rw [sinh_eq, cosh_eq]
  ring

-- ============================================================================
-- 4. Trig & Inverse-Trig routes (without pi, using arcsin(1) = pi/2!)
-- ============================================================================

theorem sin_via_cos_sub_arcsin_one (x : ℝ) :
    cos (arcsin 1 - x) = sin x := by
  rw [arcsin_one, cos_pi_div_two_sub]

theorem cos_via_sin_add_arcsin_one (x : ℝ) :
    sin (x + arcsin 1) = cos x := by
  rw [arcsin_one, sin_add_pi_div_two]

theorem arccos_via_sub_arcsin_one (x : ℝ) :
    (unitClosed 1 ∧ unitClosed x ↔ unitClosed x) ∧ arcsin 1 - arcsin x = arccos x := by
  refine ⟨⟨fun h => h.2, fun hx => ⟨⟨by norm_num, le_rfl⟩, hx⟩⟩, ?_⟩
  rw [arcsin_one, arccos]

theorem arctan_via_arcsin_div_hypot (x : ℝ) :
    (opHypot x 1 ≠ 0 ∧ unitClosed (x / opHypot x 1)) ∧
    arcsin (x / opHypot x 1) = arctan x := by
  have hpos : 0 < opHypot x 1 := by
    rw [opHypot]
    exact sqrt_pos.mpr (by positivity)
  have hne : opHypot x 1 ≠ 0 := ne_of_gt hpos
  have hsq : (opHypot x 1) ^ 2 = x ^ 2 + 1 := by
    rw [opHypot, sq_sqrt (by positivity)]; ring
  have habs : |x| ≤ opHypot x 1 := by
    have : |x| ^ 2 ≤ (opHypot x 1) ^ 2 := by
      rw [sq_abs, hsq]; linarith
    nlinarith [abs_nonneg x, hpos]
  have hunit : unitClosed (x / opHypot x 1) := by
    constructor
    · rw [le_div_iff₀ hpos]; linarith [neg_abs_le x]
    · rw [div_le_iff₀ hpos]; linarith [le_abs_self x]
  refine ⟨⟨hne, hunit⟩, ?_⟩
  -- Prove via sin_arctan: sin(arctan x) = x / sqrt(1 + x^2) = x / opHypot x 1
  have hcomm : opHypot x 1 = sqrt (1 + x ^ 2) := by
    rw [opHypot]; congr 1; ring
  rw [hcomm, ← sin_arctan x]
  exact arcsin_sin (le_of_lt (neg_pi_div_two_lt_arctan x)) (le_of_lt (arctan_lt_pi_div_two x))

-- ============================================================================
-- 5. Gudermannian & Inverse-Gudermannian Bridges (with exact domain match!)
-- ============================================================================

theorem sinh_via_tan_arcsin_tanh (x : ℝ) :
    (unitClosed (tanh x) ∧ tanDom (arcsin (tanh x))) ∧
    tan (arcsin (tanh x)) = sinh x := by
  have hc : 0 < cosh x := cosh_pos x
  have hne : cosh x ≠ 0 := ne_of_gt hc
  have ht_lt : |tanh x| < 1 := by
    rw [tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_lt_one hc]
    have hcs := cosh_sq_sub_sinh_sq x
    have : |sinh x| ^ 2 < cosh x ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (sinh x), hc]
  have hunit : unitClosed (tanh x) := by
    have := abs_lt.mp ht_lt
    exact ⟨le_of_lt this.1, le_of_lt this.2⟩
  have hdom : tanDom (arcsin (tanh x)) := by
    rw [tanDom, cos_arcsin]
    have h1 : 0 < 1 - tanh x ^ 2 := by
      have : tanh x ^ 2 < 1 := by
        have := sq_abs (tanh x)
        nlinarith [abs_nonneg (tanh x), ht_lt]
      linarith
    exact ne_of_gt (sqrt_pos.mpr h1)
  refine ⟨⟨hunit, hdom⟩, ?_⟩
  rw [tan_arcsin, tanh_eq_sinh_div_cosh]
  have h1 : 1 - (sinh x / cosh x) ^ 2 = (1 / cosh x) ^ 2 := by
    have hcs := cosh_sq_sub_sinh_sq x
    field_simp [hne]
    linarith
  rw [h1, sqrt_sq (le_of_lt (one_div_pos.mpr hc))]
  field_simp [hne]

theorem arsinh_via_artanh_sin_arctan (x : ℝ) :
    unitOpen (sin (arctan x)) ∧ artanh (sin (arctan x)) = arsinh x := by
  rw [sin_arctan]
  set r := sqrt (1 + x ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  have hxlt : |x| < r := by
    have : |x| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq]; linarith
    nlinarith [abs_nonneg x, hr_pos]
  have hopen : unitOpen (x / r) := by
    constructor
    · rw [lt_div_iff₀ hr_pos]; linarith [neg_abs_le x]
    · rw [div_lt_iff₀ hr_pos]; linarith [le_abs_self x]
  refine ⟨hopen, ?_⟩
  rw [artanh, arsinh]
  have hrmx_pos : 0 < r - x := by linarith [le_abs_self x]
  have hrx_pos : 0 < r + x := by linarith [neg_abs_le x]
  have hfrac : (1 + x / r) / (1 - x / r) = (x + r) ^ 2 := by
    have hrmx_ne : r - x ≠ 0 := ne_of_gt hrmx_pos
    field_simp [hr_ne, hrmx_ne]
    nlinarith [hr_sq]
  rw [hfrac, sqrt_sq (by linarith)]

theorem artanh_via_arsinh_tan_arcsin_dom (x : ℝ) :
    (unitClosed x ∧ tanDom (arcsin x)) ↔ unitOpen x := by
  simp only [unitClosed, tanDom, unitOpen, cos_arcsin]
  constructor
  · intro ⟨⟨h1, h2⟩, hsq⟩
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hpos : 0 < 1 - x ^ 2 := by
      rcases eq_or_lt_of_le hnn with h0 | hlt
      · exfalso; apply hsq; rw [← h0, sqrt_zero]
      · exact hlt
    constructor <;> nlinarith
  · intro ⟨h1, h2⟩
    refine ⟨⟨le_of_lt h1, le_of_lt h2⟩, ?_⟩
    exact ne_of_gt (sqrt_pos.mpr (by nlinarith))

theorem artanh_via_arsinh_tan_arcsin (x : ℝ) (hx : unitOpen x) :
    arsinh (tan (arcsin x)) = artanh x := by
  rcases hx with ⟨h1, h2⟩
  rw [tan_arcsin, arsinh, artanh]
  have hm : 0 < 1 - x := by linarith
  have hp : 0 < 1 + x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s := sqrt (1 - x ^ 2)
  have hs_pos : 0 < s := sqrt_pos.mpr h1mx2
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 1 - x ^ 2 := sq_sqrt (le_of_lt h1mx2)
  have hinner : 1 + (x / s) ^ 2 = (1 / s) ^ 2 := by
    field_simp [hs_ne]
    linarith
  rw [hinner, sqrt_sq (le_of_lt (one_div_pos.mpr hs_pos))]
  have hcomb : x / s + 1 / s = sqrt ((1 + x) / (1 - x)) := by
    have hpos_lhs : 0 ≤ x / s + 1 / s := by
      have : x / s + 1 / s = (1 + x) / s := by ring
      rw [this]
      exact div_nonneg (le_of_lt hp) (le_of_lt hs_pos)
    have hsq_eq : (x / s + 1 / s) ^ 2 = (1 + x) / (1 - x) := by
      have hm_ne : 1 - x ≠ 0 := ne_of_gt hm
      field_simp [hs_ne, hm_ne]
      nlinarith [hs_sq]
    rw [← hsq_eq, sqrt_sq hpos_lhs]
  rw [hcomb]

end OperatorMapStage3
