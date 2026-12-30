import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-!
# Stage 2 Operator Map — Real-Domain Extended Catalog Theorems

Lean 4 verification of the core Stage-2 catalog rebuilds, inverse pairs,
cross-group bridges, and newly discovered size-≤-2 identities over `ℝ`
for the full 36-tag Shadow Grammar catalog.

Every theorem states its exact domain hypothesis.
Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace OperatorMapStage2

open Real

-- ============================================================================
-- 1. Real-Domain Definitions of the Non-Rational Catalog Recipes
-- ============================================================================

noncomputable def opSigma (x : ℝ) : ℝ := (1 + exp (-x))⁻¹
noncomputable def opHypot (x y : ℝ) : ℝ := sqrt (x ^ 2 + y ^ 2)

-- ============================================================================
-- 2. Inverse Pairs (Size-2 Composition → id on Exact Stated Domains)
-- ============================================================================

theorem exp_ln_eq_id (x : ℝ) (hx : 0 < x) : exp (log x) = x := exp_log hx
theorem ln_exp_eq_id (x : ℝ) : log (exp x) = x := log_exp x

theorem sqr_sqrt_eq_id (x : ℝ) (hx : 0 ≤ x) : (sqrt x) ^ 2 = x := sq_sqrt hx
theorem sqrt_sqr_eq_id_nonneg (x : ℝ) (hx : 0 ≤ x) : sqrt (x ^ 2) = x := sqrt_sq hx

/-- Branch-cut separation witness: sqrt((-1)^2) = 1 ≠ -1. -/
theorem sqrt_sqr_neg_ne_id : sqrt ((-1 : ℝ) ^ 2) ≠ -1 := by norm_num

theorem sin_arcsin_eq_id (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : sin (arcsin x) = x :=
  sin_arcsin h1 h2

theorem cos_arccos_eq_id (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : cos (arccos x) = x :=
  cos_arccos h1 h2

theorem tan_arctan_eq_id (x : ℝ) : tan (arctan x) = x := tan_arctan x

theorem sinh_arsinh_eq_id (x : ℝ) : sinh (arsinh x) = x := sinh_arsinh x
theorem arsinh_sinh_eq_id (x : ℝ) : arsinh (sinh x) = x := arsinh_sinh x

theorem cosh_arcosh_eq_id (x : ℝ) (hx : 1 ≤ x) : cosh (arcosh x) = x := cosh_arcosh hx

theorem tanh_artanh_eq_id (x : ℝ) (h1 : -1 < x) (h2 : x < 1) : tanh (artanh x) = x := by
  rw [tanh_eq_sinh_div_cosh, artanh]
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hpos : 0 < (1 + x) / (1 - x) := div_pos hp hm
  rw [sinh_eq, cosh_eq]
  rw [exp_neg, exp_log (sqrt_pos.mpr hpos)]
  set s := sqrt ((1 + x) / (1 - x))
  have hs : s ≠ 0 := ne_of_gt (sqrt_pos.mpr hpos)
  have hsq : s * s = (1 + x) / (1 - x) := mul_self_sqrt (le_of_lt hpos)
  have hden : s + s⁻¹ ≠ 0 := ne_of_gt (add_pos (sqrt_pos.mpr hpos) (inv_pos.mpr (sqrt_pos.mpr hpos)))
  have h1mx : 1 - x ≠ 0 := ne_of_gt hm
  field_simp [hs, hden, h1mx]
  have hsq2 : s ^ 2 = (1 + x) / (1 - x) := by rw [sq, hsq]
  rw [hsq2]
  field_simp [h1mx]
  ring

-- ============================================================================
-- 3. Catalog Lowerings (All Real Non-Rational Recipes from shadow.txt C.1–C.3)
-- ============================================================================

theorem sqrt_via_exp_half_ln (x : ℝ) (hx : 0 < x) :
    exp (log x / 2) = sqrt x := by
  rw [sqrt_eq_rpow, rpow_def_of_pos hx]
  ring_nf

theorem pow_via_exp_mul_ln (x y : ℝ) (hx : 0 < x) :
    exp (y * log x) = x ^ y := by
  rw [rpow_def_of_pos hx, mul_comm]

theorem logx_via_div_ln (x y : ℝ) :
    log y / log x = logb x y := rfl

theorem tan_via_div_sin_cos (x : ℝ) : sin x / cos x = tan x := (tan_eq_sin_div_cos x).symm

theorem sinh_via_exp (x : ℝ) : (exp x - exp (-x)) / 2 = sinh x := (sinh_eq x).symm

theorem cosh_via_exp (x : ℝ) : (exp x + exp (-x)) / 2 = cosh x := (cosh_eq x).symm

theorem tanh_via_div_sinh_cosh (x : ℝ) : sinh x / cosh x = tanh x := (tanh_eq_sinh_div_cosh x).symm

theorem sigma_pos (x : ℝ) : 0 < opSigma x := by
  unfold opSigma
  positivity

theorem sigma_reflect (x : ℝ) : opSigma (-x) = 1 - opSigma x := by
  unfold opSigma
  have h1 : 1 + exp (-x) ≠ 0 := by positivity
  have h2 : 1 + exp x ≠ 0 := by positivity
  simp only [neg_neg]
  field_simp [h1, h2]
  have he : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  nlinarith

theorem arsinh_via_ln_sqrt (x : ℝ) : log (x + sqrt (x ^ 2 + 1)) = arsinh x := by
  rw [arsinh]; ring_nf

theorem arcosh_via_ln_sqrt (x : ℝ) (hx : 1 ≤ x) :
    log (x + sqrt (x - 1) * sqrt (x + 1)) = arcosh x := by
  rw [arcosh, ← sqrt_mul (by linarith : 0 ≤ x - 1)]
  congr 2; ring

theorem artanh_via_half_ln (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    (1 / 2 : ℝ) * log ((1 + x) / (1 - x)) = artanh x := by
  have hpos : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith)
  rw [artanh, log_sqrt hpos]
  ring

theorem hypot_via_sqrt_add_sqr (x y : ℝ) :
    sqrt (x ^ 2 + y ^ 2) = opHypot x y := rfl

-- ============================================================================
-- 4. Cross-Group Bridge via exp/ln (Unifying Stage 1's Two Disconnected Groups)
-- ============================================================================

/-- exp/ln bridges multiplication to addition globally on ℝ². -/
theorem exp_ln_bridge_add (x y : ℝ) : log (exp x * exp y) = x + y := by
  rw [← exp_add, log_exp]

/-- exp/ln bridges addition to multiplication on the positive quadrant x > 0, y > 0. -/
theorem exp_ln_bridge_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    exp (log x + log y) = x * y := by
  rw [exp_add, exp_log hx, exp_log hy]

-- ============================================================================
-- 5. Mechanically Discovered Size-≤-2 Identities & Symmetries
-- ============================================================================

/-- Swap(logx) = inv ∘ logx on x, y > 0, x ≠ 1, y ≠ 1. -/
theorem logx_swap_eq_inv (x y : ℝ) : logb y x = (logb x y)⁻¹ := by
  simp [logb, inv_div]

/-- Mechanically discovered: logx(pow(x, x), x) = 1/x for x > 0, x ≠ 1! -/
theorem logx_pow_self_eq_inv (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    logb (x ^ x) x = x⁻¹ := by
  have hlog : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one hx hx1
  rw [logb, log_rpow hx]
  field_simp [hlog, ne_of_gt hx]

/-- Mechanically discovered: logx(x, pow(x, x)) = x for x > 0, x ≠ 1! -/
theorem logx_self_pow_eq_id (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    logb x (x ^ x) = x := by
  have hlog : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one hx hx1
  rw [logb, log_rpow hx]
  field_simp [hlog]

/-- Mechanically discovered: pow(x, div(x, x)) = x for x > 0! -/
theorem pow_div_self_eq_id (x : ℝ) (hx : 0 < x) :
    x ^ (x / x) = x := by
  rw [div_self (ne_of_gt hx), rpow_one]

/-- Even symmetries explaining minus-absorption hits in the size-≤-2 search. -/
theorem cos_minus_eq_cos (x : ℝ) : cos (-x) = cos x := cos_neg x
theorem cosh_minus_eq_cosh (x : ℝ) : cosh (-x) = cosh x := cosh_neg x
theorem hypot_minus_right (x y : ℝ) : opHypot x (-y) = opHypot x y := by simp [opHypot]
theorem hypot_minus_left (x y : ℝ) : opHypot (-x) y = opHypot x y := by simp [opHypot]

end OperatorMapStage2
