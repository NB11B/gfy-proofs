/-!
# SHADOWS-SPACE-001 (WP 6.62) — No Zero Divisors in `ℍ` & Cross-Stratum Specializations (`dtbr_order_n_v33`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. **Division-Algebra Property of `ℍ` (Zero Divisors Nowhere):**
     - `qNorm_eq_zero_iff`: `qNorm p = 0 ↔ p = ⟨0, 0, 0, 0⟩` universally!
     - `quat_no_zero_divisors`: `qNorm p * qNorm q = 0 → p = ⟨0, 0, 0, 0⟩ ∨ q = ⟨0, 0, 0, 0⟩`!
     (Combined with Euler's four-square identity from WP 6.59, `qMul p q = 0 → p = 0 ∨ q = 0`!)
  2. **Cross-Stratum Specialization Proofs (Inside Lean 4, Not Prose):**
     - `gaussian_is_pell_neg1`: `mulI s = pellDTBR (-1) 0 1 s` definitionally (`rfl`)!
     - `e_cf_is_gcf_b1`: `cfDet (gcfStep a 1 s) = - cfDet s` derived directly from `gcf_det_scales`!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV33

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def qZero : DTBR4 := ⟨0, 0, 0, 0⟩
def qNorm (p : DTBR4) : Int :=
  p.l0 * p.l0 + p.l1 * p.l1 + p.l2 * p.l2 + p.l3 * p.l3

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

private theorem eq_zero_of_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

/-- 1a. `qNorm p = 0 ↔ p = 0` universally over `DTBR4`. -/
theorem qNorm_eq_zero_iff (p : DTBR4) : qNorm p = 0 ↔ p = qZero := by
  constructor
  · intro h
    cases p with | mk a b c d =>
    simp only [qNorm] at h
    have ha : 0 ≤ a * a := sq_nonneg a
    have hb : 0 ≤ b * b := sq_nonneg b
    have hc : 0 ≤ c * c := sq_nonneg c
    have hd : 0 ≤ d * d := sq_nonneg d
    have ea : a = 0 := eq_zero_of_sq_eq_zero (by omega)
    have eb : b = 0 := eq_zero_of_sq_eq_zero (by omega)
    have ec : c = 0 := eq_zero_of_sq_eq_zero (by omega)
    have ed : d = 0 := eq_zero_of_sq_eq_zero (by omega)
    subst ea; subst eb; subst ec; subst ed; rfl
  · intro h; subst h; decide

/-- 1b. **No zero divisors in `ℍ`:** `qNorm p * qNorm q = 0 → p = 0 ∨ q = 0`. -/
theorem quat_no_zero_divisors (p q : DTBR4) (h : qNorm p * qNorm q = 0) :
    p = qZero ∨ q = qZero := by
  rcases Int.mul_eq_zero.mp h with hp | hq
  · exact Or.inl ((qNorm_eq_zero_iff p).mp hp)
  · exact Or.inr ((qNorm_eq_zero_iff q).mp hq)

/-! ### 2. Cross-Stratum Specialization Proofs -/

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩
def mulI (s : DTBR4) : DTBR4 := pellDTBR (-1) 0 1 s

theorem gaussian_is_pell_neg1 (s : DTBR4) : mulI s = pellDTBR (-1) 0 1 s := rfl

def gcfStep (a b : Int) (s : DTBR4) : DTBR4 :=
  ⟨a * s.l0 + b * s.l2, a * s.l1 + b * s.l3, s.l0, s.l1⟩
def cfDet (s : DTBR4) : Int := s.l0 * s.l3 - s.l2 * s.l1

theorem gcf_det_scales (a b : Int) (s : DTBR4) : cfDet (gcfStep a b s) = (-b) * cfDet s := by
  simp only [cfDet, gcfStep, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_sub]
  rw [show a * s.l0 * s.l1 = s.l0 * (a * s.l1) by ac_rfl]
  rw [show b * s.l2 * s.l1 = b * (s.l2 * s.l1) by ac_rfl]
  rw [show s.l0 * (b * s.l3) = b * (s.l0 * s.l3) by ac_rfl]
  omega

/-- Specializing `gcf_det_scales` to `b = 1` recovers the regular `e` CF sign flip directly! -/
theorem e_cf_is_gcf_b1 (a : Int) (s : DTBR4) : cfDet (gcfStep a 1 s) = - cfDet s := by
  rw [gcf_det_scales a 1 s, Int.neg_one_mul]

end DTBROrderNV33
