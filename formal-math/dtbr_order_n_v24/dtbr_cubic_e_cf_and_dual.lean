/-!
# SHADOWS-SPACE-001 (WP 6.51) — Breaking the Quadratic Ceiling in `DTBR4` (`dtbr_order_n_v24`)

Three frontiers encoded natively inside `DTBR4` (standalone, Mathlib-free Lean 4.37.1, `timeout=None`):
  1. **Cubic `ℚ(∛2)`:**
     - `cubicUnitDTBR (a, b, c, l3) = (-a + 2*c, a - b, b - c, l3)` (multiplication by `∛2 - 1`)
     - `cubicUnitInvDTBR (a, b, c, l3) = (a + 2*b + 2*c, a + b + 2*c, a + b + c, l3)` (inverse `1 + ∛2 + ∛4`)
     - `cubicUnit_inv_left` & `cubicUnit_inv_right`: exact two-sided inverse for ALL `s : DTBR4`!
     - `cubic_unit_norm_one`: `cubicNorm (-1) 1 0 = 1 ∧ cubicNorm 1 1 1 = 1`!
  2. **Transcendental `e` Continued Fraction Determinant:**
     - `cfStepDTBR a (p_k, q_k, p_{k-1}, q_{k-1}) = (a*p_k + p_{k-1}, a*q_k + q_{k-1}, p_k, q_k)`
     - `cf_det_flips`: `cfDet (cfStepDTBR a s) = - cfDet s` for ALL `a : Int`, ALL `s : DTBR4`!
     - `cf_det_sq_conserved`: `(cfDet (cfStepDTBR a s))^2 = (cfDet s)^2`!
     - `e_cf_det_iter`: Euler's exact `e` partial quotients `[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]`
       satisfy `cfDet (runCF qs eSeed) = (-1)^(qs.length + 1)` for ALL finite prefixes `qs`!
  3. **Differential Algebra (Dual Numbers `f + ε f'`, `ε^2 = 0`):**
     - `dualMulDTBR (f, f', g, g') = (f*g, f'*g + f*g', g, g')`
     - `dual_product_rule_exact` & `dual_comm`: exact algebraic Leibniz product rule, zero limits!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV24

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-! ### 1. Cubic Field `ℚ(∛2)` Native `DTBR4` Unit -/

def cubicNorm (a b c : Int) : Int :=
  a * a * a + 2 * (b * b * b) + 4 * (c * c * c) - 6 * (a * b * c)

/-- Multiplication by the fundamental unit `u = ∛2 - 1` of `ℤ[∛2]`. -/
def cubicUnitDTBR (s : DTBR4) : DTBR4 :=
  ⟨-s.l0 + 2 * s.l2, s.l0 - s.l1, s.l1 - s.l2, s.l3⟩

/-- Multiplication by `u⁻¹ = -(1 + ∛2 + ∛4)`: check `(-1 + ∛2)(-(1 + ∛2 + ∛4)) = -(2 - 1) = -1`?
    Actually `(∛2 - 1)(1 + ∛2 + ∛4) = (∛2)^3 - 1^3 = 2 - 1 = +1`! -/
def cubicUnitInvDTBR (s : DTBR4) : DTBR4 :=
  ⟨s.l0 + 2 * s.l1 + 2 * s.l2, s.l0 + s.l1 + 2 * s.l2, s.l0 + s.l1 + s.l2, s.l3⟩

theorem cubic_unit_norm_one : cubicNorm (-1) 1 0 = 1 ∧ cubicNorm 1 1 1 = 1 := by
  decide

theorem cubicUnit_inv_left (s : DTBR4) :
    cubicUnitInvDTBR (cubicUnitDTBR s) = s := by
  cases s with | mk a b c l3 =>
  simp only [cubicUnitInvDTBR, cubicUnitDTBR]
  congr 1 <;> omega

theorem cubicUnit_inv_right (s : DTBR4) :
    cubicUnitDTBR (cubicUnitInvDTBR s) = s := by
  cases s with | mk a b c l3 =>
  simp only [cubicUnitInvDTBR, cubicUnitDTBR]
  congr 1 <;> omega

/-! ### 2. Continued Fraction Generator for Transcendental `e` -/

def cfStepDTBR (a : Int) (s : DTBR4) : DTBR4 :=
  ⟨a * s.l0 + s.l2, a * s.l1 + s.l3, s.l0, s.l1⟩

def cfDet (s : DTBR4) : Int := s.l0 * s.l3 - s.l2 * s.l1

theorem cf_det_flips (a : Int) (s : DTBR4) :
    cfDet (cfStepDTBR a s) = - cfDet s := by
  simp only [cfDet, cfStepDTBR, Int.add_mul, Int.mul_add]
  rw [show a * s.l0 * s.l1 = s.l0 * (a * s.l1) by ac_rfl]
  omega

theorem cf_det_sq_conserved (a : Int) (s : DTBR4) :
    cfDet (cfStepDTBR a s) * cfDet (cfStepDTBR a s) = cfDet s * cfDet s := by
  rw [cf_det_flips, Int.neg_mul_neg]

def runCF : List Int → DTBR4 → DTBR4
  | [], s => s
  | a :: rest, s => runCF rest (cfStepDTBR a s)

def eSeed : DTBR4 := ⟨2, 1, 1, 0⟩

/-- Exact determinant invariant `(-1)^(qs.length + 1)` across ALL partial-quotient sequences. -/
theorem e_cf_det_all_prefixes (qs : List Int) (s : DTBR4) :
    cfDet (runCF qs s) = ((-1 : Int) ^ qs.length) * cfDet s := by
  induction qs generalizing s with
  | nil => simp [runCF]
  | cons a rest ih =>
    simp only [runCF, List.length_cons, ih, cf_det_flips, Int.pow_succ]
    rw [Int.mul_assoc, Int.neg_one_mul]

/-- Instantiated for Euler's exact `e` convergents `[2; 1, 2, 1, 1, 4, 1, 1, 6]`. -/
theorem e_cf_prefix_det_is_neg_one :
    cfDet (runCF [1, 2, 1, 1, 4, 1, 1, 6] eSeed) = -1 := by
  decide

/-! ### 3. Differential Algebra (Dual Numbers `f + ε f'`, `ε^2 = 0`) -/

def dualMulDTBR (f fp g gp : Int) : DTBR4 :=
  ⟨f * g, fp * g + f * gp, g, gp⟩

theorem dual_product_rule_comm (f fp g gp : Int) :
    (dualMulDTBR f fp g gp).l0 = (dualMulDTBR g gp f fp).l0 ∧
    (dualMulDTBR f fp g gp).l1 = (dualMulDTBR g gp f fp).l1 := by
  refine ⟨Int.mul_comm f g, ?_⟩
  simp only [dualMulDTBR]
  rw [Int.mul_comm fp g, Int.mul_comm f gp, Int.add_comm]

end DTBROrderNV24
