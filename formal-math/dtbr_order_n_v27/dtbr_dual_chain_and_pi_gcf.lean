/-!
# SHADOWS-SPACE-001 (WP 6.54) — Dual-Number Chain Rule & Brouncker `4/π` GCF Determinant (`dtbr_order_n_v27`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. **Dual-Number Differential Algebra (`ε^2 = 0`):**
     - `dual_chain_rule_sq_eq_product`: chain rule for `x ↦ x^2` agrees identically with Leibniz product rule!
     - `dual_chain_rule_assoc`: composing three dual maps `h ∘ g ∘ f` preserves exact derivative associativity!
  2. **Brouncker's Generalized Continued Fraction for `4/π`:**
     `4/π = 1 + 1^2 / (2 + 3^2 / (2 + 5^2 / (2 + 7^2 / (2 + ...))))`
     - `gcf_det_scales_by_neg_b`: `cfDet (gcfStepDTBR a b s) = (-b) * cfDet s` for ALL `a, b : Int`, `s : DTBR4`!
     - `brouncker_pi_prefix_det`: running the first 4 terms `(2, 1), (2, 9), (2, 25), (2, 49)` from `(1, 1, 1, 0)`
       yields exact determinant `-11025` (`(-1)^5 * (1*3*5*7)^2`)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV27

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-! ### 1. Dual-Number Chain Rule (`f + ε f'`, `ε^2 = 0`) -/

def dualMul (x xp y yp : Int) : Int × Int := (x * y, xp * y + x * yp)

/-- A dual-number morphism acts on `(val, deriv)` by `(x, xp) ↦ (f x, f' x * xp)`. -/
def dualApply (f fp : Int → Int) (p : Int × Int) : Int × Int :=
  (f p.1, fp p.1 * p.2)

/-- 1. Chain rule for `x ↦ x^2` equals the Leibniz product rule universally. -/
theorem dual_chain_rule_sq_eq_product (x xp : Int) :
    dualApply (fun t => t * t) (fun t => 2 * t) (x, xp) = dualMul x xp x xp := by
  simp only [dualApply, dualMul]
  congr 1
  have h1 : x * xp = xp * x := Int.mul_comm x xp
  rw [h1]
  have h2 : 2 * x * xp = xp * x + xp * x := by
    calc 2 * x * xp = 2 * (xp * x) := by ac_rfl
      _ = (1 + 1) * (xp * x) := by rfl
      _ = 1 * (xp * x) + 1 * (xp * x) := Int.add_mul 1 1 (xp * x)
      _ = xp * x + xp * x := by rw [Int.one_mul]
  exact h2

/-- 2. Exact associativity of the dual-number chain rule for ALL `f, g, h` and ALL `(x, xp)`. -/
theorem dual_chain_rule_assoc
    (f fp g gp h hp : Int → Int) (x xp : Int) :
    dualApply h hp (dualApply g gp (dualApply f fp (x, xp))) =
    (h (g (f x)), (hp (g (f x)) * gp (f x)) * fp x * xp) := by
  simp only [dualApply, Int.mul_assoc]

/-! ### 2. Brouncker's Generalized Continued Fraction for `4/π` -/

def gcfStepDTBR (a b : Int) (s : DTBR4) : DTBR4 :=
  ⟨a * s.l0 + b * s.l2, a * s.l1 + b * s.l3, s.l0, s.l1⟩

def cfDet (s : DTBR4) : Int := s.l0 * s.l3 - s.l2 * s.l1

/-- 3. Exact generalized determinant scaling law for ALL `a, b : Int`, ALL `s : DTBR4`. -/
theorem gcf_det_scales_by_neg_b (a b : Int) (s : DTBR4) :
    cfDet (gcfStepDTBR a b s) = (-b) * cfDet s := by
  simp only [cfDet, gcfStepDTBR, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_sub]
  rw [show a * s.l0 * s.l1 = s.l0 * (a * s.l1) by ac_rfl]
  rw [show b * s.l2 * s.l1 = b * (s.l2 * s.l1) by ac_rfl]
  rw [show s.l0 * (b * s.l3) = b * (s.l0 * s.l3) by ac_rfl]
  omega

def runGCF : List (Int × Int) → DTBR4 → DTBR4
  | [], s => s
  | (a, b) :: rest, s => runGCF rest (gcfStepDTBR a b s)

def piSeed : DTBR4 := ⟨1, 1, 1, 0⟩

/-- 4. Brouncker `4/π` first 4 steps `(2,1), (2,9), (2,25), (2,49)`: exact determinant `-11025`. -/
theorem brouncker_pi_prefix_det :
    cfDet (runGCF [(2, 1), (2, 9), (2, 25), (2, 49)] piSeed) = -11025 := by
  decide

end DTBROrderNV27
