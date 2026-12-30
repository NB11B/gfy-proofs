import OperatorMapStage2

noncomputable section
open scoped Classical

namespace OperatorMapDomains
open Real

/-- Lift a partial unary catalog operator; refusals propagate. -/
def lift1 (d : ℝ → Prop) (f : ℝ → ℝ) : Option ℝ → Option ℝ
  | none => none
  | some x => if d x then some (f x) else none

/-- Lift a partial binary catalog operator; refusals propagate. -/
def lift2 (d : ℝ → ℝ → Prop) (f : ℝ → ℝ → ℝ) : Option ℝ → Option ℝ → Option ℝ
  | some x, some y => if d x y then some (f x y) else none
  | _, _ => none

def c (x : ℝ) : Option ℝ := some x
def add (a b : Option ℝ) := lift2 (fun _ _ => True) (· + ·) a b
def sub (a b : Option ℝ) := lift2 (fun _ _ => True) (· - ·) a b
def mul (a b : Option ℝ) := lift2 (fun _ _ => True) (· * ·) a b
def div (a b : Option ℝ) := lift2 (fun _ b => b ≠ 0) (· / ·) a b
def half (a : Option ℝ) := lift1 (fun _ => True) (fun x => x / 2) a
def minus (a : Option ℝ) := lift1 (fun _ => True) (fun x => -x) a
def sqr (a : Option ℝ) := lift1 (fun _ => True) (fun x => x ^ 2) a
def ex (a : Option ℝ) := lift1 (fun _ => True) exp a
def ln (a : Option ℝ) := lift1 (fun x => 0 < x) log a
def rt (a : Option ℝ) := lift1 (fun x => 0 ≤ x) sqrt a
def sn (a : Option ℝ) := lift1 (fun _ => True) sin a
def cs (a : Option ℝ) := lift1 (fun _ => True) cos a
def sh (a : Option ℝ) := lift1 (fun _ => True) sinh a
def ch (a : Option ℝ) := lift1 (fun _ => True) cosh a

def tan (a : Option ℝ) := lift1 (fun x => cos x ≠ 0) Real.tan a
def arsinhOp (a : Option ℝ) := lift1 (fun _ => True) arsinh a
def arcoshOp (a : Option ℝ) := lift1 (fun x => 1 ≤ x) arcosh a
def artanhOp (a : Option ℝ) := lift1 (fun x => -1 < x ∧ x < 1) artanh a
def powOp (a b : Option ℝ) := lift2 (fun x _ => 0 < x) (fun x y => x ^ y) a b
def logxOp (a b : Option ℝ) := lift2 (fun x y => 0 < x ∧ x ≠ 1 ∧ 0 < y) logb a b
def hypotOp (a b : Option ℝ) := lift2 (fun _ _ => True) OperatorMapStage2.opHypot a b

def sinhOp := sh
def coshOp := ch
def tanhOp (a : Option ℝ) := lift1 (fun _ => True) tanh a

set_option linter.unusedSimpArgs false

/-- Equality of results includes equality of refusal domains. -/
theorem tan_via_div_sin_cos_strict (x : ℝ) :
    div (sn (c x)) (cs (c x)) = tan (c x) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  split_ifs <;> simp_all [OperatorMapStage2.tan_via_div_sin_cos]

theorem sinh_via_exp_strict (x : ℝ) :
    half (sub (ex (c x)) (ex (minus (c x)))) = sinhOp (c x) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  exact OperatorMapStage2.sinh_via_exp x

theorem cosh_via_exp_strict (x : ℝ) :
    half (add (ex (c x)) (ex (minus (c x)))) = coshOp (c x) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  exact OperatorMapStage2.cosh_via_exp x

theorem tanh_via_div_sinh_cosh_strict (x : ℝ) :
    div (sh (c x)) (ch (c x)) = tanhOp (c x) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  simp [ne_of_gt (cosh_pos x), OperatorMapStage2.tanh_via_div_sinh_cosh]

theorem arsinh_via_ln_sqrt_strict (x : ℝ) :
    ln (add (c x) (rt (add (sqr (c x)) (c 1)))) = arsinhOp (c x) := by
  have h0 : 0 ≤ x ^ 2 + 1 := by positivity
  have h1 : 0 < x + sqrt (x ^ 2 + 1) := by
    have hs : (sqrt (x ^ 2 + 1)) ^ 2 = x ^ 2 + 1 := sq_sqrt h0
    have hn := sqrt_nonneg (x ^ 2 + 1)
    nlinarith
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  simp [h0, h1, OperatorMapStage2.arsinh_via_ln_sqrt]

theorem arcosh_via_ln_sqrt_strict (x : ℝ) :
    ln (add (c x) (mul (rt (sub (c x) (c 1))) (rt (add (c x) (c 1))))) = arcoshOp (c x) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  by_cases hx : 1 ≤ x
  · have h1 : 0 ≤ x - 1 := by linarith
    have h2 : 0 ≤ x + 1 := by linarith
    have h3 : 0 < x + sqrt (x - 1) * sqrt (x + 1) := by
      have := mul_nonneg (sqrt_nonneg (x - 1)) (sqrt_nonneg (x + 1))
      linarith
    simp [hx, h1, h2, h3, OperatorMapStage2.arcosh_via_ln_sqrt x hx]
  · have h1 : ¬ 0 ≤ x - 1 := by intro h; apply hx; linarith
    simp [hx, h1]

theorem logx_via_div_ln_strict (x y : ℝ) :
    div (ln (c y)) (ln (c x)) = logxOp (c x) (c y) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hl : log x = 0 ↔ x = 1 := by
        constructor
        · intro h
          have := congrArg exp h
          simpa [exp_log hx] using this
        · intro h; rw [h, log_one]
      by_cases h1 : x = 1
      · simp [h1, hy]
      · have hn : log x ≠ 0 := fun h => h1 (hl.mp h)
        simp [hx, hy, h1, hn, OperatorMapStage2.logx_via_div_ln]
    · simp [hx, hy]
  · simp [hx]

theorem pow_via_exp_mul_ln_strict (x y : ℝ) :
    ex (mul (c y) (ln (c x))) = powOp (c x) (c y) := by
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  by_cases hx : 0 < x
  · simp [hx, OperatorMapStage2.pow_via_exp_mul_ln x y hx]
  · simp [hx]

theorem hypot_via_sqrt_add_sqr_strict (x y : ℝ) :
    rt (add (sqr (c x)) (sqr (c y))) = hypotOp (c x) (c y) := by
  have h : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  simp [h, OperatorMapStage2.hypot_via_sqrt_add_sqr]

theorem exp_ln_bridge_add_strict (x y : ℝ) :
    ln (mul (ex (c x)) (ex (c y))) = add (c x) (c y) := by
  have h : 0 < exp x * exp y := mul_pos (exp_pos x) (exp_pos y)
  simp [add, sub, mul, div, half, minus, sqr, ex, ln, rt, sn, cs, sh, ch, tan, arsinhOp, arcoshOp, artanhOp, powOp, logxOp, hypotOp, sinhOp, coshOp, tanhOp, lift1, lift2, c]
  simp [h, OperatorMapStage2.exp_ln_bridge_add]

/-- With real logarithm restricted to positive arguments, the artanh recipe has
exactly the domain of artanh, even without an additional input guard. -/
theorem artanh_recipe_domain (x : ℝ) :
    (1 - x ≠ 0 ∧ 0 < (1 + x) / (1 - x)) ↔ (-1 < x ∧ x < 1) := by
  constructor
  · rintro ⟨hne, hp⟩
    rcases div_pos_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, div_pos (by linarith) (by linarith)⟩

theorem artanh_via_half_ln_strict (x : ℝ) :
    half (ln (div (add (c 1) (c x)) (sub (c 1) (c x)))) = artanhOp (c x) := by
  have hd := artanh_recipe_domain x
  simp [add, sub, div, half, ln, artanhOp, lift1, lift2, c]
  by_cases hx : -1 < x ∧ x < 1
  · have h := hd.mpr hx
    have hv := OperatorMapStage2.artanh_via_half_ln x hx.1 hx.2
    simp only [hx.1, hx.2, and_self, ↓reduceIte]
    split_ifs <;> simp_all
    linarith
  · rw [ite_eq_right hx]
    by_cases h1 : 1 - x ≠ 0
    · have h2 : ¬ 0 < (1 + x) / (1 - x) := fun h => hx (hd.mp ⟨h1, h⟩)
      simp [h1, h2]
    · simp at h1
      simp [h1]

end OperatorMapDomains
