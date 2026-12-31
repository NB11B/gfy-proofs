import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Stage 10: Formalization of Differential-Dilation (DD) Closure Theory

We work over the ring `PowerSeries ℚ` of formal power series with exact rational coefficients
(no decimals anywhere). We formalize:

1. **Operator definitions & commutation rules** (`MATRIX.md`, `BRIDGE.md`, `series_ops.py`):
   `S_a` (`PowerSeries.rescale`), `D` (`PowerSeries.derivative`), `J`, `Mx`, `H`, `Jq`,
   `expSeries`, and the Borel transform `Borel`.
2. **General derivative-elimination rule** (`DERIVATIVE_CLOSURE.md`):
   both the denominator-cleared polynomial identity (zero invertibility hypotheses) and the
   exact quotient-rule form when `D a` is a unit, plus the Cantor derivative equation corollary.
3. **Cantor moment recurrence, uniqueness, existence, and exact moments** (`DD_UNIFY.md` §B2):
   `(2 * 3^n - 2) μ_n = ∑_{k < n} C(n, k) 2^{n-k} μ_k`, uniqueness of `Φ_C`, existence, and
   `μ_0 = 1`, `μ_1 = 1/2`, `μ_2 = 3/8`, `μ_3 = 5/16`.
4. **Second-refinement identity for `g = Fix(Φ_C; J_{1/2})`** (`DD_UNIFY.md` §A3):
   purely algebraic derivation of the 6-scale identity in `DD({1/3, 1/2}, ℚ[x, e^{x/6}])`.
5. **Gamma-weighted recurrence for `J^{1/2}(1/(1-x))` and general `Γ`-gauge pullback**
   (`DD_UNIFY.md` §B1, `DD_CLOSURE.md`): `(2n + 2) c_n = (2n + 3) c_{n+1}`.
6. **General first-order DD closure lemmas** (`DD_CLOSURE.md`):
   closure under `J`, `J^2`, `Mx`, `S_c`, `H`, `Fix(·; Mx)`, `Jq`, `Jp` (two-base),
   homogeneous products, `Fix(·; J)`, and Borel conjugation.
-/

namespace OperatorMapStage10DD

open PowerSeries
open scoped BigOperators

-- ============================================================================
-- 0. Operator Definitions on PowerSeries ℚ
-- ============================================================================

/-- Scaling / dilation operator `(S a f)(x) = f(a x)`, coefficientwise `c_n ↦ a^n c_n`. -/
noncomputable def S (a : ℚ) : PowerSeries ℚ →+* PowerSeries ℚ :=
  PowerSeries.rescale a

/-- Formal derivative `D = d/dx`, coefficientwise `c_n ↦ (n + 1) c_{n+1}`. -/
noncomputable def D : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  PowerSeries.derivative

/-- Formal integration `(J f)(x) = ∫_0^x f(t) dt`, coefficientwise `c_0 ↦ 0, c_{n+1} ↦ c_n / (n+1)`. -/
noncomputable def J (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / (n : ℚ)

/-- Multiplication by `x`: `(Mx f)(x) = x f(x)`. -/
noncomputable def Mx (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * f

/-- Hadamard integral `(H f)(x) = ∫_0^x f(t)/t dt` (with constant term set to 0):
    coefficientwise `c_0 ↦ 0`, `c_n ↦ c_n / n` for `n ≥ 1`. -/
noncomputable def H (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff n f / (n : ℚ)

/-- Jackson `q`-integral `Jq q`, matching `series_ops.py`:
    `c_0 ↦ 0`, `c_n ↦ c_{n-1} * (1 - q) / (1 - q^n)` for `n ≥ 1`. -/
noncomputable def Jq (q : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else PowerSeries.coeff (n - 1) f * (1 - q) / (1 - q ^ n)

/-- Exponential formal power series `expSeries ρ = ∑_{n≥0} (ρ^n / n!) x^n = e^{ρ x}`. -/
noncomputable def expSeries (ρ : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ρ ^ n / (n.factorial : ℚ)

/-- Borel transform `Borel (∑ c_n x^n) = ∑ (c_n / n!) x^n`. -/
noncomputable def Borel (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n f / (n.factorial : ℚ)

-- Basic coefficient simp lemmas

@[simp] lemma coeff_S (a : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (S a f) = a ^ n * PowerSeries.coeff n f := by
  simp [S, PowerSeries.coeff_rescale]

@[simp] lemma S_smul (a r : ℚ) (f : PowerSeries ℚ) :
    S a (r • f) = r • S a f := by
  ext n
  simp only [coeff_S, map_smul, smul_eq_mul]
  ring

@[simp] lemma coeff_D (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (D f) = PowerSeries.coeff (n + 1) f * (n + 1 : ℚ) := by
  simpa [D] using PowerSeries.coeff_derivative f n

@[simp] lemma coeff_J_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (J f) = 0 := by
  simp [J]

@[simp] lemma coeff_J_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (J f) = PowerSeries.coeff n f / (n + 1 : ℚ) := by
  simp [J]

@[simp] lemma coeff_Mx_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (Mx f) = 0 := by
  simp [Mx]

@[simp] lemma coeff_Mx_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (Mx f) = PowerSeries.coeff n f := by
  simp [Mx, PowerSeries.coeff_succ_X_mul]

@[simp] lemma coeff_H_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (H f) = 0 := by
  simp [H]

@[simp] lemma coeff_H_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (H f) = PowerSeries.coeff (n + 1) f / (n + 1 : ℚ) := by
  simp [H]

@[simp] lemma coeff_Jq_zero (q : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (Jq q f) = 0 := by
  simp [Jq]

@[simp] lemma coeff_Jq_succ (q : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (Jq q f) =
      PowerSeries.coeff n f * (1 - q) / (1 - q ^ (n + 1)) := by
  simp [Jq]

@[simp] lemma coeff_expSeries (ρ : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expSeries ρ) = ρ ^ n / (n.factorial : ℚ) := by
  simp [expSeries]

@[simp] lemma coeff_Borel (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (Borel f) = PowerSeries.coeff n f / (n.factorial : ℚ) := by
  simp [Borel]

lemma S_X (a : ℚ) : S a PowerSeries.X = PowerSeries.C a * PowerSeries.X := by
  simp [S, PowerSeries.rescale_X]

-- ============================================================================
-- 1. Commutation Rules (Priority 1)
-- ============================================================================

/-- `D ∘ S_a = a · S_a ∘ D`. -/
theorem D_comp_S (a : ℚ) (f : PowerSeries ℚ) :
    D (S a f) = a • S a (D f) := by
  ext n
  simp only [coeff_D, coeff_S, map_smul, smul_eq_mul, pow_succ']
  ring

/-- Denominator-free form of `J ∘ S_a = a⁻¹ · S_a ∘ J`: `a · J(S_a f) = S_a(J f)`. -/
theorem J_comp_S_mul (a : ℚ) (f : PowerSeries ℚ) :
    a • J (S a f) = S a (J f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_smul, smul_eq_mul, coeff_J_succ, coeff_S, pow_succ']
    ring

/-- `J ∘ S_a = a⁻¹ · S_a ∘ J` for `a ≠ 0`. -/
theorem J_comp_S {a : ℚ} (ha : a ≠ 0) (f : PowerSeries ℚ) :
    J (S a f) = a⁻¹ • S a (J f) := by
  rw [← J_comp_S_mul a f, inv_smul_smul₀ ha]

/-- Denominator-free form of `M_x ∘ S_a = a⁻¹ · S_a ∘ M_x`: `a · M_x(S_a f) = S_a(M_x f)`. -/
theorem Mx_comp_S_mul (a : ℚ) (f : PowerSeries ℚ) :
    a • Mx (S a f) = S a (Mx f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_smul, smul_eq_mul, coeff_Mx_succ, coeff_S, pow_succ']
    ring

/-- `M_x ∘ S_a = a⁻¹ · S_a ∘ M_x` for `a ≠ 0`. -/
theorem Mx_comp_S {a : ℚ} (ha : a ≠ 0) (f : PowerSeries ℚ) :
    Mx (S a f) = a⁻¹ • S a (Mx f) := by
  rw [← Mx_comp_S_mul a f, inv_smul_smul₀ ha]

/-- `D ∘ J = id`. -/
theorem D_comp_J (f : PowerSeries ℚ) :
    D (J f) = f := by
  ext n
  simp only [coeff_D, coeff_J_succ]
  have h : (n + 1 : ℚ) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ h

/-- `J ∘ D f = f - f(0)`. -/
theorem J_comp_D (f : PowerSeries ℚ) :
    J (D f) = f - PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [coeff_J_succ, coeff_D, map_sub, PowerSeries.coeff_succ_C, sub_zero]
    have h : (n + 1 : ℚ) ≠ 0 := by positivity
    exact mul_div_cancel_right₀ _ h

/-- Canonical commutation relation `[D, M_x] = id`: `D(M_x f) - M_x(D f) = f`. -/
theorem commutator_D_Mx (f : PowerSeries ℚ) :
    D (Mx f) - Mx (D f) = f := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, coeff_D, coeff_Mx_succ, coeff_Mx_zero]
    ring
  | succ n =>
    simp only [map_sub, coeff_D, coeff_Mx_succ]
    push_cast
    ring

/-- Semigroup law `S_a ∘ S_b = S_{a b}`. -/
theorem S_comp_S (a b : ℚ) (f : PowerSeries ℚ) :
    S a (S b f) = S (a * b) f := by
  ext n
  simp only [coeff_S, mul_pow]
  ring

/-- Scaling of exponentials: `S_a(e^{ρ x}) = e^{a ρ x}`. -/
theorem S_expSeries (a ρ : ℚ) :
    S a (expSeries ρ) = expSeries (a * ρ) := by
  ext n
  simp only [coeff_S, coeff_expSeries, mul_pow]
  ring

/-- Derivative of exponentials: `D(e^{ρ x}) = ρ · e^{ρ x}`. -/
theorem D_expSeries (ρ : ℚ) :
    D (expSeries ρ) = ρ • expSeries ρ := by
  ext n
  simp only [coeff_D, coeff_expSeries, map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ']
  have h1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Hadamard–integration relation `H ∘ M_x = J`. -/
theorem H_comp_Mx (f : PowerSeries ℚ) :
    H (Mx f) = J f := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- `M_x (D (H f)) = f - f(0)`. -/
theorem Mx_comp_D_comp_H (f : PowerSeries ℚ) :
    Mx (D (H f)) = f - PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [coeff_Mx_succ, coeff_D, coeff_H_succ, map_sub, PowerSeries.coeff_succ_C, sub_zero]
    have h : (n + 1 : ℚ) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ h

/-- Fundamental Jackson `q`-integral identity:
    if `q^(n+1) ≠ 1` for all `n`, then `(I - S_q)(J_q f) = (1 - q) · M_x f`. -/
theorem I_sub_S_comp_Jq {q : ℚ} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (f : PowerSeries ℚ) :
    Jq q f - S q (Jq q f) = (1 - q) • Mx f := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, coeff_S, coeff_Jq_zero, map_smul, coeff_Mx_zero]
    simp
  | succ n =>
    simp only [map_sub, map_smul, smul_eq_mul, coeff_Jq_succ, coeff_S, coeff_Mx_succ]
    have hne : (1 - q ^ (n + 1) : ℚ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq n))
    field_simp [hne]

/-- Any `0 < q < 1` satisfies `q^(n+1) ≠ 1` for all `n`. -/
lemma pow_succ_ne_one_of_pos_lt_one {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q ^ (n + 1) ≠ 1 := by
  have hlt : q ^ (n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
  exact ne_of_lt hlt

-- Borel transform conjugation dictionary (DD_CLOSURE.md §1)

theorem Borel_S (a : ℚ) (f : PowerSeries ℚ) :
    Borel (S a f) = S a (Borel f) := by
  ext n
  simp only [coeff_Borel, coeff_S]
  ring

theorem Borel_H (f : PowerSeries ℚ) :
    Borel (H f) = H (Borel f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_Borel, coeff_H_succ]
    ring

theorem Borel_Mx (f : PowerSeries ℚ) :
    Borel (Mx f) = J (Borel f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_Borel, coeff_Mx_succ, coeff_J_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have h1 : (n + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2]

theorem Borel_J (f : PowerSeries ℚ) :
    Borel (J f) = H (J (Borel f)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_Borel, coeff_J_succ, coeff_H_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have h1 : (n + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2]

theorem Borel_D (f : PowerSeries ℚ) :
    Borel (D f) = D (Mx (D (Borel f))) := by
  ext n
  simp only [coeff_Borel, coeff_D, coeff_Mx_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have h1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [h1, h2]

-- ============================================================================
-- 2. General Derivative-Elimination Rule (Priority 2, DERIVATIVE_CLOSURE.md)
-- ============================================================================

/-- Helper: Leibniz rule for `D` written with ring multiplication. -/
lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = D f * g + f * D g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

@[simp] lemma D_smul (r : ℚ) (f : PowerSeries ℚ) : D (r • f) = r • D f := by
  ext n
  simp only [coeff_D, map_smul, smul_eq_mul]
  ring

/-- Constant-coefficient case: if `f = C c * S_q f + b`, then `f' = C(q c) * S_q(f') + b'`. -/
theorem derivative_elimination_const {q c : ℚ} {f b : PowerSeries ℚ}
    (hf : f = PowerSeries.C c * S q f + b) :
    D f = PowerSeries.C (q * c) * S q (D f) + D b := by
  have h1 : D f = D (PowerSeries.C c * S q f + b) := congrArg D hf
  rw [map_add, D_mul, show D (PowerSeries.C c) = 0 from PowerSeries.derivative_C,
    zero_mul, zero_add, D_comp_S] at h1
  refine h1.trans ?_
  ext n
  simp only [map_add, map_smul, smul_eq_mul, PowerSeries.coeff_C_mul]
  ring

/-- First elimination step (zero invertibility hypotheses):
    if `f = a * S_q f + b`, then `a' f = a' b + a (f' - q a S_q(f') - b')`. -/
theorem derivative_elimination_step {q : ℚ} {a b f : PowerSeries ℚ}
    (hf : f = a * S q f + b) :
    D a * f = D a * b + a * (D f - q • (a * S q (D f)) - D b) := by
  have hD : D f = D a * S q f + q • (a * S q (D f)) + D b := by
    have h1 := congrArg D hf
    rw [map_add, D_mul, D_comp_S, Algebra.mul_smul_comm] at h1
    exact h1
  have haSf : a * S q f = f - b := by linear_combination -hf
  have hsub : D a * S q f = D f - q • (a * S q (D f)) - D b := by linear_combination -hD
  calc
    D a * f = D a * (f - b) + D a * b := by ring
    _ = D a * (a * S q f) + D a * b := by rw [haSf]
    _ = a * (D a * S q f) + D a * b := by ring
    _ = D a * b + a * (D f - q • (a * S q (D f)) - D b) := by rw [hsub]; ring

/-- **General Derivative-Elimination Rule (denominator-cleared polynomial form)**:
    holds in `PowerSeries ℚ` with NO invertibility hypotheses on `a` or `D a`.
    If `f = a * S_q f + b`, let `g = D f` and `R = g - q • (a * S_q g) - D b`. Then
    `(a')^2 (g - b') = ((a')^2 - a a'') R + a a' R'`. -/
theorem derivative_elimination_poly {q : ℚ} {a b f : PowerSeries ℚ}
    (hf : f = a * S q f + b) :
    let g := D f
    let R := g - q • (a * S q g) - D b
    D a ^ 2 * (g - D b) = (D a ^ 2 - a * D (D a)) * R + a * D a * D R := by
  intro g R
  have hstep : D a * f = D a * b + a * R := derivative_elimination_step hf
  have hDstep : D (D a) * f + D a * g = D (D a) * b + D a * D b + (D a * R + a * D R) := by
    have h1 := congrArg D hstep
    rw [map_add, D_mul, D_mul, D_mul] at h1
    exact h1
  have hmul : D a * (D (D a) * f + D a * g) =
      D a * (D (D a) * b + D a * D b + (D a * R + a * D R)) :=
    congrArg (D a * ·) hDstep
  have hsub : D a * (D (D a) * f) = D (D a) * (D a * b + a * R) := by
    calc
      D a * (D (D a) * f) = D (D a) * (D a * f) := by ring
      _ = D (D a) * (D a * b + a * R) := by rw [hstep]
  linear_combination hmul - hsub

/-- **General Derivative-Elimination Rule (unit / quotient form, `DERIVATIVE_CLOSURE.md`)**:
    when `D a` is a unit `u : (PowerSeries ℚ)ˣ`, `g = D f` satisfies
    `g = D (b + a * u⁻¹ * (g - q • (a * S_q g) - D b))`. -/
theorem derivative_elimination_unit {q : ℚ} {a b f : PowerSeries ℚ}
    {u : (PowerSeries ℚ)ˣ} (hu : (u : PowerSeries ℚ) = D a)
    (hf : f = a * S q f + b) :
    let g := D f
    g = D (b + a * (↑u⁻¹ : PowerSeries ℚ) * (g - q • (a * S q g) - D b)) := by
  intro g
  set R := g - q • (a * S q g) - D b
  have hstep : (u : PowerSeries ℚ) * f = (u : PowerSeries ℚ) * b + a * R := by
    rw [hu]; exact derivative_elimination_step hf
  have hf_eq : f = b + a * (↑u⁻¹ : PowerSeries ℚ) * R := by
    have hmul := congrArg ((↑u⁻¹ : PowerSeries ℚ) * ·) hstep
    simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    rw [hmul]
    ring
  exact congrArg D hf_eq

-- ============================================================================
-- 3. Cantor Moment Recurrence, Uniqueness, Existence & Values (Priority 3)
-- ============================================================================

/-- The Cantor multiplier `a_C(x) = (1 + e^{2x/3}) / 2`. -/
noncomputable def cantorA : PowerSeries ℚ :=
  (1 / 2 : ℚ) • (1 + expSeries (2 / 3 : ℚ))

/-- Exponential moments `μ_n(Φ) = n! · [x^n] Φ`. -/
noncomputable def moment (Φ : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n Φ

/-- **Cantor Moment Recurrence** (`DD_UNIFY.md` §B2):
    if `Φ = ((1 + e^{2x/3}) / 2) · S_{1/3} Φ`, then for all `n : ℕ`,
    `(2 · 3^n - 2) μ_n = ∑_{k < n} C(n, k) 2^{n - k} μ_k`. -/
theorem cantor_moment_recurrence {Φ : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ) (n : ℕ) :
    (2 * (3 : ℚ) ^ n - 2) * moment Φ n =
      ∑ k ∈ Finset.range n, (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - k) * moment Φ k := by
  have hcoeff := congrArg (PowerSeries.coeff n) hΦ
  simp only [cantorA, smul_mul_assoc, one_add_mul, map_smul, map_add, smul_eq_mul, coeff_S] at hcoeff
  rw [mul_comm (expSeries (2 / 3 : ℚ)) (S (1 / 3 : ℚ) Φ), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j =>
      PowerSeries.coeff k (S (1 / 3 : ℚ) Φ) * PowerSeries.coeff j (expSeries (2 / 3 : ℚ)))] at hcoeff
  rw [Finset.sum_range_succ] at hcoeff
  simp only [Nat.sub_self, coeff_expSeries, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one, coeff_S] at hcoeff
  -- Multiply both sides by 2 * 3^n * n!
  have hmul : 2 * (3 : ℚ) ^ n * (n.factorial : ℚ) * PowerSeries.coeff n Φ =
      (3 : ℚ) ^ n * (n.factorial : ℚ) *
        ((1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ +
          ((∑ k ∈ Finset.range n,
            ((1 / 3 : ℚ) ^ k * PowerSeries.coeff k Φ) *
              ((2 / 3 : ℚ) ^ (n - k) / ((n - k).factorial : ℚ))) +
          (1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ)) := by
    have h := congrArg (fun x => 2 * (3 : ℚ) ^ n * (n.factorial : ℚ) * x) hcoeff
    linarith
  have h3cancel : (3 : ℚ) ^ n * (1 / 3 : ℚ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have hsum : (3 : ℚ) ^ n * (n.factorial : ℚ) *
      (∑ k ∈ Finset.range n,
        ((1 / 3 : ℚ) ^ k * PowerSeries.coeff k Φ) *
          ((2 / 3 : ℚ) ^ (n - k) / ((n - k).factorial : ℚ))) =
      ∑ k ∈ Finset.range n, (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - k) * moment Φ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hchoose : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hpow : (3 : ℚ) ^ n * (2 / 3 : ℚ) ^ (n - k) * (1 / 3 : ℚ) ^ k = (2 : ℚ) ^ (n - k) := by
      have hsplit : (3 : ℚ) ^ n = (3 : ℚ) ^ (n - k) * (3 : ℚ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit, div_pow, div_pow, one_pow]
      have h3a : (3 : ℚ) ^ (n - k) ≠ 0 := by positivity
      have h3b : (3 : ℚ) ^ k ≠ 0 := by positivity
      field_simp [h3a, h3b]
    have hfac : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    unfold moment
    calc
      (3 : ℚ) ^ n * (n.factorial : ℚ) *
          (((1 / 3 : ℚ) ^ k * PowerSeries.coeff k Φ) *
            ((2 / 3 : ℚ) ^ (n - k) / ((n - k).factorial : ℚ)))
        = ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ (n - k) * (1 / 3 : ℚ) ^ k) *
            ((n.factorial : ℚ) / ((n - k).factorial : ℚ)) * PowerSeries.coeff k Φ := by ring
      _ = (2 : ℚ) ^ (n - k) *
            (((Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) /
              ((n - k).factorial : ℚ)) * PowerSeries.coeff k Φ := by rw [hpow, ← hchoose]
      _ = (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - k) *
            ((k.factorial : ℚ) * PowerSeries.coeff k Φ) := by
          rw [mul_div_cancel_right₀ _ hfac]
          ring
  unfold moment at hsum ⊢
  have ht : (3 : ℚ) ^ n * (n.factorial : ℚ) * ((1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ) =
      (n.factorial : ℚ) * PowerSeries.coeff n Φ := by
    calc
      (3 : ℚ) ^ n * (n.factorial : ℚ) * ((1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ)
        = ((3 : ℚ) ^ n * (1 / 3 : ℚ) ^ n) * ((n.factorial : ℚ) * PowerSeries.coeff n Φ) := by ring
      _ = (n.factorial : ℚ) * PowerSeries.coeff n Φ := by rw [h3cancel, one_mul]
  have hlhs : (3 : ℚ) ^ n * (n.factorial : ℚ) *
      ((1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ +
        ((∑ k ∈ Finset.range n,
          ((1 / 3 : ℚ) ^ k * PowerSeries.coeff k Φ) *
            ((2 / 3 : ℚ) ^ (n - k) / ((n - k).factorial : ℚ))) +
        (1 / 3 : ℚ) ^ n * PowerSeries.coeff n Φ)) =
      2 * ((n.factorial : ℚ) * PowerSeries.coeff n Φ) +
        ∑ k ∈ Finset.range n, (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - k) *
          ((k.factorial : ℚ) * PowerSeries.coeff k Φ) := by
    rw [mul_add, mul_add, hsum, ht]
    ring
  rw [hlhs] at hmul
  linarith

lemma two_mul_three_pow_sub_two_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (2 * (3 : ℚ) ^ n - 2 : ℚ) ≠ 0 := by
  have h3 : (3 : ℚ) ≤ (3 : ℚ) ^ n := by
    have : (3 : ℚ) ^ 1 ≤ (3 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    simpa using this
  linarith

/-- **Uniqueness of the Cantor EGF**:
    `Φ = ((1 + e^{2x/3}) / 2) · S_{1/3} Φ` with `Φ(0) = 1` determines `Φ` uniquely. -/
theorem cantor_unique {Φ₁ Φ₂ : PowerSeries ℚ}
    (h₁ : Φ₁ = cantorA * S (1 / 3 : ℚ) Φ₁) (hc₁ : PowerSeries.constantCoeff Φ₁ = 1)
    (h₂ : Φ₂ = cantorA * S (1 / 3 : ℚ) Φ₂) (hc₂ : PowerSeries.constantCoeff Φ₂ = 1) :
    Φ₁ = Φ₂ := by
  have hmom : ∀ n, moment Φ₁ n = moment Φ₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        simp [moment, PowerSeries.coeff_zero_eq_constantCoeff, hc₁, hc₂]
      | succ m =>
        have hr1 := cantor_moment_recurrence h₁ (m + 1)
        have hr2 := cantor_moment_recurrence h₂ (m + 1)
        have hsum :
            ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * moment Φ₁ k =
            ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * moment Φ₂ k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ih k (Finset.mem_range.mp hk)]
        have heq : (2 * (3 : ℚ) ^ (m + 1) - 2) * moment Φ₁ (m + 1) =
            (2 * (3 : ℚ) ^ (m + 1) - 2) * moment Φ₂ (m + 1) := by
          rw [hr1, hr2, hsum]
        exact mul_left_cancel₀ (two_mul_three_pow_sub_two_ne_zero (Nat.succ_pos m)) heq
  ext n
  have hm := hmom n
  unfold moment at hm
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hfac hm

/-- Recursive construction of the Cantor moments `μ_n`. -/
def cantorMoment : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (∑ k : Fin (n + 1),
      (Nat.choose (n + 1) k.1 : ℚ) * (2 : ℚ) ^ (n + 1 - k.1) * cantorMoment k.1) /
    (2 * (3 : ℚ) ^ (n + 1) - 2)

/-- Explicit construction of the Cantor EGF `Φ_C = ∑ (μ_n / n!) x^n`. -/
noncomputable def cantorEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => cantorMoment n / (n.factorial : ℚ)

theorem cantorEGF_constantCoeff : PowerSeries.constantCoeff cantorEGF = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [cantorEGF, cantorMoment]

theorem cantorEGF_satisfies_eq : cantorEGF = cantorA * S (1 / 3 : ℚ) cantorEGF := by
  ext n
  simp only [cantorA, smul_mul_assoc, one_add_mul, map_smul, map_add, smul_eq_mul, coeff_S]
  rw [mul_comm (expSeries (2 / 3 : ℚ)) (S (1 / 3 : ℚ) cantorEGF), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j =>
      PowerSeries.coeff k (S (1 / 3 : ℚ) cantorEGF) * PowerSeries.coeff j (expSeries (2 / 3 : ℚ)))]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, coeff_expSeries, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one, coeff_S]
  cases n with
  | zero =>
    simp [cantorEGF, cantorMoment]
    norm_num
  | succ m =>
    have hfac : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hdenom : (2 * (3 : ℚ) ^ (m + 1) - 2 : ℚ) ≠ 0 :=
      two_mul_three_pow_sub_two_ne_zero (Nat.succ_pos m)
    have hrec : (2 * (3 : ℚ) ^ (m + 1) - 2) * cantorMoment (m + 1) =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k := by
      have hdef : cantorMoment (m + 1) =
          (∑ k : Fin (m + 1),
            (Nat.choose (m + 1) k.1 : ℚ) * (2 : ℚ) ^ (m + 1 - k.1) * cantorMoment k.1) /
          (2 * (3 : ℚ) ^ (m + 1) - 2) := by
        simp [cantorMoment]
      rw [hdef, mul_div_cancel₀ _ hdenom]
      exact Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k) (m + 1)
    have hsum : (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
        (∑ k ∈ Finset.range (m + 1),
          ((1 / 3 : ℚ) ^ k * PowerSeries.coeff k cantorEGF) *
            ((2 / 3 : ℚ) ^ (m + 1 - k) / ((m + 1 - k).factorial : ℚ))) =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hle : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hchoose : (Nat.choose (m + 1) k : ℚ) * (k.factorial : ℚ) * ((m + 1 - k).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hpow : (3 : ℚ) ^ (m + 1) * (2 / 3 : ℚ) ^ (m + 1 - k) * (1 / 3 : ℚ) ^ k =
          (2 : ℚ) ^ (m + 1 - k) := by
        have hsplit : (3 : ℚ) ^ (m + 1) = (3 : ℚ) ^ (m + 1 - k) * (3 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hsplit, div_pow, div_pow, one_pow]
        have h3a : (3 : ℚ) ^ (m + 1 - k) ≠ 0 := by positivity
        have h3b : (3 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [h3a, h3b]
      have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
      have hnkf : ((m + 1 - k).factorial : ℚ) ≠ 0 := by positivity
      have hck : PowerSeries.coeff k cantorEGF = cantorMoment k / (k.factorial : ℚ) := by
        simp [cantorEGF]
      rw [hck]
      calc
        (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
            (((1 / 3 : ℚ) ^ k * (cantorMoment k / (k.factorial : ℚ))) *
              ((2 / 3 : ℚ) ^ (m + 1 - k) / ((m + 1 - k).factorial : ℚ)))
          = ((3 : ℚ) ^ (m + 1) * (2 / 3 : ℚ) ^ (m + 1 - k) * (1 / 3 : ℚ) ^ k) *
              (((m + 1).factorial : ℚ) / (((m + 1 - k).factorial : ℚ) * (k.factorial : ℚ))) *
              cantorMoment k := by ring
        _ = (2 : ℚ) ^ (m + 1 - k) *
              (((Nat.choose (m + 1) k : ℚ) * (k.factorial : ℚ) * ((m + 1 - k).factorial : ℚ)) /
                (((m + 1 - k).factorial : ℚ) * (k.factorial : ℚ))) * cantorMoment k := by
            rw [hpow, ← hchoose]
        _ = (Nat.choose (m + 1) k : ℚ) * (2 : ℚ) ^ (m + 1 - k) * cantorMoment k := by
            field_simp [hkf, hnkf]
    have hcn : PowerSeries.coeff (m + 1) cantorEGF = cantorMoment (m + 1) / ((m + 1).factorial : ℚ) := by
      simp [cantorEGF]
    have h3cancel : (3 : ℚ) ^ (m + 1) * (1 / 3 : ℚ) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    apply mul_left_cancel₀ (show (2 * (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ)) ≠ 0 by positivity)
    have h1 : (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
        ((1 / 3 : ℚ) ^ (m + 1) * PowerSeries.coeff (m + 1) cantorEGF) = cantorMoment (m + 1) := by
      rw [hcn]
      calc
        (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
            ((1 / 3 : ℚ) ^ (m + 1) * (cantorMoment (m + 1) / ((m + 1).factorial : ℚ)))
          = ((3 : ℚ) ^ (m + 1) * (1 / 3 : ℚ) ^ (m + 1)) *
              (((m + 1).factorial : ℚ) * (cantorMoment (m + 1) / ((m + 1).factorial : ℚ))) := by ring
        _ = cantorMoment (m + 1) := by rw [h3cancel, one_mul, mul_div_cancel₀ _ hfac]
    have hL : 2 * (3 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) * PowerSeries.coeff (m + 1) cantorEGF =
        2 * (3 : ℚ) ^ (m + 1) * cantorMoment (m + 1) := by
      rw [hcn]; field_simp [hfac]
    rw [hL]
    linear_combination hrec - hsum - 2 * h1

/-- Exact Cantor moments: `μ_0 = 1`, `μ_1 = 1/2`, `μ_2 = 3/8`, `μ_3 = 5/16`. -/
theorem cantor_moment_zero {Φ : PowerSeries ℚ} (hc : PowerSeries.constantCoeff Φ = 1) :
    moment Φ 0 = 1 := by
  simp [moment, PowerSeries.coeff_zero_eq_constantCoeff, hc]

theorem cantor_moment_one {Φ : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ) (hc : PowerSeries.constantCoeff Φ = 1) :
    moment Φ 1 = 1 / 2 := by
  have h1 := cantor_moment_recurrence hΦ 1
  have h0 := cantor_moment_zero hc
  simp [h0] at h1
  linarith

theorem cantor_moment_two {Φ : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ) (hc : PowerSeries.constantCoeff Φ = 1) :
    moment Φ 2 = 3 / 8 := by
  have h2 := cantor_moment_recurrence hΦ 2
  have h0 := cantor_moment_zero hc
  have h1 := cantor_moment_one hΦ hc
  simp [Finset.sum_range_succ, h0, h1] at h2
  linarith

theorem cantor_moment_three {Φ : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ) (hc : PowerSeries.constantCoeff Φ = 1) :
    moment Φ 3 = 5 / 16 := by
  have h3 := cantor_moment_recurrence hΦ 3
  have h0 := cantor_moment_zero hc
  have h1 := cantor_moment_one hΦ hc
  have h2 := cantor_moment_two hΦ hc
  simp [Finset.sum_range_succ, h0, h1, h2] at h3
  linarith


lemma smul_eq_C_mul (r : ℚ) (f : PowerSeries ℚ) : r • f = PowerSeries.C r * f := by
  ext n
  simp

/-- Any power series with nonzero constant term is a non-zero-divisor in `PowerSeries ℚ`. -/
lemma mul_eq_zero_right_of_constantCoeff_ne_zero {u w : PowerSeries ℚ}
    (hu : PowerSeries.constantCoeff u ≠ 0) (h : u * w = 0) : w = 0 := by
  ext n
  simp only [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc : PowerSeries.coeff n (u * w) = 0 := by rw [h, map_zero]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i u * PowerSeries.coeff j w), Finset.sum_range_succ'] at hc
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    have hsum0 : ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) u * PowerSeries.coeff (n - (k + 1)) w = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hlt : n - (k + 1) < n :=
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) (Finset.mem_range.mp hk)) (Nat.succ_pos k)
      rw [ih _ hlt, mul_zero]
    rw [hsum0, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left hu

/-- Corollary of derivative elimination for Cantor (`DERIVATIVE_CLOSURE.md`):
    if `Φ = cantorA * S_{1/3} Φ` and `g = D Φ`, `v = e^{2x/3}`, then
    `12 g + 2(v - 1) S_{1/3} g - 18 g' + (v + 1) S_{1/3} g' = 0`. -/
theorem cantor_derivative_eq {Φ : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ) :
    let g := D Φ
    let v := expSeries (2 / 3 : ℚ)
    (12 : ℚ) • g + (2 : ℚ) • ((v - 1) * S (1 / 3 : ℚ) g) -
      (18 : ℚ) • D g + (v + 1) * S (1 / 3 : ℚ) (D g) = 0 := by
  intro g v
  have hΦ' : Φ = cantorA * S (1 / 3 : ℚ) Φ + 0 := by simpa using hΦ
  have hpoly := derivative_elimination_poly hΦ'
  dsimp only at hpoly
  have hDa : D cantorA = (1 / 3 : ℚ) • v := by
    simp only [cantorA, v, D_smul, map_add, show D (1 : PowerSeries ℚ) = 0 from PowerSeries.derivative_one,
      zero_add, D_expSeries, smul_smul]
    norm_num
  have hDDa : D (D cantorA) = (2 / 9 : ℚ) • v := by
    rw [hDa, D_smul, show D v = (2 / 3 : ℚ) • v from D_expSeries (2 / 3 : ℚ), smul_smul]
    norm_num
  set sg := S (1 / 3 : ℚ) g
  set sdg := S (1 / 3 : ℚ) (D g)
  have hDsg : D sg = (1 / 3 : ℚ) • sdg := by
    simpa [sg, sdg] using D_comp_S (1 / 3 : ℚ) g
  have hR_deriv : D (g - (1 / 3 : ℚ) • (cantorA * sg) - D 0) =
      D g - (1 / 9 : ℚ) • (v * sg) - (1 / 18 : ℚ) • ((1 + v) * sdg) := by
    rw [map_sub, map_sub, D_smul, D_mul, hDa, hDsg, map_zero, map_zero, sub_zero]
    ext n
    simp only [cantorA, v, map_sub, map_add, map_smul, smul_eq_mul, smul_mul_assoc, mul_smul_comm]
    ring
  rw [hR_deriv, hDDa, hDa] at hpoly
  simp only [map_zero, sub_zero] at hpoly
  have hprod : v * (1 + v) * ((12 : ℚ) • g + (2 : ℚ) • ((v - 1) * sg) -
      (18 : ℚ) • D g + (v + 1) * sdg) = 0 := by
    have hzero : (108 : ℚ) • (((1 / 3 : ℚ) • v) ^ 2 * g -
        ((((1 / 3 : ℚ) • v) ^ 2 - cantorA * ((2 / 9 : ℚ) • v)) *
            (g - (1 / 3 : ℚ) • (cantorA * sg)) +
          cantorA * ((1 / 3 : ℚ) • v) *
            (D g - (1 / 9 : ℚ) • (v * sg) - (1 / 18 : ℚ) • ((1 + v) * sdg)))) = 0 := by
      rw [sub_eq_zero.mpr hpoly, smul_zero]
    rw [← hzero]
    have hcA : cantorA = PowerSeries.C (1 / 2 : ℚ) * (1 + v) := by
      unfold cantorA; rw [smul_eq_C_mul]
    rw [hcA]
    simp only [smul_eq_C_mul]
    set c2 := PowerSeries.C (1 / 2 : ℚ)
    set c3 := PowerSeries.C (1 / 3 : ℚ)
    have h2 : (2 : PowerSeries ℚ) * c2 = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have h3 : (3 : PowerSeries ℚ) * c3 = 1 := by
      rw [← map_ofNat PowerSeries.C 3, ← map_mul]; norm_num
    have hC108 : PowerSeries.C (108 : ℚ) = (108 : PowerSeries ℚ) := map_ofNat PowerSeries.C 108
    have hC12 : PowerSeries.C (12 : ℚ) = (12 : PowerSeries ℚ) := map_ofNat PowerSeries.C 12
    have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat PowerSeries.C 2
    have hC18 : PowerSeries.C (18 : ℚ) = (18 : PowerSeries ℚ) := map_ofNat PowerSeries.C 18
    have hC29 : PowerSeries.C (2 / 9 : ℚ) = 2 * c3 ^ 2 := by
      rw [← map_pow, ← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have hC19 : PowerSeries.C (1 / 9 : ℚ) = c3 ^ 2 := by
      rw [← map_pow]; norm_num
    have hC118 : PowerSeries.C (1 / 18 : ℚ) = c2 * c3 ^ 2 := by
      rw [← map_pow, ← map_mul]; norm_num
    rw [hC108, hC12, hC2, hC18, hC29, hC19, hC118]
    -- Every term has at most c2^2 * c3^3; multiply both sides by 1 = (2*c2)^2 * (3*c3)^3?
    -- Even simpler: rewrite 108 * c3^2 = 12, 108 * c2 * c3 = 18, 108 * c2 * c3^3 = 2, 108 * c2^2 * c3^3 = 1!
    have h12 : (108 : PowerSeries ℚ) * c3 ^ 2 = 12 := by
      linear_combination (36 * c3 + 12) * h3
    have h18 : (108 : PowerSeries ℚ) * c2 * c3 = 18 := by
      linear_combination 54 * c3 * h2 + 18 * h3
    have h2' : (108 : PowerSeries ℚ) * c2 * c3 ^ 3 = 2 := by
      linear_combination 54 * c3 ^ 3 * h2 + (18 * c3 ^ 2 + 6 * c3 + 2) * h3
    have h1 : (108 : PowerSeries ℚ) * c2 ^ 2 * c3 ^ 3 = 1 := by
      linear_combination (54 * c2 * c3 ^ 3 + 27 * c3 ^ 3) * h2 +
        (9 * c3 ^ 2 + 3 * c3 + 1) * h3
    have h24 : (216 : PowerSeries ℚ) * c2 * c3 ^ 2 = 12 := by
      linear_combination 108 * c3 ^ 2 * h2 + (36 * c3 + 12) * h3
    linear_combination
      -(v * (1 + v) * g) * h24 +
      (v * (1 + v) * D g) * h18 +
      (2 * v * (1 + v) ^ 2 * sg) * h1 -
      (2 * v ^ 2 * (1 + v) * sg) * h2' -
      (v * (1 + v) ^ 2 * sdg) * h1
  have hconst : PowerSeries.constantCoeff (v * (1 + v)) ≠ 0 := by
    rw [map_mul, map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [v]
  exact mul_eq_zero_right_of_constantCoeff_ne_zero hconst hprod

-- ============================================================================
-- 4. Second-Refinement Identity for Fix(Φ_C; J_{1/2}) (Priority 4, DD_UNIFY §A3)
-- ============================================================================

/-- **General Second-Refinement Identity**:
    For ANY `p q : ℚ` and `a Φ : PowerSeries ℚ` with `Φ = a * S_q Φ`,
    setting `h := Φ - S_p Φ`, we have the exact 6-scale identity
    `(a - S_p a)(S_p h - S_{p^2} a · S_{p q} h) = (S_p a - S_{p^2} a)(h - a · S_q h)`. -/
theorem second_refinement_general {p q : ℚ} {a Φ : PowerSeries ℚ}
    (hΦ : Φ = a * S q Φ) :
    let h := Φ - S p Φ
    (a - S p a) * (S p h - S (p * p) a * S (p * q) h) =
      (S p a - S (p * p) a) * (h - a * S q h) := by
  intro h
  have hSpΦ : S p Φ = S p a * S (p * q) Φ := by
    have := congrArg (S p) hΦ
    simpa [map_mul, S_comp_S] using this
  have hSppΦ : S (p * p) Φ = S (p * p) a * S (p * p * q) Φ := by
    have := congrArg (S (p * p)) hΦ
    simpa [map_mul, S_comp_S] using this
  have h1 : h - a * S q h = (a - S p a) * S (p * q) Φ := by
    have hSqh : S q h = S q Φ - S (p * q) Φ := by
      simp only [h, map_sub, S_comp_S, mul_comm q p]
    rw [hSqh]
    dsimp only [h]
    linear_combination hΦ - hSpΦ
  have h2 : S p h - S (p * p) a * S (p * q) h = (S p a - S (p * p) a) * S (p * q) Φ := by
    have hSph : S p h = S p Φ - S (p * p) Φ := by
      simp only [h, map_sub, S_comp_S]
    have hSpqh : S (p * q) h = S (p * q) Φ - S (p * p * q) Φ := by
      simp only [h, map_sub, S_comp_S]
      have hcomm : p * q * p = p * p * q := by ring
      rw [hcomm]
    rw [hSph, hSpqh]
    linear_combination hSpΦ - hSppΦ
  rw [h1, h2]
  ring

/-- Fixed-point reduction for `g = Φ + J_{1/2} g`:
    `g - S_{1/2} g - (1/2) x g = Φ - S_{1/2} Φ`. -/
theorem fix_Jq_half_h_eq {Φ g : PowerSeries ℚ}
    (hg : g = Φ + Jq (1 / 2 : ℚ) g) :
    g - S (1 / 2 : ℚ) g - (1 / 2 : ℚ) • Mx g = Φ - S (1 / 2 : ℚ) Φ := by
  have hJq : Jq (1 / 2 : ℚ) g - S (1 / 2 : ℚ) (Jq (1 / 2 : ℚ) g) = (1 / 2 : ℚ) • Mx g := by
    have h := I_sub_S_comp_Jq (q := (1 / 2 : ℚ))
      (pow_succ_ne_one_of_pos_lt_one (by norm_num) (by norm_num)) g
    have hhalf : (1 - (1 / 2 : ℚ)) = (1 / 2 : ℚ) := by norm_num
    rwa [hhalf] at h
  have hSg : S (1 / 2 : ℚ) g = S (1 / 2 : ℚ) Φ + S (1 / 2 : ℚ) (Jq (1 / 2 : ℚ) g) := by
    simpa [map_add] using congrArg (S (1 / 2 : ℚ)) hg
  linear_combination hg - hSg + hJq

/-- Explicit second-level exponential refinement: `S_{1/4}(a_C) = (1 + e^{x/6}) / 2`. -/
theorem S_quarter_cantorA :
    S (1 / 4 : ℚ) cantorA = (1 / 2 : ℚ) • (1 + expSeries (1 / 6 : ℚ)) := by
  simp only [cantorA, S_smul, map_add, map_one, S_expSeries]
  norm_num

/-- **Second-Refinement Identity for `g = Fix(Φ_C; J_{1/2})`** (`DD_UNIFY.md` §A3):
    If `Φ = cantorA * S_{1/3} Φ` and `g = Φ + J_{1/2} g`, let
    `h := g - S_{1/2} g - (1/2) x g` and `a := cantorA`. Then
    `(a - S_{1/2} a)(S_{1/2} h - S_{1/4} a · S_{1/6} h) = (S_{1/2} a - S_{1/4} a)(h - a · S_{1/3} h)`. -/
theorem cantor_fix_Jq_half_second_refinement {Φ g : PowerSeries ℚ}
    (hΦ : Φ = cantorA * S (1 / 3 : ℚ) Φ)
    (hg : g = Φ + Jq (1 / 2 : ℚ) g) :
    let a := cantorA
    let h := g - S (1 / 2 : ℚ) g - (1 / 2 : ℚ) • Mx g
    (a - S (1 / 2 : ℚ) a) * (S (1 / 2 : ℚ) h - S (1 / 4 : ℚ) a * S (1 / 6 : ℚ) h) =
      (S (1 / 2 : ℚ) a - S (1 / 4 : ℚ) a) * (h - a * S (1 / 3 : ℚ) h) := by
  intro a h
  have hh : h = Φ - S (1 / 2 : ℚ) Φ := fix_Jq_half_h_eq hg
  rw [hh]
  have hgen := second_refinement_general (p := (1 / 2 : ℚ)) (q := (1 / 3 : ℚ)) hΦ
  have hp2 : (1 / 2 : ℚ) * (1 / 2 : ℚ) = 1 / 4 := by norm_num
  have hpq : (1 / 2 : ℚ) * (1 / 3 : ℚ) = 1 / 6 := by norm_num
  simpa only [hp2, hpq] using hgen

-- ============================================================================
-- 5. Gamma-Weighted Recurrence & General Γ-Gauge Pullback (Priority 5)
-- ============================================================================

/-- Rising factorial / Pochhammer symbol `(x)_n = ∏_{k=0}^{n-1} (x + k)`. -/
def rising (x : ℚ) (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (x + (k : ℚ))

@[simp] lemma rising_zero (x : ℚ) : rising x 0 = 1 := by
  simp [rising]

lemma rising_succ (x : ℚ) (n : ℕ) : rising x (n + 1) = rising x n * (x + (n : ℚ)) := by
  simp [rising, Finset.prod_range_succ]

lemma rising_pos_of_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rising_succ]
    have hxn : 0 < x + (n : ℚ) := by positivity
    exact mul_pos ih hxn

/-- Exact coefficients of `J^{1/2}(1/(1 - x))` in `series_ops.py` normalization:
    `c_n = n! / (3/2)_n = Γ(n + 1) Γ(3/2) / Γ(n + 3/2)`. -/
def J12_geom_coeff (n : ℕ) : ℚ :=
  (n.factorial : ℚ) / rising (3 / 2 : ℚ) n

/-- **Gamma-Weighted Recurrence for `J^{1/2}(1/(1 - x))`** (`DD_UNIFY.md` §B1):
    `(2n + 2) c_n = (2n + 3) c_{n+1}` for all `n : ℕ`. -/
theorem J12_geom_recurrence (n : ℕ) :
    (2 * (n : ℚ) + 2) * J12_geom_coeff n = (2 * (n : ℚ) + 3) * J12_geom_coeff (n + 1) := by
  unfold J12_geom_coeff
  rw [rising_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hr : rising (3 / 2 : ℚ) n ≠ 0 := ne_of_gt (rising_pos_of_pos (by norm_num) n)
  have h2 : (3 / 2 : ℚ) + (n : ℚ) ≠ 0 := by positivity
  field_simp [hr, h2]
  ring

/-- Fractional-weight operator `W_α : c_n ↦ (n! / (α + 1)_n) c_n` (matching `J^α` for `0 < α < 1`). -/
noncomputable def fracWeight (α : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n f * ((n.factorial : ℚ) / rising (α + 1) n)

/-- Diagonal `Γ`-gauge pullback `U_α : c_n ↦ ((α + 1)_n / n!) c_n` (`DD_CLOSURE.md` §1). -/
noncomputable def gammaGauge (α : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n f * (rising (α + 1) n / (n.factorial : ℚ))

/-- `U_α ∘ W_α = id` for any `α > -1`: unweighting `J^α` pulls `DD_Γ` back to pure `DD`. -/
theorem gammaGauge_comp_fracWeight {α : ℚ} (hα : -1 < α) (f : PowerSeries ℚ) :
    gammaGauge α (fracWeight α f) = f := by
  ext n
  simp only [gammaGauge, fracWeight, PowerSeries.coeff_mk]
  have hr : rising (α + 1) n ≠ 0 := ne_of_gt (rising_pos_of_pos (by linarith) n)
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hr, hf]

-- ============================================================================
-- 6. General First-Order DD Closure Lemmas (Priority 6, DD_CLOSURE.md)
-- ============================================================================

/-- Closure under `J`: if `f = a * S_q f + b` and `g = J f`, then
    `D g = a * S_q (D g) + b` (and `q • D g = a * D (S_q g) + q • b`). -/
theorem dd_closure_J {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = J f) :
    D g = a * S q (D g) + b := by
  have hDg : D g = f := by rw [hg, D_comp_J]
  rwa [hDg]

theorem dd_closure_J_Dfirst {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = J f) :
    q • D g = a * D (S q g) + q • b := by
  have h1 := dd_closure_J hf hg
  have h2 := congrArg (q • ·) h1
  rw [smul_add, ← Algebra.mul_smul_comm, ← D_comp_S] at h2
  exact h2

/-- Closure under `J^2`: if `f = a * S_q f + b` and `g = J (J f)`, then
    `D (D g) = a * S_q (D (D g)) + b`. -/
theorem dd_closure_J2 {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = J (J f)) :
    D (D g) = a * S q (D (D g)) + b := by
  have hDDg : D (D g) = f := by rw [hg, D_comp_J, D_comp_J]
  rwa [hDDg]

/-- Closure under `M_x`: if `f = a * S_q f + b` and `g = M_x f`, then
    `q • g = a * S_q g + q • M_x b`. -/
theorem dd_closure_Mx {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = Mx f) :
    q • g = a * S q g + q • Mx b := by
  have hSg : S q g = q • Mx (S q f) := by
    rw [hg, ← Mx_comp_S_mul]
  rw [hSg, hg]
  have hmul := congrArg (fun u => q • Mx u) hf
  simp only [Mx, mul_add, smul_add] at hmul ⊢
  rw [hmul, Algebra.mul_smul_comm]
  ring

/-- Closure under arbitrary scaling `S_c` (even incommensurate with `q`!):
    if `f = a * S_q f + b` and `g = S_c f`, then `g = (S_c a) * S_q g + S_c b`. -/
theorem dd_closure_S {q c : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = S c f) :
    g = S c a * S q g + S c b := by
  have h1 := congrArg (S c) hf
  rw [map_add, map_mul, S_comp_S, mul_comm c q, ← S_comp_S] at h1
  rwa [← hg] at h1

/-- Closure under Hadamard integral `H`:
    if `f = a * S_q f + b`, `f(0) = 0`, and `g = H f`, then
    `M_x (D g) = a * S_q (M_x (D g)) + b`. -/
theorem dd_closure_H {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hf0 : PowerSeries.constantCoeff f = 0) (hg : g = H f) :
    Mx (D g) = a * S q (Mx (D g)) + b := by
  have hMDg : Mx (D g) = f := by
    rw [hg, Mx_comp_D_comp_H, hf0, map_zero, sub_zero]
  rwa [hMDg]

/-- Closure under `Fix(·; M_x)`:
    if `f = a * S_q f + b` and `g = f + M_x g`, then
    `(1 - X) g = a * (1 - C q * X) * S_q g + b`. -/
theorem dd_closure_Fix_Mx {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = f + Mx g) :
    (1 - PowerSeries.X) * g = a * (1 - PowerSeries.C q * PowerSeries.X) * S q g + b := by
  have hf_eq : f = (1 - PowerSeries.X) * g := by
    dsimp only [Mx] at hg
    linear_combination -hg
  have hSf : S q f = (1 - PowerSeries.C q * PowerSeries.X) * S q g := by
    rw [hf_eq, map_mul, map_sub, map_one, S_X]
  linear_combination -hf_eq + hf + a * hSf

/-- Closure under `J_p` (general two-base `{q, p}`, and single-base when `p = q`):
    if `f = a * S_q f + b` and `g = J_p f` (with `p^(n+1) ≠ 1`), then
    `q • (g - S_p g) = a * (S_q g - S_{q p} g) + (q * (1 - p)) • M_x b`. -/
theorem dd_closure_Jp_twobase {q p : ℚ} {a b f g : PowerSeries ℚ}
    (hp : ∀ n : ℕ, p ^ (n + 1) ≠ 1)
    (hf : f = a * S q f + b) (hg : g = Jq p f) :
    q • (g - S p g) = a * (S q g - S (q * p) g) + (q * (1 - p)) • Mx b := by
  have h1 : g - S p g = (1 - p) • Mx f := by
    rw [hg]; exact I_sub_S_comp_Jq hp f
  have h2 : S q g - S (q * p) g = (q * (1 - p)) • Mx (S q f) := by
    have hSq := congrArg (S q) h1
    rw [map_sub, S_comp_S, S_smul, ← Mx_comp_S_mul, smul_smul, mul_comm (1 - p) q] at hSq
    exact hSq
  rw [h1, h2]
  have hmul := congrArg (fun u => (q * (1 - p)) • Mx u) hf
  simp only [Mx, mul_add, smul_add] at hmul ⊢
  rw [smul_smul, hmul, Algebra.mul_smul_comm]
  ring

/-- Commensurate specialization `p = q` stays in single-base `DD(q, K)` with order `s + 1`. -/
theorem dd_closure_Jq_single {q : ℚ} {a b f g : PowerSeries ℚ}
    (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1)
    (hf : f = a * S q f + b) (hg : g = Jq q f) :
    q • (g - S q g) = a * (S q g - S (q * q) g) + (q * (1 - q)) • Mx b :=
  dd_closure_Jp_twobase hq hf hg

/-- Closure under homogeneous products:
    if `f₁ = a₁ * S_q f₁` and `f₂ = a₂ * S_q f₂`, then `f₁ * f₂ = (a₁ * a₂) * S_q (f₁ * f₂)`. -/
theorem dd_closure_mul_homog {q : ℚ} {a₁ a₂ f₁ f₂ : PowerSeries ℚ}
    (h₁ : f₁ = a₁ * S q f₁) (h₂ : f₂ = a₂ * S q f₂) :
    f₁ * f₂ = (a₁ * a₂) * S q (f₁ * f₂) := by
  rw [map_mul]
  calc
    f₁ * f₂ = (a₁ * S q f₁) * (a₂ * S q f₂) := by rw [← h₁, ← h₂]
    _ = (a₁ * a₂) * (S q f₁ * S q f₂) := by ring

/-- Closure under `Fix(·; J)`:
    if `f = a * S_q f + b` and `g = f + J g`, then `D f = D g - g`, so substituting
    `h := D g - g` into the derivative-elimination rule gives a 2nd-order DD equation for `g`. -/
theorem dd_closure_Fix_J {q : ℚ} {a b f g : PowerSeries ℚ}
    (hf : f = a * S q f + b) (hg : g = f + J g) :
    let h := D g - g
    let R := h - q • (a * S q h) - D b
    D a ^ 2 * (h - D b) = (D a ^ 2 - a * D (D a)) * R + a * D a * D R := by
  intro h R
  have hDf : D f = h := by
    have hDg := congrArg D hg
    rw [map_add, D_comp_J] at hDg
    dsimp only [h]
    linear_combination -hDg
  have hpoly := derivative_elimination_poly hf
  dsimp only at hpoly
  rwa [hDf] at hpoly

end OperatorMapStage10DD
