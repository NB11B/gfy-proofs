import Mathlib
import OperatorMapStage10DD
import DDClosurePowerSeries
import MultiBaseOre
import MultiBaseFixClosure

/-!
# Target 1: Concrete Instantiations of Constant-Twist `MultiDDFieldCtx`

Instantiates `MultiBaseOre.MultiDDFieldCtx` and `MultiBaseOre.MultiDDModuleCtx` for
three fundamental classes of mathematics:
1. **(1a) q-shift (`σ(x) = qx`)** on `ℚ(x) ⊆ FractionRing (PowerSeries ℚ)` (`k = 1`):
   q-difference / q-holonomic equations, with concrete power-series identities and
   q-holonomic proofs for the q-exponential `e_q(x) = ∑ x^n / (q; q)_n` and the
   Euler product series `E_q(x) = ∑ (-1)^n q^{n(n-1)/2} x^n / (q; q)_n`, plus closure.
2. **(1b) Ordinary shift (`σ(x) = x + 1`)** on `ℚ(x) = FractionRing (Polynomial ℚ)`
   (`k = 1`, twist `q = 1`): differential-difference equations, with concrete example
   `1/x` satisfying `x · (1/x) - (x + 1) · S(1/x) = 0`, plus closure.
3. **(1c) Trivial `k = 0` case (`ρ = 0`)** on `ℚ(x) ⊆ FractionRing (PowerSeries ℚ)`:
   recovers D-finite / holonomic closure, with concrete example `exp(x)` and closure
   under `+`, `-`, `D`, `J`, `M_x`, and `Fix(·; J)`.

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators Classical
open OperatorMapStage10DD Stage11DDPowerSeries MultiBaseOre OreLean

namespace OreGeneral

-- Small helpers for MultiDDModuleCtx.eval and PowerSeries
private lemma eval_neg_op {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (P : MultiOreOp K k) (f : M) : mctx.eval (-P) f = -mctx.eval P f := by
  have h := mctx.eval_add_op P (-P) f
  rw [add_neg_cancel, mctx.eval_zero_op] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma eval_sub_op {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (P Q : MultiOreOp K k) (f : M) : mctx.eval (P - Q) f = mctx.eval P f - mctx.eval Q f := by
  rw [sub_eq_add_neg, mctx.eval_add_op, eval_neg_op, sub_eq_add_neg]

private lemma eval_smul_op {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (c : K) (P : MultiOreOp K k) (f : M) : mctx.eval (c • P) f = c • mctx.eval P f := by
  by_cases hc : c = 0
  · subst hc; simp [mctx.eval_zero_op]
  · unfold MultiDDModuleCtx.eval
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => by simp [smul_smul]

private lemma coeff_succ_X_mul' (f : PS) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, n)]
  · simp
  · intro p hp hne
    have hsum : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ 1 := by intro h1; apply hne; exact Prod.ext h1 (by omega)
    simp [PowerSeries.coeff_X, hp1]
  · intro hmem; exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : 1 + n = n + 1))).elim

private lemma coeff_zero_X_mul' (f : PS) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]; simp

-- ============================================================================
-- Section 1 (Target 1a): q-Shift (σ(x) = qx) — q-Difference & q-Holonomic
-- ============================================================================

section QShift

/-- Multi-base field context for a single q-shift `S_q` over `ℚ(x) = fracSubfield polySubring`. -/
noncomputable def qShiftFieldCtx (q : ℚ) (hq : q ≠ 0) :
    MultiDDFieldCtx (fracSubfield polySubring) 1 :=
  psMultiFieldCtx polySubring (fun _ => q) (fun _ => hq)
    C_mem_polySubring D_mem_polySubring (fun _ => S_mem_polySubring q)

/-- Multi-base module context for a single q-shift `S_q` on `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def qShiftModuleCtx (q : ℚ) (hq : q ≠ 0) :
    MultiDDModuleCtx (qShiftFieldCtx q hq) L :=
  psMultiModuleCtx polySubring (fun _ => q) (fun _ => hq)
    C_mem_polySubring D_mem_polySubring (fun _ => S_mem_polySubring q)

/-- A formal power series `f ∈ ℚ[[x]]` is q-holonomic (q-DD over `ℚ(x)`) if its image in
    `L = FractionRing (PowerSeries ℚ)` is multi-base DD in `qShiftModuleCtx q hq`. -/
def IsQHolonomic (q : ℚ) (hq : q ≠ 0) (f : PS) : Prop :=
  (qShiftModuleCtx q hq).IsMultiDD (ι f)

/-- The q-Pochhammer symbol `(q; q)_n = ∏_{k=1}^n (1 - q^k)`. -/
def qPochhammer (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => qPochhammer q n * (1 - q ^ (n + 1))

lemma qPochhammer_ne_zero {q : ℚ} (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    ∀ n : ℕ, qPochhammer q n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero (qPochhammer_ne_zero hq1 n) (sub_ne_zero.mpr (Ne.symm (hq1 n)))

/-- The q-exponential power series `e_q(x) = ∑_{n ≥ 0} x^n / (q; q)_n`. -/
noncomputable def qExp (q : ℚ) : PS :=
  PowerSeries.mk fun n => (qPochhammer q n)⁻¹

/-- Exact power-series q-difference equation for the q-exponential:
    `(1 - x) · e_q(x) = e_q(qx)`. -/
theorem qExp_qDiff_eq {q : ℚ} (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    (1 - PowerSeries.X) * qExp q = S q (qExp q) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul', sub_zero]
    simp [qExp, qPochhammer, S]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul']
    simp only [qExp, S, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    have hp : qPochhammer q n ≠ 0 := qPochhammer_ne_zero hq1 n
    have h1q : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq1 n))
    simp only [qPochhammer]
    field_simp [hp, h1q]
    ring

/-- The q-exponential `e_q(x)` is q-holonomic in `qShiftModuleCtx q hq`. -/
theorem qExp_isQHolonomic {q : ℚ} (hq : q ≠ 0) (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    IsQHolonomic q hq (qExp q) := by
  unfold IsQHolonomic
  rw [(qShiftModuleCtx q hq).isMultiDD_iff_isMultiDDHom]
  let c : fracSubfield polySubring :=
    ⟨ι (1 - PowerSeries.X), ι_mem_fracSubfield (polySubring.sub_mem polySubring.one_mem X_mem_polySubring)⟩
  let P : MultiOreOp (fracSubfield polySubring) 1 :=
    MultiDDModuleCtx.opConst c - MultiDDModuleCtx.opS (0 : Fin 1)
  have hP : P ≠ 0 := by
    intro h0
    let idx : MultiIdx 1 := (0, fun s => if s = (0 : Fin 1) then 1 else 0)
    have hval : P idx = 0 := by rw [h0]; rfl
    have hne : ((0, fun _ : Fin 1 => (0 : ℕ)) : MultiIdx 1) ≠ idx := by
      intro heq
      have := congrFun (congrArg Prod.snd heq) 0
      simp [idx] at this
    simp [P, idx, MultiDDModuleCtx.opConst, MultiDDModuleCtx.opS, hne] at hval
  refine ⟨P, hP, ?_⟩
  rw [eval_sub_op, (qShiftModuleCtx q hq).eval_opConst, eval_opS_eq]
  change ι (1 - PowerSeries.X) * ι (qExp q) - SL q hq (ι (qExp q)) = 0
  rw [← map_mul, SL_ι, qExp_qDiff_eq hq1, sub_self]

/-- The Euler q-product power series `E_q(x) = ∑_{n ≥ 0} (-1)^n q^{n(n-1)/2} x^n / (q; q)_n`,
    representing `∏_{k ≥ 0} (1 - q^k x)`. -/
noncomputable def qEuler (q : ℚ) : PS :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n * q ^ (n * (n - 1) / 2) * (qPochhammer q n)⁻¹

/-- Exact power-series q-difference equation for the Euler q-product:
    `E_q(x) = (1 - x) · E_q(qx)`. -/
theorem qEuler_qDiff_eq {q : ℚ} (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    qEuler q = (1 - PowerSeries.X) * S q (qEuler q) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul', sub_zero]
    simp [qEuler, qPochhammer, S]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul']
    simp only [qEuler, S, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    have hp : qPochhammer q n ≠ 0 := qPochhammer_ne_zero hq1 n
    have h1q : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq1 n))
    have hexp : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
        simp
    simp only [qPochhammer, Nat.add_sub_cancel, hexp]
    field_simp [hp, h1q]
    rw [pow_add, pow_succ, pow_succ]
    ring

/-- The Euler q-product `E_q(x)` is q-holonomic in `qShiftModuleCtx q hq`. -/
theorem qEuler_isQHolonomic {q : ℚ} (hq : q ≠ 0) (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    IsQHolonomic q hq (qEuler q) := by
  unfold IsQHolonomic
  rw [(qShiftModuleCtx q hq).isMultiDD_iff_isMultiDDHom]
  let c : fracSubfield polySubring :=
    ⟨ι (1 - PowerSeries.X), ι_mem_fracSubfield (polySubring.sub_mem polySubring.one_mem X_mem_polySubring)⟩
  let P : MultiOreOp (fracSubfield polySubring) 1 :=
    MultiDDModuleCtx.opConst 1 - c • MultiDDModuleCtx.opS (0 : Fin 1)
  have hP : P ≠ 0 := by
    intro h0
    have hval : P (0, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : ((0, fun s => if s = (0 : Fin 1) then 1 else 0) : MultiIdx 1) ≠ (0, fun _ => 0) := by
      intro heq
      have := congrFun (congrArg Prod.snd heq) 0
      simp at this
    simp [P, MultiDDModuleCtx.opConst, MultiDDModuleCtx.opS, hne] at hval
  refine ⟨P, hP, ?_⟩
  rw [eval_sub_op, eval_smul_op, (qShiftModuleCtx q hq).eval_opConst, eval_opS_eq, one_smul]
  change ι (qEuler q) - ι (1 - PowerSeries.X) * SL q hq (ι (qEuler q)) = 0
  rw [SL_ι, ← map_mul, ← qEuler_qDiff_eq hq1, sub_self]

/-- Closure of q-holonomic series under addition. -/
theorem qHolonomic_add {q : ℚ} (hq : q ≠ 0) {f g : PS}
    (hf : IsQHolonomic q hq f) (hg : IsQHolonomic q hq g) :
    IsQHolonomic q hq (f + g) := by
  unfold IsQHolonomic at *; rw [map_add]
  exact (qShiftModuleCtx q hq).isMultiDD_add hf hg

/-- Closure of q-holonomic series under differentiation `D`. -/
theorem qHolonomic_D {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsQHolonomic q hq f) :
    IsQHolonomic q hq (D f) := by
  have h := (qShiftModuleCtx q hq).isMultiDD_D hf
  change (qShiftModuleCtx q hq).IsMultiDD (DL (ι f)) at h
  rw [DL_ι] at h
  exact h

/-- Closure of q-holonomic series under the q-shift `S_q`. -/
theorem qHolonomic_Sq {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsQHolonomic q hq f) :
    IsQHolonomic q hq (S q f) := by
  have h := isMultiDD_S (qShiftModuleCtx q hq) (0 : Fin 1) hf
  change (qShiftModuleCtx q hq).IsMultiDD (SL q hq (ι f)) at h
  rw [SL_ι] at h
  exact h

/-- Closure of q-holonomic series under `Fix(·; J_q)`. -/
theorem qHolonomic_fix_Jq {q : ℚ} (hq : q ≠ 0) (hq1 : ∀ n : ℕ, q ^ (n + 1) ≠ 1)
    {f g : PS} (hf : IsQHolonomic q hq f) (hg : g = f + Jq q g) :
    IsQHolonomic q hq g :=
  isMultiDD_R_fix_Jq polySubring (fun _ => q) (fun _ => hq)
    C_mem_polySubring D_mem_polySubring (fun _ => S_mem_polySubring q)
    X_mem_polySubring (0 : Fin 1) hq1 hg hf

end QShift

-- ============================================================================
-- Section 2 (Target 1b): Ordinary Shift (σ(x) = x + 1) on ℚ(x), Twist q = 1
-- ============================================================================

section OrdinaryShift

/-- The rational function field `ℚ(x) = FractionRing (Polynomial ℚ)`. -/
abbrev RatFuncQ := FractionRing (Polynomial ℚ)

/-- Canonical embedding `ℚ[x] →+* ℚ(x)`. -/
noncomputable abbrev ιP : Polynomial ℚ →+* RatFuncQ := algebraMap (Polynomial ℚ) RatFuncQ

lemma ιP_injective : Function.Injective ιP := IsFractionRing.injective (Polynomial ℚ) RatFuncQ

/-- The polynomial shift endomorphism `p(x) ↦ p(x + 1)`. -/
noncomputable def shiftPoly : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)

/-- The inverse polynomial shift `p(x) ↦ p(x - 1)`. -/
noncomputable def shiftPolyInv : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)

lemma shiftPoly_comp_inv (p : Polynomial ℚ) : shiftPolyInv (shiftPoly p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    have hX1 : shiftPolyInv (Polynomial.X + 1) = Polynomial.X := by
      simp [shiftPolyInv]
    change shiftPolyInv (Polynomial.eval₂ Polynomial.C (Polynomial.X + 1) (Polynomial.monomial n a)) = _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, hX1]
    simp [shiftPolyInv, Polynomial.C_mul_X_pow_eq_monomial]

lemma shiftPoly_injective : Function.Injective shiftPoly :=
  Function.LeftInverse.injective shiftPoly_comp_inv

/-- The shift automorphism `σ(f)(x) = f(x + 1)` on `ℚ(x)`. -/
noncomputable def shiftRat : RatFuncQ →+* RatFuncQ :=
  IsFractionRing.lift (g := ιP.comp shiftPoly) (ιP_injective.comp shiftPoly_injective)

lemma shiftRat_ιP (p : Polynomial ℚ) : shiftRat (ιP p) = ιP (shiftPoly p) :=
  IsFractionRing.lift_algebraMap _ p

lemma shiftRat_injective : Function.Injective shiftRat := by
  intro u v huv
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) u
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) v
  have hb0 : ιP b ≠ 0 := by
    intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hb (ιP_injective (h.trans (map_zero ιP).symm))
  have hd0 : ιP d ≠ 0 := by
    intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp hd (ιP_injective (h.trans (map_zero ιP).symm))
  have hsb0 : ιP (shiftPoly b) ≠ 0 := by
    intro h
    have h1 : shiftPoly b = 0 := ιP_injective (h.trans (map_zero ιP).symm)
    exact mem_nonZeroDivisors_iff_ne_zero.mp hb (shiftPoly_injective (h1.trans (map_zero shiftPoly).symm))
  have hsd0 : ιP (shiftPoly d) ≠ 0 := by
    intro h
    have h1 : shiftPoly d = 0 := ιP_injective (h.trans (map_zero ιP).symm)
    exact mem_nonZeroDivisors_iff_ne_zero.mp hd (shiftPoly_injective (h1.trans (map_zero shiftPoly).symm))
  rw [map_div₀, map_div₀, shiftRat_ιP, shiftRat_ιP, shiftRat_ιP, shiftRat_ιP] at huv
  rw [div_eq_div_iff hsb0 hsd0] at huv
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at huv
  have hpol : a * d = c * b := shiftPoly_injective (ιP_injective huv)
  rw [div_eq_div_iff hb0 hd0, ← map_mul, ← map_mul, hpol]

/-- Helper: quotient-rule derivation on `ℚ(x) = FractionRing (Polynomial ℚ)`. -/
noncomputable def derivRat (u : RatFuncQ) : RatFuncQ :=
  Localization.liftOn u
    (fun (p : Polynomial ℚ) (q : nonZeroDivisors (Polynomial ℚ)) =>
      (ιP (Polynomial.derivative p * q.1 - p * Polynomial.derivative q.1)) /
        (ιP q.1 * ιP q.1))
    (by
      intro a c b d h
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨k, hk⟩
      have hb0 : (b : Polynomial ℚ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hd0 : (d : Polynomial ℚ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
      have hk0 : (k : Polynomial ℚ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp k.2
      have hbd : a * d.1 = c * b.1 := mul_left_cancel₀ hk0 (by linear_combination hk)
      have hderiv := congrArg Polynomial.derivative hbd
      simp only [Polynomial.derivative_mul] at hderiv
      have hb0' : ιP b.1 ≠ 0 := fun h0 => hb0 (ιP_injective (h0.trans (map_zero ιP).symm))
      have hd0' : ιP d.1 ≠ 0 := fun h0 => hd0 (ιP_injective (h0.trans (map_zero ιP).symm))
      rw [div_eq_div_iff (mul_ne_zero hb0' hb0') (mul_ne_zero hd0' hd0')]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      have h1 : (Polynomial.derivative a * b.1 - a * Polynomial.derivative b.1) * (d.1 * d.1) -
          (Polynomial.derivative c * d.1 - c * Polynomial.derivative d.1) * (b.1 * b.1) =
          (Polynomial.derivative a * d.1 + a * Polynomial.derivative d.1 -
            (Polynomial.derivative c * b.1 + c * Polynomial.derivative b.1)) * (b.1 * d.1) -
          (a * d.1 - c * b.1) * (Polynomial.derivative b.1 * d.1 + b.1 * Polynomial.derivative d.1) := by
        ring
      have h2 : (Polynomial.derivative a * b.1 - a * Polynomial.derivative b.1) * (d.1 * d.1) -
          (Polynomial.derivative c * d.1 - c * Polynomial.derivative d.1) * (b.1 * b.1) = 0 := by
        rw [h1, hderiv, hbd]; ring
      exact sub_eq_zero.mp h2)

lemma derivRat_mk (a : Polynomial ℚ) (b : nonZeroDivisors (Polynomial ℚ)) :
    derivRat (Localization.mk a b) =
      ιP (Polynomial.derivative a * b.1 - a * Polynomial.derivative b.1) /
        (ιP b.1 * ιP b.1) :=
  Localization.liftOn_mk _ _ a b

lemma derivRat_div (a b : Polynomial ℚ) (hb : b ≠ 0) :
    derivRat (ιP a / ιP b) =
      ιP (Polynomial.derivative a * b - a * Polynomial.derivative b) / (ιP b * ιP b) := by
  have hmem : b ∈ nonZeroDivisors (Polynomial ℚ) := mem_nonZeroDivisors_iff_ne_zero.mpr hb
  have hmk : ιP a / ιP b = Localization.mk a ⟨b, hmem⟩ := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk, derivRat_mk]

lemma derivRat_ιP (a : Polynomial ℚ) : derivRat (ιP a) = ιP (Polynomial.derivative a) := by
  have h1 : ιP a = ιP a / ιP 1 := by simp
  rw [h1, derivRat_div a 1 one_ne_zero]
  simp [Polynomial.derivative_one]

lemma derivRat_add (u v : RatFuncQ) : derivRat (u + v) = derivRat u + derivRat v := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) u
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) v
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hb0' : ιP b ≠ 0 := fun h0 => hb0 (ιP_injective (h0.trans (map_zero ιP).symm))
  have hd0' : ιP d ≠ 0 := fun h0 => hd0 (ιP_injective (h0.trans (map_zero ιP).symm))
  have hsum : ιP a / ιP b + ιP c / ιP d = ιP (a * d + c * b) / ιP (b * d) := by
    rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb0', hd0']
  rw [hsum, derivRat_div _ _ (mul_ne_zero hb0 hd0), derivRat_div _ _ hb0, derivRat_div _ _ hd0]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hb0', hd0']
  ring

lemma derivRat_mul (u v : RatFuncQ) : derivRat (u * v) = derivRat u * v + u * derivRat v := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) u
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) v
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hb0' : ιP b ≠ 0 := fun h0 => hb0 (ιP_injective (h0.trans (map_zero ιP).symm))
  have hd0' : ιP d ≠ 0 := fun h0 => hd0 (ιP_injective (h0.trans (map_zero ιP).symm))
  have hprod : (ιP a / ιP b) * (ιP c / ιP d) = ιP (a * c) / ιP (b * d) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hprod, derivRat_div _ _ (mul_ne_zero hb0 hd0), derivRat_div _ _ hb0, derivRat_div _ _ hd0]
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hb0', hd0']
  ring

lemma derivative_shiftPoly (p : Polynomial ℚ) :
    Polynomial.derivative (shiftPoly p) = shiftPoly (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    cases n with
    | zero =>
      simp [shiftPoly]
    | succ n =>
      change Polynomial.derivative (Polynomial.eval₂ Polynomial.C (Polynomial.X + 1) (Polynomial.monomial (n + 1) a)) =
        Polynomial.eval₂ Polynomial.C (Polynomial.X + 1) (Polynomial.derivative (Polynomial.monomial (n + 1) a))
      rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_one, add_zero, mul_one, Nat.add_sub_cancel, map_mul,
        Nat.cast_add, Nat.cast_one]
      ring

lemma derivRat_shiftRat (u : RatFuncQ) : derivRat (shiftRat u) = shiftRat (derivRat u) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) u
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hsb0 : shiftPoly b ≠ 0 := fun h => hb0 (shiftPoly_injective (h.trans (map_zero _).symm))
  rw [map_div₀, shiftRat_ιP, shiftRat_ιP, derivRat_div _ _ hsb0, derivRat_div _ _ hb0,
      map_div₀, map_mul, shiftRat_ιP, shiftRat_ιP]
  simp only [map_sub, map_mul, derivative_shiftPoly]

/-- **Target 1b**: `MultiDDFieldCtx` on `ℚ(x)` with derivation `d/dx` and ordinary shift
    `σ(x) = x + 1` (constant twist `q = 1`). -/
noncomputable def shiftFieldCtx : MultiDDFieldCtx RatFuncQ 1 where
  q _ := 1
  hq_ne _ := one_ne_zero
  δ := derivRat
  δ_add := derivRat_add
  δ_mul := derivRat_mul
  δ_q _ := by
    have h1 : (1 : RatFuncQ) = ιP 1 := (map_one ιP).symm
    rw [h1, derivRat_ιP, Polynomial.derivative_one, map_zero]
  σ _ := shiftRat
  σ_injective _ := shiftRat_injective
  σ_comm _ _ _ := rfl
  σ_q _ _ := map_one shiftRat
  δ_σ _ a := by rw [one_mul, derivRat_shiftRat]

/-- Module context for the ordinary shift `σ(x) = x + 1` acting on `ℚ(x)`. -/
noncomputable def shiftModuleCtx : MultiDDModuleCtx shiftFieldCtx RatFuncQ where
  D :=
    { toFun := derivRat
      map_zero' := by
        have h : derivRat (ιP 0) = ιP (Polynomial.derivative 0) := derivRat_ιP 0
        simpa using h
      map_add' := derivRat_add }
  S _ := shiftRat.toAddMonoidHom
  S_comm _ _ _ := rfl
  D_smul c m := derivRat_mul c m
  S_smul _ c m := map_mul shiftRat c m
  D_S _ m := by simp [shiftFieldCtx, derivRat_shiftRat]
  one := 1
  D_one := by
    change derivRat 1 = 0
    have h : derivRat (ιP 1) = ιP (Polynomial.derivative 1) := derivRat_ιP 1
    simpa [Polynomial.derivative_one] using h
  S_one _ := map_one shiftRat

/-- Concrete difference equation on `ℚ(x)`: `f(x) = 1/x` satisfies
    `x · f(x) - (x + 1) · f(x + 1) = 0`. -/
theorem invX_shift_eq :
    ιP Polynomial.X * (ιP Polynomial.X)⁻¹ -
      ιP (Polynomial.X + 1) * shiftRat (ιP Polynomial.X)⁻¹ = 0 := by
  have hX : ιP Polynomial.X ≠ 0 := fun h =>
    Polynomial.X_ne_zero (ιP_injective (h.trans (map_zero ιP).symm))
  have hX1 : ιP (Polynomial.X + 1) ≠ 0 := by
    intro h
    have h0 : (Polynomial.X + 1 : Polynomial ℚ) = 0 := ιP_injective (h.trans (map_zero ιP).symm)
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    simp [Polynomial.coeff_one] at h1
  have hsX : shiftRat (ιP Polynomial.X) = ιP (Polynomial.X + 1) := by
    rw [shiftRat_ιP]; simp [shiftPoly]
  rw [map_inv₀, hsX, mul_inv_cancel₀ hX, mul_inv_cancel₀ hX1, sub_self]

/-- `1/x` is differential-difference (`IsMultiDD`) in `shiftModuleCtx`. -/
theorem invX_isShiftDD : shiftModuleCtx.IsMultiDD (ιP Polynomial.X)⁻¹ := by
  rw [shiftModuleCtx.isMultiDD_iff_isMultiDDHom]
  let P : MultiOreOp RatFuncQ 1 :=
    MultiDDModuleCtx.opConst (ιP Polynomial.X) -
      (ιP (Polynomial.X + 1)) • MultiDDModuleCtx.opS (0 : Fin 1)
  have hP : P ≠ 0 := by
    intro h0
    have hval : P (0, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : ((0, fun s => if s = (0 : Fin 1) then 1 else 0) : MultiIdx 1) ≠ (0, fun _ => 0) := by
      intro heq
      have := congrFun (congrArg Prod.snd heq) 0
      simp at this
    simp only [P, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, MultiDDModuleCtx.opConst,
      MultiDDModuleCtx.opS, Finsupp.single_apply, ite_true, ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, sub_zero] at hval
    exact Polynomial.X_ne_zero (ιP_injective (hval.trans (map_zero ιP).symm))
  refine ⟨P, hP, ?_⟩
  rw [eval_sub_op, eval_smul_op, shiftModuleCtx.eval_opConst, eval_opS_eq]
  exact invX_shift_eq

/-- Closure of ordinary-shift DD functions under `+`, `D`, and `S`. -/
theorem shiftDD_add {f g : RatFuncQ}
    (hf : shiftModuleCtx.IsMultiDD f) (hg : shiftModuleCtx.IsMultiDD g) :
    shiftModuleCtx.IsMultiDD (f + g) :=
  shiftModuleCtx.isMultiDD_add hf hg

theorem shiftDD_D {f : RatFuncQ} (hf : shiftModuleCtx.IsMultiDD f) :
    shiftModuleCtx.IsMultiDD (derivRat f) :=
  shiftModuleCtx.isMultiDD_D hf

theorem shiftDD_S {f : RatFuncQ} (hf : shiftModuleCtx.IsMultiDD f) :
    shiftModuleCtx.IsMultiDD (shiftRat f) :=
  isMultiDD_S shiftModuleCtx (0 : Fin 1) hf

end OrdinaryShift

-- ============================================================================
-- Section 3 (Target 1c): Trivial k = 0 Case — D-Finite / Holonomic Closure
-- ============================================================================

section DFinite

/-- **Target 1c**: `MultiDDFieldCtx` at `k = 0` over `ℚ(x) = fracSubfield polySubring`
    (the ordinary differential / Weyl-algebra case, `ρ = 0`). -/
noncomputable def dfiniteFieldCtx : MultiDDFieldCtx (fracSubfield polySubring) 0 :=
  psMultiFieldCtx polySubring Fin.elim0 (fun r => Fin.elim0 r)
    C_mem_polySubring D_mem_polySubring (fun r => Fin.elim0 r)

/-- Module context at `k = 0` on `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def dfiniteModuleCtx : MultiDDModuleCtx dfiniteFieldCtx L :=
  psMultiModuleCtx polySubring Fin.elim0 (fun r => Fin.elim0 r)
    C_mem_polySubring D_mem_polySubring (fun r => Fin.elim0 r)

/-- A formal power series `f ∈ ℚ[[x]]` is D-finite (holonomic) if it is `k = 0` multi-base DD
    over `ℚ(x)`. -/
def IsDFinite (f : PS) : Prop :=
  dfiniteModuleCtx.IsMultiDD (ι f)

private lemma opD_sub_one_ne_zero :
    (MultiDDModuleCtx.opD - MultiDDModuleCtx.opConst (1 : fracSubfield polySubring) :
      MultiOreOp (fracSubfield polySubring) 0) ≠ 0 := by
  intro h0
  have hval := congrArg (fun T : MultiOreOp (fracSubfield polySubring) 0 => T (1, fun _ => 0)) h0
  have hne : ((0, fun _ : Fin 0 => (0 : ℕ)) : MultiIdx 0) ≠ (1, fun _ => 0) := by
    intro heq; have := congrArg Prod.fst heq; norm_num at this
  simp [MultiDDModuleCtx.opD, MultiDDModuleCtx.opConst] at hval

/-- Concrete D-finite example: `exp(x) = expSeries 1` satisfies `(D - 1) exp(x) = 0`,
    hence is D-finite. -/
theorem expSeries_one_isDFinite : IsDFinite (expSeries 1) := by
  unfold IsDFinite
  rw [dfiniteModuleCtx.isMultiDD_iff_isMultiDDHom]
  refine ⟨MultiDDModuleCtx.opD - MultiDDModuleCtx.opConst 1, opD_sub_one_ne_zero, ?_⟩
  rw [eval_sub_op, dfiniteModuleCtx.eval_opD, dfiniteModuleCtx.eval_opConst, one_smul]
  change DL (ι (expSeries 1)) - ι (expSeries 1) = 0
  rw [DL_ι]
  have hDexp : D (expSeries 1) = expSeries 1 := by
    ext n
    rw [D, PowerSeries.coeff_derivative]
    simp [expSeries, Nat.factorial_succ]
    field_simp
  rw [hDexp, sub_self]

/-- D-finite closure under addition (from `MultiBaseOre.isMultiDD_add` at `k = 0`). -/
theorem dfinite_add {f g : PS} (hf : IsDFinite f) (hg : IsDFinite g) :
    IsDFinite (f + g) := by
  unfold IsDFinite at *; rw [map_add]
  exact dfiniteModuleCtx.isMultiDD_add hf hg

/-- D-finite closure under subtraction. -/
theorem dfinite_sub {f g : PS} (hf : IsDFinite f) (hg : IsDFinite g) :
    IsDFinite (f - g) := by
  unfold IsDFinite at *; rw [map_sub]
  exact dfiniteModuleCtx.isMultiDD_sub hf hg

/-- D-finite closure under differentiation `D`. -/
theorem dfinite_D {f : PS} (hf : IsDFinite f) : IsDFinite (D f) := by
  have h := dfiniteModuleCtx.isMultiDD_D hf
  change dfiniteModuleCtx.IsMultiDD (DL (ι f)) at h
  rw [DL_ι] at h
  exact h

private lemma D_J_eq (f : PS) : D (J f) = f := by
  ext n
  rw [D, PowerSeries.coeff_derivative]
  simp [J]
  field_simp

/-- D-finite closure under integration `J` (pullback by `D`, since `D(J f) = f`). -/
theorem dfinite_J {f : PS} (hf : IsDFinite f) : IsDFinite (J f) := by
  unfold IsDFinite at *
  have hDJ : dfiniteModuleCtx.eval MultiDDModuleCtx.opD (ι (J f)) = ι f := by
    rw [dfiniteModuleCtx.eval_opD]
    change DL (ι (J f)) = ι f
    rw [DL_ι, D_J_eq]
  exact dfiniteModuleCtx.isMultiDD_of_eval_op MultiDDModuleCtx.opD_ne_zero (hDJ ▸ hf)

/-- D-finite closure under multiplication by `x` (`M_x`). -/
theorem dfinite_Mx {f : PS} (hf : IsDFinite f) : IsDFinite (Mx f) := by
  unfold IsDFinite at *
  have hMx : ι (Mx f) = (⟨ι PowerSeries.X, ι_mem_fracSubfield X_mem_polySubring⟩ :
      fracSubfield polySubring) • ι f := by
    simp [Mx, Subfield.smul_def, map_mul]
  rw [hMx]
  exact dfiniteModuleCtx.isMultiDD_smul _ hf

/-- D-finite closure under `Fix(·; J)` (`g = f + J g`, since `(D - 1) g = D f`). -/
theorem dfinite_fix_J {f g : PS} (hf : IsDFinite f) (hg : g = f + J g) :
    IsDFinite g := by
  have hD : D g - g = D f := by
    have h1 : D g = D f + D (J g) := by conv_lhs => rw [hg]; rw [map_add]
    rw [D_J_eq] at h1
    exact sub_eq_of_eq_add h1
  have heval : dfiniteModuleCtx.eval (MultiDDModuleCtx.opD - MultiDDModuleCtx.opConst 1) (ι g) =
      ι (D f) := by
    rw [eval_sub_op, dfiniteModuleCtx.eval_opD, dfiniteModuleCtx.eval_opConst, one_smul]
    change DL (ι g) - ι g = ι (D f)
    rw [DL_ι, ← map_sub, hD]
  exact dfiniteModuleCtx.isMultiDD_of_eval_op opD_sub_one_ne_zero (heval.symm ▸ dfinite_D hf)

end DFinite

end OreGeneral
