import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# Stage 5 Operator Map — Parameterized Size-n Recursion & All-n Theorems (Lean 4)

1. All-n impossibility for Family A (one-variable rational iteration of arbitrary size n):
   Every rational AST evaluates to a rational function P(x, a) / Q(x, a), so any limit on an
   open interval satisfies a nontrivial polynomial equation
   R(x, F(x)) = 0. Using a general complex-exponential transcendence theorem on open intervals,
   exp, ln, sin, and cos are proved unreachable by Family A at EVERY size n.

2. Load-bearing Stage 5 Family C routes (counter renamed to k):
   - n = 3 (complete): A0 = 1 shifted exponential recurrences (strict from {add, div, mul},
     and mul-free on x ≠ 0 from {add, div} alone, eliminating the A0 = 0 charge).
   - n = 7, 8 (separable hypergeometric C_sep): exact enumerated recurrences for cos, cosh,
     sinh, sin (all strict on ℝ), artanh (strict on (-1, 1)).

The ln identity below was also supplied as a hand bridge in the earlier analysis.
The separate composition tier uses composition_ln_strict, whose expression was enumerated.

3. Separate mechanical Extension E1 (kept outside primary results):
   - Strict Newton iteration for ln(x) using exp in the step pool: a' = a + x / exp(a) - 1.

Zero sorry, zero native_decide, standard Lean axioms only.
-/

namespace OperatorMapStage5

open Filter Topology Real BigOperators Polynomial

-- ============================================================================
-- 0. Partial Iteration Infrastructure (matching Stage 4 convention)
-- ============================================================================

def partialIter {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | m + 1, x => (partialIter f m x).bind f

def PartialConverges (u : ℕ → Option ℝ) (L : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ m, u m = some (v m)) ∧ Tendsto v atTop (𝓝 L)

-- ============================================================================
-- 1. All-n Impossibility for Family A (Arbitrary Size n)
-- ============================================================================

/-- Exact AST grammar for Family A over the 9 rational operators and constants {1, 2}. -/
inductive RatExpr : Type
  | varA : RatExpr
  | varX : RatExpr
  | one  : RatExpr
  | two  : RatExpr
  | inv  : RatExpr → RatExpr
  | half : RatExpr → RatExpr
  | minus : RatExpr → RatExpr
  | sqr  : RatExpr → RatExpr
  | add  : RatExpr → RatExpr → RatExpr
  | sub  : RatExpr → RatExpr → RatExpr
  | mul  : RatExpr → RatExpr → RatExpr
  | div  : RatExpr → RatExpr → RatExpr
  | avg  : RatExpr → RatExpr → RatExpr

/-- Operator-node size of a RatExpr (unbounded parameter n). -/
def RatExpr.size : RatExpr → ℕ
  | .varA | .varX | .one | .two => 0
  | .inv e | .half e | .minus e | .sqr e => 1 + e.size
  | .add e1 e2 | .sub e1 e2 | .mul e1 e2 | .div e1 e2 | .avg e1 e2 => 1 + e1.size + e2.size

/-- Partial real evaluation of a RatExpr, recording division by zero as none. -/
noncomputable def RatExpr.evalOpt : RatExpr → ℝ → ℝ → Option ℝ
  | .varA, _, a => some a
  | .varX, x, _ => some x
  | .one,  _, _ => some 1
  | .two,  _, _ => some 2
  | .inv e, x, a => (e.evalOpt x a).bind fun v => if v = 0 then none else some v⁻¹
  | .half e, x, a => (e.evalOpt x a).map fun v => v / 2
  | .minus e, x, a => (e.evalOpt x a).map fun v => -v
  | .sqr e, x, a => (e.evalOpt x a).map fun v => v * v
  | .add e1 e2, x, a => (e1.evalOpt x a).bind fun u => (e2.evalOpt x a).map fun v => u + v
  | .sub e1 e2, x, a => (e1.evalOpt x a).bind fun u => (e2.evalOpt x a).map fun v => u - v
  | .mul e1 e2, x, a => (e1.evalOpt x a).bind fun u => (e2.evalOpt x a).map fun v => u * v
  | .div e1 e2, x, a => (e1.evalOpt x a).bind fun u => (e2.evalOpt x a).bind fun v =>
      if v = 0 then none else some (u / v)
  | .avg e1 e2, x, a => (e1.evalOpt x a).bind fun u => (e2.evalOpt x a).map fun v => (u + v) / 2

/-- Evaluate a bivariate polynomial R ∈ ℝ[X][A] at (x, a). -/
noncomputable def evalBiv (R : Polynomial (Polynomial ℝ)) (x a : ℝ) : ℝ :=
  (R.map (Polynomial.evalRingHom x)).eval a

@[simp] lemma evalBiv_add (P Q : Polynomial (Polynomial ℝ)) (x a : ℝ) :
    evalBiv (P + Q) x a = evalBiv P x a + evalBiv Q x a := by
  simp [evalBiv]

@[simp] lemma evalBiv_sub (P Q : Polynomial (Polynomial ℝ)) (x a : ℝ) :
    evalBiv (P - Q) x a = evalBiv P x a - evalBiv Q x a := by
  simp [evalBiv]

@[simp] lemma evalBiv_neg (P : Polynomial (Polynomial ℝ)) (x a : ℝ) :
    evalBiv (-P) x a = -evalBiv P x a := by
  simp [evalBiv]

@[simp] lemma evalBiv_mul (P Q : Polynomial (Polynomial ℝ)) (x a : ℝ) :
    evalBiv (P * Q) x a = evalBiv P x a * evalBiv Q x a := by
  simp [evalBiv]

@[simp] lemma evalBiv_one (x a : ℝ) : evalBiv 1 x a = 1 := by simp [evalBiv]
@[simp] lemma evalBiv_C (p : Polynomial ℝ) (x a : ℝ) : evalBiv (C p) x a = p.eval x := by simp [evalBiv]
@[simp] lemma evalBiv_X (x a : ℝ) : evalBiv X x a = a := by simp [evalBiv]

/-- Every RatExpr of arbitrary size n has an exact bivariate polynomial fraction representation. -/
theorem ratExpr_poly_repr (e : RatExpr) :
    ∃ P Q : Polynomial (Polynomial ℝ), ∀ x a v,
      e.evalOpt x a = some v → evalBiv Q x a ≠ 0 ∧ v * evalBiv Q x a = evalBiv P x a := by
  induction e with
  | varA =>
    refine ⟨X, 1, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt, Option.some.injEq] at h
    subst h; simp
  | varX =>
    refine ⟨C X, 1, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt, Option.some.injEq] at h
    subst h; simp
  | one =>
    refine ⟨1, 1, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt, Option.some.injEq] at h
    subst h; simp
  | two =>
    refine ⟨C (C 2), 1, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt, Option.some.injEq] at h
    subst h; simp
  | inv e ih =>
    rcases ih with ⟨P, Q, hPQ⟩
    refine ⟨Q, P, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he : e.evalOpt x a with
    | none => simp [he] at h
    | some w =>
      rw [he] at h; simp only [Option.bind_some] at h
      split_ifs at h with hw
      have hv : w⁻¹ = v := Option.some.inj h
      rcases hPQ x a w he with ⟨hQ, hrel⟩
      have hP : evalBiv P x a ≠ 0 := by rw [← hrel]; exact mul_ne_zero hw hQ
      refine ⟨hP, ?_⟩
      rw [← hv, ← hrel]; field_simp [hw]
  | half e ih =>
    rcases ih with ⟨P, Q, hPQ⟩
    refine ⟨P, C (C 2) * Q, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he : e.evalOpt x a with
    | none => simp [he] at h
    | some w =>
      rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
      rcases hPQ x a w he with ⟨hQ, hrel⟩
      rw [← h]; refine ⟨by simp [hQ], ?_⟩
      simp only [evalBiv_mul, evalBiv_C, Polynomial.eval_C]; linarith
  | minus e ih =>
    rcases ih with ⟨P, Q, hPQ⟩
    refine ⟨-P, Q, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he : e.evalOpt x a with
    | none => simp [he] at h
    | some w =>
      rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
      rcases hPQ x a w he with ⟨hQ, hrel⟩
      rw [← h]; exact ⟨hQ, by simp [← hrel]⟩
  | sqr e ih =>
    rcases ih with ⟨P, Q, hPQ⟩
    refine ⟨P * P, Q * Q, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he : e.evalOpt x a with
    | none => simp [he] at h
    | some w =>
      rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
      rcases hPQ x a w he with ⟨hQ, hrel⟩
      rw [← h]; refine ⟨by simp [hQ], ?_⟩
      simp only [evalBiv_mul]; linear_combination (w * evalBiv Q x a + evalBiv P x a) * hrel
  | add e1 e2 ih1 ih2 =>
    rcases ih1 with ⟨P1, Q1, h1⟩; rcases ih2 with ⟨P2, Q2, h2⟩
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he1 : e1.evalOpt x a with
    | none => simp [he1] at h
    | some u =>
      rw [he1] at h; simp only [Option.bind_some] at h
      cases he2 : e2.evalOpt x a with
      | none => simp [he2] at h
      | some w =>
        rw [he2] at h; simp only [Option.map_some, Option.some.injEq] at h
        rcases h1 x a u he1 with ⟨hQ1, hr1⟩; rcases h2 x a w he2 with ⟨hQ2, hr2⟩
        rw [← h]; refine ⟨by simp [hQ1, hQ2], ?_⟩
        simp only [evalBiv_mul, evalBiv_add]; linear_combination evalBiv Q2 x a * hr1 + evalBiv Q1 x a * hr2
  | sub e1 e2 ih1 ih2 =>
    rcases ih1 with ⟨P1, Q1, h1⟩; rcases ih2 with ⟨P2, Q2, h2⟩
    refine ⟨P1 * Q2 - P2 * Q1, Q1 * Q2, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he1 : e1.evalOpt x a with
    | none => simp [he1] at h
    | some u =>
      rw [he1] at h; simp only [Option.bind_some] at h
      cases he2 : e2.evalOpt x a with
      | none => simp [he2] at h
      | some w =>
        rw [he2] at h; simp only [Option.map_some, Option.some.injEq] at h
        rcases h1 x a u he1 with ⟨hQ1, hr1⟩; rcases h2 x a w he2 with ⟨hQ2, hr2⟩
        rw [← h]; refine ⟨by simp [hQ1, hQ2], ?_⟩
        simp only [evalBiv_mul, evalBiv_sub]; linear_combination evalBiv Q2 x a * hr1 - evalBiv Q1 x a * hr2
  | mul e1 e2 ih1 ih2 =>
    rcases ih1 with ⟨P1, Q1, h1⟩; rcases ih2 with ⟨P2, Q2, h2⟩
    refine ⟨P1 * P2, Q1 * Q2, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he1 : e1.evalOpt x a with
    | none => simp [he1] at h
    | some u =>
      rw [he1] at h; simp only [Option.bind_some] at h
      cases he2 : e2.evalOpt x a with
      | none => simp [he2] at h
      | some w =>
        rw [he2] at h; simp only [Option.map_some, Option.some.injEq] at h
        rcases h1 x a u he1 with ⟨hQ1, hr1⟩; rcases h2 x a w he2 with ⟨hQ2, hr2⟩
        rw [← h]; refine ⟨by simp [hQ1, hQ2], ?_⟩
        simp only [evalBiv_mul]
        calc u * w * (evalBiv Q1 x a * evalBiv Q2 x a)
            = (u * evalBiv Q1 x a) * (w * evalBiv Q2 x a) := by ring
          _ = evalBiv P1 x a * evalBiv P2 x a := by rw [hr1, hr2]
  | div e1 e2 ih1 ih2 =>
    rcases ih1 with ⟨P1, Q1, h1⟩; rcases ih2 with ⟨P2, Q2, h2⟩
    refine ⟨P1 * Q2, Q1 * P2, fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he1 : e1.evalOpt x a with
    | none => simp [he1] at h
    | some u =>
      rw [he1] at h; simp only [Option.bind_some] at h
      cases he2 : e2.evalOpt x a with
      | none => simp [he2] at h
      | some w =>
        rw [he2] at h; simp only [Option.bind_some] at h
        split_ifs at h with hw
        have hv : u / w = v := Option.some.inj h
        rcases h1 x a u he1 with ⟨hQ1, hr1⟩; rcases h2 x a w he2 with ⟨hQ2, hr2⟩
        have hP2 : evalBiv P2 x a ≠ 0 := by rw [← hr2]; exact mul_ne_zero hw hQ2
        refine ⟨by simp [hQ1, hP2], ?_⟩
        simp only [evalBiv_mul]; rw [← hv, ← hr2]
        have : u / w * (evalBiv Q1 x a * (w * evalBiv Q2 x a)) = (u * evalBiv Q1 x a) * evalBiv Q2 x a := by
          field_simp [hw]
        rw [this, hr1]
  | avg e1 e2 ih1 ih2 =>
    rcases ih1 with ⟨P1, Q1, h1⟩; rcases ih2 with ⟨P2, Q2, h2⟩
    refine ⟨P1 * Q2 + P2 * Q1, C (C 2) * (Q1 * Q2), fun x a v h => ?_⟩
    simp only [RatExpr.evalOpt] at h
    cases he1 : e1.evalOpt x a with
    | none => simp [he1] at h
    | some u =>
      rw [he1] at h; simp only [Option.bind_some] at h
      cases he2 : e2.evalOpt x a with
      | none => simp [he2] at h
      | some w =>
        rw [he2] at h; simp only [Option.map_some, Option.some.injEq] at h
        rcases h1 x a u he1 with ⟨hQ1, hr1⟩; rcases h2 x a w he2 with ⟨hQ2, hr2⟩
        rw [← h]; refine ⟨by simp [hQ1, hQ2], ?_⟩
        simp only [evalBiv_mul, evalBiv_add, evalBiv_C, Polynomial.eval_C]
        linear_combination evalBiv Q2 x a * hr1 + evalBiv Q1 x a * hr2

/-- If a RatExpr converges to L and L is not on its refusal locus (evalOpt e x L = some w),
then w = L, so L is a fixed point of e at x. -/
theorem familyA_converges_fixed_point (e : RatExpr) (x a0 L w : ℝ)
    (hconv : PartialConverges (fun m => partialIter (e.evalOpt x) m a0) L)
    (hdef : e.evalOpt x L = some w) : w = L := by
  rcases hconv with ⟨v, hv, hvt⟩
  rcases ratExpr_poly_repr e with ⟨P, Q, hPQ⟩
  have hstep : ∀ m, e.evalOpt x (v m) = some (v (m + 1)) := by
    intro m
    have h1 := hv (m + 1)
    simp only [partialIter, hv m, Option.bind_some] at h1
    exact h1
  have hrel_m : ∀ m, v (m + 1) * evalBiv Q x (v m) = evalBiv P x (v m) :=
    fun m => (hPQ x (v m) (v (m + 1)) (hstep m)).2
  have hQcont : Tendsto (fun m => evalBiv Q x (v m)) atTop (𝓝 (evalBiv Q x L)) :=
    ((Q.map (Polynomial.evalRingHom x)).continuous.tendsto L).comp hvt
  have hPcont : Tendsto (fun m => evalBiv P x (v m)) atTop (𝓝 (evalBiv P x L)) :=
    ((P.map (Polynomial.evalRingHom x)).continuous.tendsto L).comp hvt
  have hshift : Tendsto (fun m => v (m + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hvt
  have hlhs : Tendsto (fun m => v (m + 1) * evalBiv Q x (v m)) atTop (𝓝 (L * evalBiv Q x L)) :=
    hshift.mul hQcont
  have heq : L * evalBiv Q x L = evalBiv P x L :=
    tendsto_nhds_unique (by simpa only [hrel_m] using hlhs) hPcont
  rcases hPQ x L w hdef with ⟨hQL, hwrel⟩
  have : (w - L) * evalBiv Q x L = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hQL

/-- Any RatExpr of arbitrary size n whose iteration from a fixed a0 converges to a non-constant
function F on a set I forces F to satisfy a nonzero
bivariate polynomial equation R(x, F x) = 0 on I. -/
theorem familyA_limit_algebraic (e : RatExpr) (a0 : ℝ) (F : ℝ → ℝ) (I : Set ℝ)
    (hnonconst : ∃ x ∈ I, F x ≠ a0)
    (hconv : ∀ x ∈ I, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  rcases ratExpr_poly_repr e with ⟨P, Q, hPQ⟩
  refine ⟨P - X * Q, ?_, ?_⟩
  · intro hzero
    have hPeQ : P = X * Q := sub_eq_zero.mp hzero
    rcases hnonconst with ⟨x, hxI, hFx⟩
    rcases hconv x hxI with ⟨v, hv, hvt⟩
    have hvconst : ∀ m, v m = a0 := by
      intro m
      induction m with
      | zero =>
        have h0 := hv 0
        simp only [partialIter, Option.some.injEq] at h0
        exact h0.symm
      | succ m ih =>
        have hstep : e.evalOpt x (v m) = some (v (m + 1)) := by
          have h1 := hv (m + 1)
          simp only [partialIter, hv m, Option.bind_some] at h1
          exact h1
        rcases hPQ x (v m) (v (m + 1)) hstep with ⟨hQm, hrel⟩
        rw [hPeQ, evalBiv_mul, evalBiv_X] at hrel
        have : (v (m + 1) - v m) * evalBiv Q x (v m) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hQm
    have hlim : F x = a0 := tendsto_nhds_unique hvt (by
      have hc : Tendsto (fun _ : ℕ => a0) atTop (𝓝 a0) := tendsto_const_nhds
      exact hc.congr fun m => (hvconst m).symm)
    exact hFx hlim
  · intro x hxI
    rcases hconv x hxI with ⟨v, hv, hvt⟩
    have hrel : ∀ m, v (m + 1) * evalBiv Q x (v m) = evalBiv P x (v m) := by
      intro m
      have hstep : e.evalOpt x (v m) = some (v (m + 1)) := by
        have h1 := hv (m + 1)
        simp only [partialIter, hv m, Option.bind_some] at h1
        exact h1
      exact (hPQ x (v m) (v (m + 1)) hstep).2
    have hq : Tendsto (fun m => evalBiv Q x (v m)) atTop (𝓝 (evalBiv Q x (F x))) :=
      ((Q.map (Polynomial.evalRingHom x)).continuous.tendsto (F x)).comp hvt
    have hp : Tendsto (fun m => evalBiv P x (v m)) atTop (𝓝 (evalBiv P x (F x))) :=
      ((P.map (Polynomial.evalRingHom x)).continuous.tendsto (F x)).comp hvt
    have hs : Tendsto (fun m => v (m + 1)) atTop (𝓝 (F x)) :=
      (tendsto_add_atTop_iff_nat 1).2 hvt
    have hl : Tendsto (fun m => v (m + 1) * evalBiv Q x (v m)) atTop
        (𝓝 (F x * evalBiv Q x (F x))) := hs.mul hq
    have heq := tendsto_nhds_unique (by simpa only [hrel] using hl) hp
    simp only [evalBiv_sub, evalBiv_mul, evalBiv_X]
    linarith

-- ============================================================================
-- 1b. Complex Exponential Transcendence on Any Non-Empty Open Interval
-- ============================================================================

/-- Evaluate a polynomial R ∈ ℂ[X][Y] at (x : ℝ, y : ℂ). -/
noncomputable def evalBivC (R : Polynomial (Polynomial ℂ)) (x : ℝ) (y : ℂ) : ℂ :=
  (R.map (Polynomial.evalRingHom (x : ℂ))).eval y

lemma evalBivC_eq_sum (R : Polynomial (Polynomial ℂ)) (x : ℝ) (y : ℂ) :
    evalBivC R x y = ∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i).eval (x : ℂ) * y ^ i := by
  unfold evalBivC
  rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)]
  · apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.coeff_map]
  · calc (R.map (Polynomial.evalRingHom (x : ℂ))).natDegree
        ≤ R.natDegree := Polynomial.natDegree_map_le
      _ < R.natDegree + 1 := Nat.lt_succ_self _

/-- A complex polynomial vanishing on a non-empty real open interval is zero. -/
lemma poly_eq_zero_of_vanish_Ioo (p : Polynomial ℂ) (u v : ℝ) (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, p.eval (x : ℂ) = 0) : p = 0 := by
  by_contra hp
  have hinf : (Set.Ioo u v).Infinite := Set.Ioo_infinite huv
  have hinfC : (Complex.ofReal '' Set.Ioo u v).Infinite :=
    hinf.image (Complex.ofReal_injective.injOn)
  have hsub : Complex.ofReal '' Set.Ioo u v ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro z ⟨x, hx, rfl⟩
    simp [Polynomial.mem_roots hp, h x hx]
  exact hinfC ((p.roots.toFinset.finite_toSet).subset hsub)

/-- Derivative of x ↦ p(x) * exp(i * c * x) as a real-variable function to ℂ. -/
lemma hasDerivAt_poly_mul_cexp (p : Polynomial ℂ) (c : ℂ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval (t : ℂ) * Complex.exp ((i : ℂ) * c * (t : ℂ)))
      (((Polynomial.derivative p + C ((i : ℂ) * c) * p).eval (x : ℂ)) *
        Complex.exp ((i : ℂ) * c * (x : ℂ))) x := by
  have hp : HasDerivAt (fun t : ℝ => p.eval (t : ℂ)) ((Polynomial.derivative p).eval (x : ℂ)) x := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simpa [Polynomial.eval_add, map_add] using ihp.fun_add ihq
    | monomial n a =>
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
        simpa using hof.fun_pow n
      have hmul := hpow.const_mul a
      convert hmul using 1
      · funext t; simp [Polynomial.eval_monomial]
      · simp [Polynomial.derivative_monomial, Polynomial.eval_monomial]; ring
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((i : ℂ) * c * (t : ℂ)))
      (Complex.exp ((i : ℂ) * c * (x : ℂ)) * ((i : ℂ) * c)) x := by
    have hlin : HasDerivAt (fun t : ℝ => (i : ℂ) * c * (t : ℂ)) ((i : ℂ) * c) x := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa using hof.const_mul ((i : ℂ) * c)
    simpa [Function.comp_def] using hlin.cexp
  convert hp.mul he using 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Differential operator on R ∈ ℂ[X][Y] corresponding to d/dx of R(x, exp(c * x)). -/
noncomputable def diffExpOp (c : ℂ) (R : Polynomial (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  ∑ i ∈ Finset.range (R.natDegree + 1),
    Polynomial.monomial i (Polynomial.derivative (R.coeff i) + C ((i : ℂ) * c) * R.coeff i)

lemma coeff_diffExpOp (c : ℂ) (R : Polynomial (Polynomial ℂ)) (i : ℕ) :
    (diffExpOp c R).coeff i = Polynomial.derivative (R.coeff i) + C ((i : ℂ) * c) * R.coeff i := by
  unfold diffExpOp
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < R.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  · have hcoeff : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff, map_zero, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by have := Finset.mem_range.1 hj; omega
    simp [Polynomial.coeff_monomial, hji]

lemma diffExpOp_natDegree_eq (c : ℂ) (hc : c ≠ 0) (R : Polynomial (Polynomial ℂ))
    (hd : 1 ≤ R.natDegree) :
    (diffExpOp c R).natDegree = R.natDegree := by
  set d := R.natDegree
  have hle : (diffExpOp c R).natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
    rw [coeff_diffExpOp]
    have h0 : R.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hm
    simp [h0]
  have hne : (diffExpOp c R).coeff d ≠ 0 := by
    rw [coeff_diffExpOp]
    set p := R.coeff d
    have hp0 : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (by
      intro h
      have h0 : d = 0 := by dsimp [d]; rw [h, Polynomial.natDegree_zero]
      exact absurd h0 (Nat.ne_of_gt hd))
    have hlead : (Polynomial.derivative p + C ((d : ℂ) * c) * p).coeff p.natDegree ≠ 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hderiv0 : (Polynomial.derivative p).coeff p.natDegree = 0 := by
        by_cases hpn : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hpn]; simp
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_derivative_lt hpn)
      rw [hderiv0, zero_add]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact mul_ne_zero (mul_ne_zero hd0 hc) (Polynomial.leadingCoeff_ne_zero.2 hp0)
    intro hzero
    rw [hzero] at hlead
    simp at hlead
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Core all-n transcendence theorem: for any c ≠ 0 in ℂ, exp(c * x) satisfies no nonzero
polynomial relation over ℂ[X] on any non-empty real open interval (u, v). -/
theorem complex_exp_transcendental_on_Ioo (c : ℂ) (hc : c ≠ 0) (u v : ℝ) (huv : u < v) :
    ∀ d : ℕ, ∀ R : Polynomial (Polynomial ℂ), R.natDegree ≤ d → R ≠ 0 →
      ¬ (∀ x ∈ Set.Ioo u v, evalBivC R x (Complex.exp (c * (x : ℂ))) = 0) := by
  intro d
  induction d with
  | zero =>
    intro R hd hR hvan
    have hR0 : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hp0 : R.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hR0; exact hR hR0
    have hpvan : ∀ x ∈ Set.Ioo u v, (R.coeff 0).eval (x : ℂ) = 0 := by
      intro x hx
      have h1 := hvan x hx
      rw [hR0] at h1
      simpa [evalBivC] using h1
    exact hp0 (poly_eq_zero_of_vanish_Ioo (R.coeff 0) u v huv hpvan)
  | succ d ih =>
    have hinner : ∀ k : ℕ, ∀ R : Polynomial (Polynomial ℂ),
        R.natDegree ≤ d + 1 → R ≠ 0 → (R.coeff 0).natDegree ≤ k →
        ¬ (∀ x ∈ Set.Ioo u v, evalBivC R x (Complex.exp (c * (x : ℂ))) = 0) := by
      intro k
      induction k with
      | zero =>
        intro R hd hR hk hvan
        by_cases hR0 : R.coeff 0 = 0
        · obtain ⟨S, hS⟩ : ∃ S, R = X * S := by
            refine ⟨R.divX, ?_⟩
            have := Polynomial.X_mul_divX_add R
            rw [hR0, map_zero, add_zero] at this
            exact this.symm
          have hS0 : S ≠ 0 := by intro h; rw [h, mul_zero] at hS; exact hR hS
          have hSdeg : S.natDegree ≤ d := by
            have h1 : R.natDegree = S.natDegree + 1 := by
              rw [hS, Polynomial.natDegree_X_mul hS0]
            omega
          refine ih S hSdeg hS0 fun x hx => ?_
          have h1 := hvan x hx
          rw [hS] at h1
          simp only [evalBivC, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at h1
          exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
        · by_cases hdeg0 : R.natDegree = 0
          · exact ih R (by omega) hR hvan
          · set R' := diffExpOp c R
            have hR'deg : R'.natDegree = R.natDegree := diffExpOp_natDegree_eq c hc R (by omega)
            have hR'0 : R' ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hR'deg; exact hdeg0 hR'deg.symm
            have hR'c0 : R'.coeff 0 = 0 := by
              rw [coeff_diffExpOp]
              have hdegc0 : (R.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero hk
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdegc0]
              simp
            have hR'van : ∀ x ∈ Set.Ioo u v, evalBivC R' x (Complex.exp (c * (x : ℂ))) = 0 := by
              intro x hx
              have hf : HasDerivAt (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ))))
                  (evalBivC R' x (Complex.exp (c * (x : ℂ)))) x := by
                have hsum : (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) =
                    fun t : ℝ => ∑ i ∈ Finset.range (R.natDegree + 1),
                      (R.coeff i).eval (t : ℂ) * Complex.exp ((i : ℂ) * c * (t : ℂ)) := by
                  funext t; rw [evalBivC_eq_sum]
                  apply Finset.sum_congr rfl; intro i _
                  rw [← Complex.exp_nat_mul]; ring_nf
                rw [hsum]
                have hdsum := HasDerivAt.fun_sum (u := Finset.range (R.natDegree + 1))
                  (fun i _ => hasDerivAt_poly_mul_cexp (R.coeff i) c i x)
                convert hdsum using 1
                rw [evalBivC_eq_sum, hR'deg]
                apply Finset.sum_congr rfl; intro i _
                rw [coeff_diffExpOp, ← Complex.exp_nat_mul]; ring_nf
              have hzero : HasDerivAt (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) 0 x := by
                have heq : (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) =ᶠ[𝓝 x] 0 := by
                  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
                  exact hvan t ht
                exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq heq
              exact hf.unique hzero
            obtain ⟨S, hS⟩ : ∃ S, R' = X * S := by
              refine ⟨R'.divX, ?_⟩
              have := Polynomial.X_mul_divX_add R'
              rw [hR'c0, map_zero, add_zero] at this
              exact this.symm
            have hS0 : S ≠ 0 := by intro h; rw [h, mul_zero] at hS; exact hR'0 hS
            have hSdeg : S.natDegree ≤ d := by
              have h1 : R'.natDegree = S.natDegree + 1 := by
                rw [hS, Polynomial.natDegree_X_mul hS0]
              omega
            refine ih S hSdeg hS0 fun x hx => ?_
            have h1 := hR'van x hx
            rw [hS] at h1
            simp only [evalBivC, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at h1
            exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
      | succ k ihk =>
        intro R hd hR hk hvan
        by_cases hR0 : R.coeff 0 = 0
        · exact ihk R hd hR (by simp [hR0]) hvan
        · by_cases hdeg0 : R.natDegree = 0
          · exact ih R (by omega) hR hvan
          · set R' := diffExpOp c R
            have hR'deg : R'.natDegree = R.natDegree := diffExpOp_natDegree_eq c hc R (by omega)
            have hR'0 : R' ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hR'deg; exact hdeg0 hR'deg.symm
            have hR'c0deg : (R'.coeff 0).natDegree ≤ k := by
              rw [coeff_diffExpOp]
              simp only [Nat.cast_zero, zero_mul, map_zero, zero_mul, add_zero]
              by_cases h0 : (R.coeff 0).natDegree = 0
              · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
              · have := Polynomial.natDegree_derivative_lt h0; omega
            have hR'van : ∀ x ∈ Set.Ioo u v, evalBivC R' x (Complex.exp (c * (x : ℂ))) = 0 := by
              intro x hx
              have hf : HasDerivAt (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ))))
                  (evalBivC R' x (Complex.exp (c * (x : ℂ)))) x := by
                have hsum : (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) =
                    fun t : ℝ => ∑ i ∈ Finset.range (R.natDegree + 1),
                      (R.coeff i).eval (t : ℂ) * Complex.exp ((i : ℂ) * c * (t : ℂ)) := by
                  funext t; rw [evalBivC_eq_sum]
                  apply Finset.sum_congr rfl; intro i _
                  rw [← Complex.exp_nat_mul]; ring_nf
                rw [hsum]
                have hdsum := HasDerivAt.fun_sum (u := Finset.range (R.natDegree + 1))
                  (fun i _ => hasDerivAt_poly_mul_cexp (R.coeff i) c i x)
                convert hdsum using 1
                rw [evalBivC_eq_sum, hR'deg]
                apply Finset.sum_congr rfl; intro i _
                rw [coeff_diffExpOp, ← Complex.exp_nat_mul]; ring_nf
              have hzero : HasDerivAt (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) 0 x := by
                have heq : (fun t : ℝ => evalBivC R t (Complex.exp (c * (t : ℂ)))) =ᶠ[𝓝 x] 0 := by
                  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
                  exact hvan t ht
                exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq heq
              exact hf.unique hzero
            exact ihk R' (by omega) hR'0 hR'c0deg hR'van
    intro R hd hR hvan
    exact hinner (R.coeff 0).natDegree R hd hR le_rfl hvan

/-- Lift a real bivariate polynomial R ∈ ℝ[X][A] to ℂ[X][A]. -/
noncomputable def liftRtoC (R : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℂ) :=
  R.map (Polynomial.mapRingHom Complex.ofRealHom)

lemma liftRtoC_ne_zero {R : Polynomial (Polynomial ℝ)} (hR : R ≠ 0) : liftRtoC R ≠ 0 := by
  intro h
  apply hR
  ext i j
  have h1 : ((liftRtoC R).coeff i).coeff j = 0 := by rw [h]; simp
  simp only [liftRtoC, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at h1
  exact Complex.ofReal_eq_zero.mp h1

lemma evalBivC_liftRtoC (R : Polynomial (Polynomial ℝ)) (x a : ℝ) :
    evalBivC (liftRtoC R) x (a : ℂ) = ((evalBiv R x a : ℝ) : ℂ) := by
  unfold evalBivC liftRtoC evalBiv
  rw [Polynomial.map_map]
  have hhom : (Polynomial.evalRingHom (x : ℂ)).comp (Polynomial.mapRingHom Complex.ofRealHom) =
      Complex.ofRealHom.comp (Polynomial.evalRingHom x) := by
    ext
    · simp
    · simp
  rw [hhom, ← Polynomial.map_map]
  simpa using (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := R.map (Polynomial.evalRingHom x)) (x := a))

/-- Real exp(x) satisfies no nonzero polynomial relation over ℝ[X] on any non-empty open interval. -/
theorem real_exp_transcendental (u v : ℝ) (huv : u < v)
    (R : Polynomial (Polynomial ℝ)) (hR : R ≠ 0) :
    ¬ (∀ x ∈ Set.Ioo u v, evalBiv R x (Real.exp x) = 0) := by
  intro hvan
  refine complex_exp_transcendental_on_Ioo 1 one_ne_zero u v huv (liftRtoC R).natDegree (liftRtoC R) le_rfl
    (liftRtoC_ne_zero hR) ?_
  intro x hx
  have h1 : Complex.exp (1 * (x : ℂ)) = ((Real.exp x : ℝ) : ℂ) := by simp [Complex.ofReal_exp]
  rw [h1, evalBivC_liftRtoC, hvan x hx, Complex.ofReal_zero]

/-- ALL-n IMPOSSIBILITY: No Family A rational iteration of ANY size n can converge to exp(x)
on any non-empty open interval, including limits at which the step is undefined. -/
theorem familyA_cannot_reach_exp (e : RatExpr) (a0 u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.exp x)) : False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.exp x ≠ a0 := by
    let m1 := (2 * u + v) / 3
    let m2 := (u + 2 * v) / 3
    have hm1 : m1 ∈ Set.Ioo u v := ⟨by dsimp [m1]; linarith, by dsimp [m1]; linarith⟩
    have hm2 : m2 ∈ Set.Ioo u v := ⟨by dsimp [m2]; linarith, by dsimp [m2]; linarith⟩
    by_cases h1 : Real.exp m1 = a0
    · refine ⟨m2, hm2, ?_⟩
      intro h2
      have : Real.exp m1 = Real.exp m2 := by linarith
      have : m1 = m2 := Real.exp_injective this
      dsimp [m1, m2] at this; linarith
    · exact ⟨m1, hm1, h1⟩
  rcases familyA_limit_algebraic e a0 Real.exp (Set.Ioo u v) hnonconst hconv with ⟨R, hR, hvan⟩
  exact real_exp_transcendental u v huv R hR hvan

/-- Swap the two variables of a bivariate polynomial R ∈ ℝ[X][A]. -/
noncomputable def swapBiv (R : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ i ∈ Finset.range (R.natDegree + 1),
    ∑ j ∈ Finset.range ((R.coeff i).natDegree + 1),
      Polynomial.monomial j (Polynomial.monomial i ((R.coeff i).coeff j))

lemma evalBiv_swapBiv (R : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    evalBiv (swapBiv R) x y = evalBiv R y x := by
  unfold swapBiv evalBiv
  simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_monomial,
             Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
  rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.eval_eq_sum_range' (n := (R.coeff i).natDegree + 1) (Nat.lt_succ_self _)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _; ring
  · exact lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _)

lemma swapBiv_ne_zero {R : Polynomial (Polynomial ℝ)} (hR : R ≠ 0) : swapBiv R ≠ 0 := by
  intro hzero
  apply hR
  ext i j
  have h1 : ∀ x y : ℝ, evalBiv R y x = 0 := fun x y => by rw [← evalBiv_swapBiv, hzero]; simp [evalBiv]
  have h2 : ∀ y : ℝ, (R.map (Polynomial.evalRingHom y)) = 0 := fun y => by
    apply Polynomial.funext; intro x; simpa [evalBiv] using h1 x y
  have h3 : ∀ y : ℝ, (R.coeff i).eval y = 0 := fun y => by
    have := congr_arg (fun q => q.coeff i) (h2 y)
    simpa [Polynomial.coeff_map] using this
  have h4 : R.coeff i = 0 := Polynomial.funext fun r => by simpa using h3 r
  simp [h4]

/-- ALL-n IMPOSSIBILITY: No Family A rational iteration of ANY size n can converge to ln(x)
on any non-empty open interval (u, v) ⊆ (0, ∞), including limits at which the step is undefined. -/
theorem familyA_cannot_reach_ln (e : RatExpr) (a0 u v : ℝ) (hu : 0 < u) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.log x)) : False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.log x ≠ a0 := by
    let m1 := (2 * u + v) / 3
    let m2 := (u + 2 * v) / 3
    have hm1 : m1 ∈ Set.Ioo u v := ⟨by dsimp [m1]; linarith, by dsimp [m1]; linarith⟩
    have hm2 : m2 ∈ Set.Ioo u v := ⟨by dsimp [m2]; linarith, by dsimp [m2]; linarith⟩
    by_cases h1 : Real.log m1 = a0
    · refine ⟨m2, hm2, ?_⟩
      intro h2
      have hlog : Real.log m1 = Real.log m2 := by linarith
      have : m1 = m2 := Real.log_injOn_pos (lt_trans hu hm1.1) (lt_trans hu hm2.1) hlog
      dsimp [m1, m2] at this; linarith
    · exact ⟨m1, hm1, h1⟩
  rcases familyA_limit_algebraic e a0 Real.log (Set.Ioo u v) hnonconst hconv with ⟨R, hR, hvan⟩
  have hlu : Real.log u < Real.log v := Real.log_lt_log hu huv
  refine real_exp_transcendental (Real.log u) (Real.log v) hlu (swapBiv R) (swapBiv_ne_zero hR) ?_
  intro t ht
  rw [evalBiv_swapBiv]
  have het : Real.exp t ∈ Set.Ioo u v := by
    constructor
    · calc u = Real.exp (Real.log u) := (Real.exp_log hu).symm
        _ < Real.exp t := Real.exp_lt_exp.2 ht.1
    · calc Real.exp t < Real.exp (Real.log v) := Real.exp_lt_exp.2 ht.2
        _ = v := Real.exp_log (by linarith)
  have h := hvan (Real.exp t) het
  simpa [Real.log_exp] using h

/-- Auxiliary: transform a nonzero polynomial R(x, (z + sgn * z⁻¹) / s) = 0 into a nonzero polynomial in z. -/
lemma poly_in_z_of_sin_or_cos (R : Polynomial (Polynomial ℂ)) (hR : R ≠ 0) (s : ℂ) (hs : s ≠ 0)
    (sgn : ℂ) :
    ∃ T : Polynomial (Polynomial ℂ), T ≠ 0 ∧
      ∀ x : ℝ, ∀ z : ℂ, z ≠ 0 →
        evalBivC T x z = (s * z) ^ R.natDegree * evalBivC R x ((z + sgn * z⁻¹) / s) := by
  set d := R.natDegree
  set T : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Finset.range (d + 1),
      C (R.coeff i) * (X ^ 2 + C (C sgn)) ^ i * (C (C s) * X) ^ (d - i)
  refine ⟨T, ?_, ?_⟩
  · intro hT0
    have hcoeff2d : T.coeff (2 * d) = R.coeff d := by
      unfold T
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single d]
      · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul]
        have hdeg : (X ^ 2 + C (C sgn) : Polynomial (Polynomial ℂ)).natDegree = 2 := by
          compute_degree!
        have hmonic : (X ^ 2 + C (C sgn) : Polynomial (Polynomial ℂ)).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
          simp [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        have hpow_deg : ((X ^ 2 + C (C sgn) : Polynomial (Polynomial ℂ)) ^ d).natDegree = 2 * d := by
          rw [hmonic.natDegree_pow, hdeg]; ring
        have hpow_lc : ((X ^ 2 + C (C sgn) : Polynomial (Polynomial ℂ)) ^ d).coeff (2 * d) = 1 := by
          rw [← hpow_deg]; exact (hmonic.pow d).leadingCoeff
        rw [hpow_lc, mul_one]
      · intro i hi hid
        have hlt : i < d := by have := Finset.mem_range.1 hi; omega
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have h1 : (C (R.coeff i) * (X ^ 2 + C (C sgn)) ^ i * (C (C s) * X) ^ (d - i) :
            Polynomial (Polynomial ℂ)).natDegree ≤ 2 * i + (d - i) := by
          calc _ ≤ (C (R.coeff i) * (X ^ 2 + C (C sgn)) ^ i).natDegree + ((C (C s) * X) ^ (d - i)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((X ^ 2 + C (C sgn)) ^ i).natDegree + (d - i) * (C (C s) * X).natDegree := by
                gcongr
                · exact Polynomial.natDegree_C_mul_le _ _
                · exact Polynomial.natDegree_pow_le
            _ ≤ i * (X ^ 2 + C (C sgn)).natDegree + (d - i) * 1 := by
                gcongr
                · exact Polynomial.natDegree_pow_le
                · calc (C (C s) * X : Polynomial (Polynomial ℂ)).natDegree
                      ≤ (X : Polynomial (Polynomial ℂ)).natDegree := Polynomial.natDegree_C_mul_le _ _
                    _ = 1 := Polynomial.natDegree_X
            _ ≤ i * 2 + (d - i) * 1 := by
                gcongr
                compute_degree!
            _ = 2 * i + (d - i) := by ring
        omega
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h
    rw [hT0, Polynomial.coeff_zero] at hcoeff2d
    exact Polynomial.leadingCoeff_ne_zero.2 hR hcoeff2d.symm
  · intro x z hz
    have hT : evalBivC T x z = ∑ i ∈ Finset.range (d + 1),
        (R.coeff i).eval (x : ℂ) * (z ^ 2 + sgn) ^ i * (s * z) ^ (d - i) := by
      unfold T evalBivC
      simp [Polynomial.map_sum, Polynomial.eval_finsetSum]
    rw [hT, evalBivC_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsplit : (s * z) ^ d = (s * z) ^ i * (s * z) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit]
    have hpow : (s * z) ^ i * ((z + sgn * z⁻¹) / s) ^ i = (z ^ 2 + sgn) ^ i := by
      rw [← mul_pow]
      congr 1
      field_simp [hs, hz]
    calc (R.coeff i).eval (x : ℂ) * (z ^ 2 + sgn) ^ i * (s * z) ^ (d - i)
        = (R.coeff i).eval (x : ℂ) * ((s * z) ^ i * ((z + sgn * z⁻¹) / s) ^ i) * (s * z) ^ (d - i) := by
          rw [hpow]
      _ = (s * z) ^ i * (s * z) ^ (d - i) * ((R.coeff i).eval (x : ℂ) * ((z + sgn * z⁻¹) / s) ^ i) := by ring

/-- ALL-n IMPOSSIBILITY: No Family A rational iteration of ANY size n can converge to sin(x)
on any non-empty open interval, including limits at which the step is undefined. -/
theorem familyA_cannot_reach_sin (e : RatExpr) (a0 u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.sin x)) : False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.sin x ≠ a0 := by
    by_contra hall
    push Not at hall
    let m := (u + v) / 2
    have hm : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hcos_on : ∀ t ∈ Set.Ioo u v, Real.cos t = 0 := by
      intro t ht
      have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
      have h2 : HasDerivAt Real.sin 0 t := by
        have heq : Real.sin =ᶠ[𝓝 t] fun _ => a0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy; exact hall y hy
        exact (hasDerivAt_const t a0).congr_of_eventuallyEq heq
      exact h1.unique h2
    have hsin0 : Real.sin m = 0 := by
      have h1 : HasDerivAt Real.cos (-Real.sin m) m := Real.hasDerivAt_cos m
      have h2 : HasDerivAt Real.cos 0 m := by
        have heq : Real.cos =ᶠ[𝓝 m] fun _ => 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hm] with t ht; exact hcos_on t ht
        exact (hasDerivAt_const m 0).congr_of_eventuallyEq heq
      linarith [h1.unique h2]
    have hsq := Real.sin_sq_add_cos_sq m
    rw [hsin0, hcos_on m hm] at hsq; norm_num at hsq
  rcases familyA_limit_algebraic e a0 Real.sin (Set.Ioo u v) hnonconst hconv with ⟨R, hR, hvan⟩
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  rcases poly_in_z_of_sin_or_cos (liftRtoC R) (liftRtoC_ne_zero hR) (2 * Complex.I) h2I (-1)
    with ⟨T, hT0, hTeval⟩
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero u v huv T.natDegree T le_rfl hT0 ?_
  intro x hx
  have hz := hTeval x (Complex.exp (Complex.I * (x : ℂ))) (Complex.exp_ne_zero _)
  rw [hz]
  have hsin : (Complex.exp (Complex.I * (x : ℂ)) + (-1) * (Complex.exp (Complex.I * (x : ℂ)))⁻¹) / (2 * Complex.I) =
      ((Real.sin x : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    have h1 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    have h2 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  rw [hsin, evalBivC_liftRtoC, hvan x hx, Complex.ofReal_zero, mul_zero]

/-- ALL-n IMPOSSIBILITY: No Family A rational iteration of ANY size n can converge to cos(x)
on any non-empty open interval, including limits at which the step is undefined. -/
theorem familyA_cannot_reach_cos (e : RatExpr) (a0 u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m a0) (Real.cos x)) : False := by
  have hnonconst : ∃ x ∈ Set.Ioo u v, Real.cos x ≠ a0 := by
    by_contra hall
    push Not at hall
    let m := (u + v) / 2
    have hm : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hsin_on : ∀ t ∈ Set.Ioo u v, Real.sin t = 0 := by
      intro t ht
      have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
      have h2 : HasDerivAt Real.cos 0 t := by
        have heq : Real.cos =ᶠ[𝓝 t] fun _ => a0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy; exact hall y hy
        exact (hasDerivAt_const t a0).congr_of_eventuallyEq heq
      linarith [h1.unique h2]
    have hcos0 : Real.cos m = 0 := by
      have h1 : HasDerivAt Real.sin (Real.cos m) m := Real.hasDerivAt_sin m
      have h2 : HasDerivAt Real.sin 0 m := by
        have heq : Real.sin =ᶠ[𝓝 m] fun _ => 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hm] with t ht; exact hsin_on t ht
        exact (hasDerivAt_const m 0).congr_of_eventuallyEq heq
      exact h1.unique h2
    have hsq := Real.sin_sq_add_cos_sq m
    rw [hsin_on m hm, hcos0] at hsq; norm_num at hsq
  rcases familyA_limit_algebraic e a0 Real.cos (Set.Ioo u v) hnonconst hconv with ⟨R, hR, hvan⟩
  rcases poly_in_z_of_sin_or_cos (liftRtoC R) (liftRtoC_ne_zero hR) 2 two_ne_zero 1
    with ⟨T, hT0, hTeval⟩
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero u v huv T.natDegree T le_rfl hT0 ?_
  intro x hx
  have hz := hTeval x (Complex.exp (Complex.I * (x : ℂ))) (Complex.exp_ne_zero _)
  rw [hz]
  have hcos : (Complex.exp (Complex.I * (x : ℂ)) + 1 * (Complex.exp (Complex.I * (x : ℂ)))⁻¹) / 2 =
      ((Real.cos x : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have h1 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    have h2 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
    rw [h1, h2]; ring
  rw [hcos, evalBivC_liftRtoC, hvan x hx, Complex.ofReal_zero, mul_zero]

-- ============================================================================
-- 2. Stage 5 Load-Bearing Family C Routes (Counter Renamed to k)
-- ============================================================================

-- 2.1 n = 3 (COMPLETE): A0 = 1 shifted exponential recurrences (no A0 = 0 charge!)

/-- Enumerated n = 3 term recurrence: t_0 = x, t_k = mul(t_{k-1}, div(x, add(k, 1))). -/
noncomputable def termExpShiftMul (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => termExpShiftMul x k * (x / ((k : ℝ) + 1 + 1))

theorem termExpShiftMul_closed (x : ℝ) (k : ℕ) :
    termExpShiftMul x k = x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [termExpShiftMul]
  | succ k ih =>
    simp only [termExpShiftMul, ih, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-- Accumulator starting at A0 = 1: fold(add, A0=1, t0=x, t'=mul(t, div(x, add(k, 1)))). -/
noncomputable def accumExpShiftMul (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => accumExpShiftMul x N + termExpShiftMul x N

theorem accumExpShiftMul_closed (x : ℝ) (N : ℕ) :
    accumExpShiftMul x N = ∑ m ∈ Finset.range (N + 1), x ^ m / (m.factorial : ℝ) := by
  induction N with
  | zero => simp [accumExpShiftMul]
  | succ N ih =>
    rw [accumExpShiftMul, ih, termExpShiftMul_closed, ← Finset.sum_range_succ]

/-- Strict exp(x) on all ℝ from {add, div, mul} ONLY (no A0 = 0, no sub/minus!). -/
theorem exp_series_a0_one_strict (x : ℝ) :
    Tendsto (fun N => accumExpShiftMul x N) atTop (𝓝 (Real.exp x)) := by
  simp_rw [accumExpShiftMul_closed]
  have hsum : HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rwa [← Real.exp_eq_exp_ℝ] at h
  exact (tendsto_add_atTop_iff_nat 1).2 hsum.tendsto_sum_nat

/-- Enumerated n = 3 mul-free term recurrence: t_0 = x, t_k = div(t_{k-1}, div(add(k, 1), x)). -/
noncomputable def termExpShiftDiv (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => termExpShiftDiv x k / (((k : ℝ) + 1 + 1) / x)

noncomputable def accumExpShiftDiv (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => accumExpShiftDiv x N + termExpShiftDiv x N

/-- Domain-restricted exp(x) on x ≠ 0 from {add, div} ONLY (no A0 = 0, no sub/minus/mul!). -/
theorem exp_series_a0_one_mul_free (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun N => accumExpShiftDiv x N) atTop (𝓝 (Real.exp x)) := by
  have hterm : ∀ k, termExpShiftDiv x k = termExpShiftMul x k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [termExpShiftDiv, termExpShiftMul, ih]
      field_simp [hx]
  have hacc : ∀ N, accumExpShiftDiv x N = accumExpShiftMul x N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => simp [accumExpShiftDiv, accumExpShiftMul, ih, hterm]
  simp_rw [hacc]
  exact exp_series_a0_one_strict x

-- 2.2 n = 7, 8 (C_sep): cos, cosh, sinh, sin, artanh + strict ln from artanh

/-- Enumerated n = 7 cos recurrence: t_0 = 1, t_k = mul(t, div(sqr(x), add(k, sub(k, sqr(add(k, k)))))). -/
noncomputable def termCosN7 (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let kk : ℝ := (k : ℝ) + 1
    termCosN7 x k * ((x * x) / (kk + (kk - (kk + kk) * (kk + kk))))

theorem termCosN7_closed (x : ℝ) (m : ℕ) :
    termCosN7 x m = (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  induction m with
  | zero => simp [termCosN7]
  | succ m ih =>
    simp only [termCosN7, ih]
    have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hfac]
    have hden : ((m : ℝ) + 1) + (((m : ℝ) + 1) - (((m : ℝ) + 1) + ((m : ℝ) + 1)) * (((m : ℝ) + 1) + ((m : ℝ) + 1))) =
        -((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) := by ring
    rw [hden]
    have hne1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ (-1 : ℝ), pow_add x (2 * m) 2]
    field_simp [hne1, hne2, hne3]

theorem cos_series_n7_strict (x : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, termCosN7 x m) atTop (𝓝 (Real.cos x)) := by
  simp_rw [termCosN7_closed]
  exact (Real.hasSum_cos x).tendsto_sum_nat

/-- Enumerated n = 7 cosh recurrence: t_0 = 1, t_k = mul(t, div(sqr(x), mul(k, mul(2, add(k, sub(k, 1)))))). -/
noncomputable def termCoshN7 (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let kk : ℝ := (k : ℝ) + 1
    termCoshN7 x k * ((x * x) / (kk * (2 * (kk + (kk - 1)))))

theorem termCoshN7_closed (x : ℝ) (m : ℕ) :
    termCoshN7 x m = x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  induction m with
  | zero => simp [termCoshN7]
  | succ m ih =>
    simp only [termCoshN7, ih]
    have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hfac]
    have hden : ((m : ℝ) + 1) * (2 * (((m : ℝ) + 1) + (((m : ℝ) + 1) - 1))) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) := by ring
    rw [hden]
    have hne1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add x (2 * m) 2]
    field_simp [hne1, hne2, hne3]

theorem cosh_series_n7_strict (x : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, termCoshN7 x m) atTop (𝓝 (Real.cosh x)) := by
  simp_rw [termCoshN7_closed]
  exact (Real.hasSum_cosh x).tendsto_sum_nat

/-- Enumerated n = 7 sinh recurrence: t_0 = x, t_k = mul(t, div(sqr(x), add(k, add(k, sqr(add(k, k)))))). -/
noncomputable def termSinhN7 (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    let kk : ℝ := (k : ℝ) + 1
    termSinhN7 x k * ((x * x) / (kk + (kk + (kk + kk) * (kk + kk))))

theorem termSinhN7_closed (x : ℝ) (m : ℕ) :
    termSinhN7 x m = x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp [termSinhN7]
  | succ m ih =>
    simp only [termSinhN7, ih]
    have hfac : (2 * (m + 1) + 1).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hfac]
    have hden : ((m : ℝ) + 1) + (((m : ℝ) + 1) + (((m : ℝ) + 1) + ((m : ℝ) + 1)) * (((m : ℝ) + 1) + ((m : ℝ) + 1))) =
        (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) := by ring
    rw [hden]
    have hne1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hne3 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add x (2 * m + 1) 2]
    field_simp [hne1, hne2, hne3]

theorem sinh_series_n7_strict (x : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, termSinhN7 x m) atTop (𝓝 (Real.sinh x)) := by
  simp_rw [termSinhN7_closed]
  exact (Real.hasSum_sinh x).tendsto_sum_nat

/-- Enumerated n = 8 sin recurrence: t_0 = x, t_k = mul(t, div(sqr(x), minus(add(k, add(k, sqr(add(k, k))))))). -/
noncomputable def termSinN8 (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    let kk : ℝ := (k : ℝ) + 1
    termSinN8 x k * ((x * x) / -(kk + (kk + (kk + kk) * (kk + kk))))

theorem termSinN8_closed (x : ℝ) (m : ℕ) :
    termSinN8 x m = (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp [termSinN8]
  | succ m ih =>
    simp only [termSinN8, ih]
    have hfac : (2 * (m + 1) + 1).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hfac]
    have hden : -(((m : ℝ) + 1) + (((m : ℝ) + 1) + (((m : ℝ) + 1) + ((m : ℝ) + 1)) * (((m : ℝ) + 1) + ((m : ℝ) + 1)))) =
        -((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2)) := by ring
    rw [hden]
    have hne1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hne3 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_succ (-1 : ℝ), pow_add x (2 * m + 1) 2]
    field_simp [hne1, hne2, hne3]

theorem sin_series_n8_strict (x : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, termSinN8 x m) atTop (𝓝 (Real.sin x)) := by
  simp_rw [termSinN8_closed]
  exact (Real.hasSum_sin x).tendsto_sum_nat

/-- Enumerated n = 7 artanh recurrence: t_0 = x, t_k = mul(t, mul(sqr(x), sub(1, inv(add(k, half(1)))))). -/
noncomputable def termArtanhN7 (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    let kk : ℝ := (k : ℝ) + 1
    termArtanhN7 x k * ((x * x) * (1 - (kk + (1 / 2 : ℝ))⁻¹))

theorem termArtanhN7_closed (x : ℝ) (m : ℕ) :
    termArtanhN7 x m = x ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp [termArtanhN7]
  | succ m ih =>
    simp only [termArtanhN7, ih]
    have hne1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hne3 : ((m : ℝ) + 1 + (1 / 2 : ℝ)) ≠ 0 := by positivity
    push_cast
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add x (2 * m + 1) 2]
    field_simp [hne1, hne2, hne3]
    ring

/-- On |x| < 1, the enumerated n = 7 artanh series converges to artanh(x) = (1/2) ln((1+x)/(1-x)). -/
theorem artanh_series_n7_tendsto (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, termArtanhN7 x m) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))) := by
  simp_rw [termArtanhN7_closed]
  have hcase : ∀ y : ℝ, 0 < y → y < 1 →
      HasSum (fun m : ℕ => y ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
        ((1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y))) := by
    intro y hy0 hy1
    set a := (1 - y) / (2 * y)
    have ha : 0 < a := div_pos (by linarith) (by linarith)
    have hlog := Real.hasSum_log_one_add_inv ha
    have h1 : 1 / (2 * a + 1) = y := by
      have : 2 * a + 1 = 1 / y := by unfold a; field_simp [hy0.ne']; ring
      rw [this, one_div_one_div]
    have h2 : 1 + a⁻¹ = (1 + y) / (1 - y) := by
      unfold a; field_simp [hy0.ne', (sub_pos.2 hy1).ne']; ring
    rw [h1, h2] at hlog
    have hhalf := hlog.mul_left (1 / 2 : ℝ)
    convert hhalf using 1
    funext m; ring
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := by linarith
    have hlt1 : -x < 1 := by linarith [abs_lt.1 hx]
    have hs := (hcase (-x) hpos' hlt1).neg
    have hlogeq : -((1 / 2 : ℝ) * Real.log ((1 + -x) / (1 - -x))) =
        (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by
      have hne1 : 1 - x ≠ 0 := by linarith [abs_lt.1 hx]
      have hne2 : 1 + x ≠ 0 := by linarith [abs_lt.1 hx]
      have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by field_simp [hne1, hne2]; ring
      rw [hinv, Real.log_inv]; ring
    rw [hlogeq] at hs
    convert hs.tendsto_sum_nat using 1
    funext N; apply Finset.sum_congr rfl; intro m _
    rw [Odd.neg_pow ⟨m, rfl⟩]; ring
  · simp
  · exact (hcase x hpos (abs_lt.1 hx).2).tendsto_sum_nat

/-- For |x| ≥ 1, the enumerated n = 7 artanh series diverges (does not converge to any real limit). -/
theorem artanh_series_n7_diverges (x : ℝ) (hx : 1 ≤ |x|) (L : ℝ) :
    ¬ Tendsto (fun N => ∑ m ∈ Finset.range N, termArtanhN7 x m) atTop (𝓝 L) := by
  intro ht
  simp_rw [termArtanhN7_closed] at ht
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx1 : 1 ≤ x := by rwa [abs_of_nonneg hx0] at hx
    have hge : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1) ≤
        ∑ m ∈ Finset.range N, x ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
      intro N; apply Finset.sum_le_sum; intro m _
      exact div_le_div_of_nonneg_right (one_le_pow₀ hx1) (by positivity)
    have hharm : Tendsto (fun N => ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1)) atTop atTop := by
      have hns : ¬ Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1)) := by
        intro hs
        have hs2 : Summable (fun m : ℕ => (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) :=
          hs.of_nonneg_of_le (fun m => by positivity) (fun m => by
            have h1 : (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) = 1 / (2 * ((m : ℝ) + 1)) := by field_simp
            rw [h1]
            exact one_div_le_one_div_of_le (by positivity) (by linarith))
        have hs3 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) := by
          simpa using hs2.mul_left 2
        have hs4 : Summable (fun m : ℕ => ((m : ℝ))⁻¹) :=
          (summable_nat_add_iff 1).1 (by simpa [one_div, Nat.cast_add, Nat.cast_one] using hs3)
        exact Real.not_summable_natCast_inv hs4
      exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun m => by positivity) |>.1 hns
    exact not_tendsto_atTop_of_tendsto_nhds ht (tendsto_atTop_mono hge hharm)
  · have hx1 : 1 ≤ -x := by rwa [abs_of_neg hx0] at hx
    have ht' : Tendsto (fun N => ∑ m ∈ Finset.range N, (-x) ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) atTop (𝓝 (-L)) := by
      have := ht.neg
      convert this using 1
      funext N; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro m _
      rw [Odd.neg_pow ⟨m, rfl⟩]; ring
    have hge : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1) ≤
        ∑ m ∈ Finset.range N, (-x) ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
      intro N; apply Finset.sum_le_sum; intro m _
      exact div_le_div_of_nonneg_right (one_le_pow₀ hx1) (by positivity)
    have hharm : Tendsto (fun N => ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1)) atTop atTop := by
      have hns : ¬ Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1)) := by
        intro hs
        have hs2 : Summable (fun m : ℕ => (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) :=
          hs.of_nonneg_of_le (fun m => by positivity) (fun m => by
            have h1 : (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) = 1 / (2 * ((m : ℝ) + 1)) := by field_simp
            rw [h1]
            exact one_div_le_one_div_of_le (by positivity) (by linarith))
        have hs3 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) := by
          simpa using hs2.mul_left 2
        have hs4 : Summable (fun m : ℕ => ((m : ℝ))⁻¹) :=
          (summable_nat_add_iff 1).1 (by simpa [one_div, Nat.cast_add, Nat.cast_one] using hs3)
        exact Real.not_summable_natCast_inv hs4
      exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun m => by positivity) |>.1 hns
    exact not_tendsto_atTop_of_tendsto_nhds ht' (tendsto_atTop_mono hge hharm)

/-- STRICT ROUTE: the enumerated n = 7 artanh series converges to a real limit iff |x| < 1! -/
theorem artanh_series_n7_strict (x : ℝ) :
    (∃ L : ℝ, Tendsto (fun N => ∑ m ∈ Finset.range N, termArtanhN7 x m) atTop (𝓝 L)) ↔ |x| < 1 := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra h
    exact artanh_series_n7_diverges x (not_lt.mp h) L hL
  · intro hx
    exact ⟨(1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)), artanh_series_n7_tendsto x hx⟩

/-- Strict ln(x) from artanh + rational ops: 2 * artanh((x - 1) / (x + 1)) = ln(x) strictly on x > 0. -/
theorem ln_via_artanh_strict (x : ℝ) :
    (x + 1 ≠ 0 ∧ |(x - 1) / (x + 1)| < 1) ↔ 0 < x := by
  constructor
  · rintro ⟨hne, hlt⟩
    rw [abs_div, div_lt_one (abs_pos.2 hne), ← sq_lt_sq] at hlt
    nlinarith
  · intro hx
    have hpos : 0 < x + 1 := by linarith
    refine ⟨hpos.ne', ?_⟩
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
    constructor <;> linarith

theorem ln_via_artanh_value (x : ℝ) (hx : 0 < x) :
    2 * ((1 / 2 : ℝ) * Real.log ((1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)))) = Real.log x := by
  have hpos : x + 1 ≠ 0 := by linarith
  have hfrac : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hpos]; ring
  rw [hfrac]; ring

-- ============================================================================
-- 3. SEPARATE MECHANICAL EXTENSION E1 (Kept strictly outside primary results)
--    Newton's iteration for ln(x) when exp enters the Family A step pool:
--    a' = a + x / exp(a) - 1, from a0 = 1.
-- ============================================================================

noncomputable def newtonLnStep (x a : ℝ) : ℝ := a + x / Real.exp a - 1

def iter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

lemma newtonLnStep_ge_log (x a : ℝ) (hx : 0 < x) : Real.log x ≤ newtonLnStep x a := by
  unfold newtonLnStep
  have h1 := Real.add_one_le_exp (Real.log x - a)
  have h2 : Real.exp (Real.log x - a) = x / Real.exp a := by
    rw [Real.exp_sub, Real.exp_log hx]
  linarith

lemma newtonLnStep_le_self (x a : ℝ) (hx : 0 < x) (ha : Real.log x ≤ a) :
    newtonLnStep x a ≤ a := by
  unfold newtonLnStep
  have hexp : x ≤ Real.exp a := by
    calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp a := Real.exp_le_exp.2 ha
  have hdiv : x / Real.exp a ≤ 1 := (div_le_one (Real.exp_pos a)).2 hexp
  linarith

/-- EXTENSION E1 (strict on x > 0): Newton's iteration a' = a + x / exp(a) - 1 from a0 = 1
converges to ln(x) for every x > 0 and diverges to -∞ for every x ≤ 0. -/
theorem extension_e1_newton_ln_strict (x : ℝ) :
    (∃ L : ℝ, Tendsto (fun m => iter (newtonLnStep x) m 1) atTop (𝓝 L)) ↔ 0 < x := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hx
    push Not at hx
    have hle : ∀ m : ℕ, iter (newtonLnStep x) m 1 ≤ 1 - (m : ℝ) := by
      intro m
      induction m with
      | zero => simp [iter]
      | succ m ih =>
        simp only [iter, newtonLnStep]
        have hdiv : x / Real.exp (iter (newtonLnStep x) m 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le
        push_cast; linarith
    have hneg : Tendsto (fun m : ℕ => (1 : ℝ) - (m : ℝ)) atTop atBot := by
      have h1 : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := (1 : ℝ))).add_atBot h1
    have hbot : Tendsto (fun m => iter (newtonLnStep x) m 1) atTop atBot :=
      tendsto_atBot_mono hle hneg
    exact not_tendsto_atBot_of_tendsto_nhds hL hbot
  · intro hx
    refine ⟨Real.log x, ?_⟩
    set u : ℕ → ℝ := fun m => iter (newtonLnStep x) (m + 1) 1
    have hlow : ∀ m, Real.log x ≤ u m := fun m => newtonLnStep_ge_log x (iter (newtonLnStep x) m 1) hx
    have hanti : Antitone u := antitone_nat_of_succ_le fun m =>
      newtonLnStep_le_self x (u m) hx (hlow m)
    have hbdd : BddBelow (Set.range u) := ⟨Real.log x, by rintro _ ⟨m, rfl⟩; exact hlow m⟩
    have hconv : Tendsto u atTop (𝓝 (⨅ m, u m)) := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ m, u m
    have hshift : Tendsto (fun m => u (m + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hconv
    have hstep : Tendsto (fun m => u m + x / Real.exp (u m) - 1) atTop (𝓝 (L + x / Real.exp L - 1)) :=
      ((hconv.add (tendsto_const_nhds.div (Real.continuous_exp.continuousAt.tendsto.comp hconv)
        (Real.exp_pos L).ne')).sub tendsto_const_nhds)
    have hfix : L = L + x / Real.exp L - 1 := tendsto_nhds_unique hshift hstep
    have hdiv1 : x / Real.exp L = 1 := by linarith
    have hexpL : Real.exp L = x := by
      have := (div_eq_one_iff_eq (Real.exp_pos L).ne').1 hdiv1
      exact this.symm
    have hLeq : L = Real.log x := by rw [← hexpL, Real.log_exp]
    rw [hLeq] at hconv
    exact (tendsto_add_atTop_iff_nat 1).1 hconv


-- Separate mechanical composition tier: found at composition size 5.
theorem composition_ln_strict (x : ℝ) :
    (((x + 1) / 2 ≠ 0 ∧ |1 - (((x + 1) / 2)⁻¹)| < 1) ↔ 0 < x) ∧
    (0 < x → 2 * ((1 / 2 : ℝ) * Real.log
      ((1 + (1 - (((x + 1) / 2)⁻¹))) / (1 - (1 - (((x + 1) / 2)⁻¹))))) = Real.log x) := by
  have heq : ∀ y : ℝ, y + 1 ≠ 0 → 1 - (((y + 1) / 2)⁻¹) = (y - 1) / (y + 1) := by
    intro y hy
    field_simp [hy]
    ring
  constructor
  · constructor
    · rintro ⟨h, hl⟩
      have hy : x + 1 ≠ 0 := by intro hz; apply h; simp [hz]
      rw [heq x hy] at hl
      exact (ln_via_artanh_strict x).1 ⟨hy, hl⟩
    · intro hx
      rcases (ln_via_artanh_strict x).2 hx with ⟨hy, hl⟩
      exact ⟨div_ne_zero hy (by norm_num), by rwa [heq x hy]⟩
  · intro hx
    rw [heq x (by linarith)]
    exact ln_via_artanh_value x hx

-- The size-4 E1 enumerator recorded this equivalent spelling of Newton's step.
noncomputable def enumeratedNewtonLnStep (x a : ℝ) : ℝ := a - (1 - x / Real.exp a)

theorem enumeratedNewtonLnStep_eq (x : ℝ) : enumeratedNewtonLnStep x = newtonLnStep x := by
  funext a
  unfold enumeratedNewtonLnStep newtonLnStep
  ring

theorem extension_e1_enumerated_newton_ln_strict (x : ℝ) :
    ((∃ L : ℝ, Tendsto (fun m => iter (enumeratedNewtonLnStep x) m 1) atTop (𝓝 L)) ↔ 0 < x) ∧
    (0 < x → Tendsto (fun m => iter (enumeratedNewtonLnStep x) m 1) atTop (𝓝 (Real.log x))) := by
  rw [enumeratedNewtonLnStep_eq]
  refine ⟨extension_e1_newton_ln_strict x, ?_⟩
  intro hx
  obtain ⟨L, hL⟩ := (extension_e1_newton_ln_strict x).2 hx
  have hs : Tendsto (fun m => iter (newtonLnStep x) (m + 1) 1) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hL
  have hc : Continuous (newtonLnStep x) := by
    unfold newtonLnStep
    exact (continuous_id.add (continuous_const.div Real.continuous_exp
      (fun a => (Real.exp_pos a).ne'))).sub continuous_const
  have ht : Tendsto (fun m => newtonLnStep x (iter (newtonLnStep x) m 1)) atTop
      (𝓝 (newtonLnStep x L)) := (hc.tendsto L).comp hL
  have hf : L = L + x / Real.exp L - 1 := tendsto_nhds_unique hs ht
  have hdiv : x / Real.exp L = 1 := by linarith
  have he : Real.exp L = x := ((div_eq_one_iff_eq (Real.exp_pos L).ne').1 hdiv).symm
  have hlog : L = Real.log x := by rw [← he, Real.log_exp]
  rwa [hlog] at hL

end OperatorMapStage5
