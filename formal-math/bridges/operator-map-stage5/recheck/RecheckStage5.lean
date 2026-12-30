import OperatorMapStage5
import OperatorMapStage4

/-!
# Stage 5 Recheck — Skeptical Audit of Family A Impossibility & Relaxations

1. Non-vacuity witness: Heron's iteration satisfies all hypotheses of
   OperatorMapStage5.familyA_limit_algebraic on (0, 4) for Real.sqrt.
2. Relaxation 2a (x-dependent starting value a0(x)):
   Still cannot reach exp, ln, sin, cos for any rational a0(x) (or any a0 with F ≠ a0).
3. Relaxation 2c (periodic orbits / reading out every p-th iterate a_{p*m + r}):
   Still cannot reach exp, ln, sin, cos for any p ≥ 1, r : ℕ.
4. Relaxation 2d (fixed finite number of steps M):
   Cannot equal exp, ln, sin, cos on any open interval (approximation only).
5. Relaxation 2b & 2e (3-variable coupled rational systems with NO external counter,
   and direct hypergeometric series for ln with rational t0(x)):
   Proved strict witnesses for exp, cos, sin, and ln.

Zero sorry, zero native_decide, standard Lean axioms only.
-/

namespace RecheckStage5

open Filter Topology Real BigOperators Polynomial OperatorMapStage5

-- ============================================================================
-- 1. Non-vacuity Witness for familyA_limit_algebraic (Heron's Iteration)
-- ============================================================================

def heronExpr : RatExpr := .avg .varA (.div .varX .varA)

lemma heronExpr_evalOpt_pos (x a : ℝ) (ha : a ≠ 0) :
    heronExpr.evalOpt x a = some ((a + x / a) / 2) := by
  simp [heronExpr, RatExpr.evalOpt, ha]

lemma heron_partialIter_eq (x : ℝ) (hx : 0 < x) :
    ∀ m, partialIter (heronExpr.evalOpt x) m 1 =
      some (OperatorMapStage4.iter (OperatorMapStage4.heronStep x) m 1) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpos : 0 < OperatorMapStage4.iter (OperatorMapStage4.heronStep x) m 1 :=
      OperatorMapStage4.heron_pos x 1 hx zero_lt_one m
    simp only [partialIter, ih, Option.bind_some, heronExpr_evalOpt_pos x _ hpos.ne']
    rfl

/-- Positive non-vacuity witness: Heron's iteration satisfies the exact hypotheses of
OperatorMapStage5.familyA_limit_algebraic on (0, 4) with limit Real.sqrt. -/
theorem heron_satisfies_familyA_hyp :
    (∃ x ∈ Set.Ioo (0 : ℝ) 4, Real.sqrt x ≠ 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 4,
      PartialConverges (fun m => partialIter (heronExpr.evalOpt x) m 1) (Real.sqrt x)) := by
  refine ⟨⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun x hx => ?_⟩
  · intro h
    have := congr_arg (fun t => t ^ 2) h
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
  · refine ⟨fun m => OperatorMapStage4.iter (OperatorMapStage4.heronStep x) m 1,
      heron_partialIter_eq x hx.1, ?_⟩
    exact OperatorMapStage4.heron_sqrt_strict x hx.1.le

theorem heron_limit_algebraic :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 4, evalBiv R x (Real.sqrt x) = 0 :=
  familyA_limit_algebraic heronExpr 1 Real.sqrt (Set.Ioo 0 4)
    heron_satisfies_familyA_hyp.1 heron_satisfies_familyA_hyp.2

-- ============================================================================
-- Helper: Unbounded-size transcendence corollaries from any algebraic relation
-- ============================================================================

private lemma no_alg_exp (u v : ℝ) (huv : u < v)
    (h : ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.exp x) = 0) :
    False := by
  rcases h with ⟨R, hR, hvan⟩
  exact real_exp_transcendental u v huv R hR hvan

private lemma no_alg_ln (u v : ℝ) (hu : 0 < u) (huv : u < v)
    (h : ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.log x) = 0) :
    False := by
  rcases h with ⟨R, hR, hvan⟩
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
  simpa [Real.log_exp] using hvan (Real.exp t) het

private lemma no_alg_sin (u v : ℝ) (huv : u < v)
    (h : ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.sin x) = 0) :
    False := by
  rcases h with ⟨R, hR, hvan⟩
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  rcases poly_in_z_of_sin_or_cos (liftRtoC R) (liftRtoC_ne_zero hR) (2 * Complex.I) h2I (-1)
    with ⟨T, hT, hTeval⟩
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero u v huv T.natDegree T le_rfl hT ?_
  intro x hx
  rw [hTeval x (Complex.exp (Complex.I * (x : ℂ))) (Complex.exp_ne_zero _)]
  have hsin : (Complex.exp (Complex.I * (x : ℂ)) + (-1) * (Complex.exp (Complex.I * (x : ℂ)))⁻¹) /
      (2 * Complex.I) = ((Real.sin x : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    have h1 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    have h2 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  rw [hsin, evalBivC_liftRtoC, hvan x hx, Complex.ofReal_zero, mul_zero]

private lemma no_alg_cos (u v : ℝ) (huv : u < v)
    (h : ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.cos x) = 0) :
    False := by
  rcases h with ⟨R, hR, hvan⟩
  rcases poly_in_z_of_sin_or_cos (liftRtoC R) (liftRtoC_ne_zero hR) 2 two_ne_zero 1
    with ⟨T, hT, hTeval⟩
  refine complex_exp_transcendental_on_Ioo Complex.I Complex.I_ne_zero u v huv T.natDegree T le_rfl hT ?_
  intro x hx
  rw [hTeval x (Complex.exp (Complex.I * (x : ℂ))) (Complex.exp_ne_zero _)]
  have hcos : (Complex.exp (Complex.I * (x : ℂ)) + 1 * (Complex.exp (Complex.I * (x : ℂ)))⁻¹) / 2 =
      ((Real.cos x : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have h1 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    have h2 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
    rw [h1, h2]; ring
  rw [hcos, evalBivC_liftRtoC, hvan x hx, Complex.ofReal_zero, mul_zero]

-- ============================================================================
-- 2a. Relaxation: Starting Value Depending on x (a0 : ℝ → ℝ)
-- ============================================================================

/-- Even if the starting value a0(x) varies arbitrarily with x, any Family A
iteration that moves at least one point (∃ x ∈ I, F x ≠ a0 x) still forces F
to satisfy a nonzero bivariate polynomial equation R(x, F x) = 0 on I. -/
theorem familyA_varStart_limit_algebraic (e : RatExpr) (a0 F : ℝ → ℝ) (I : Set ℝ)
    (hmove : ∃ x ∈ I, F x ≠ a0 x)
    (hconv : ∀ x ∈ I, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  rcases ratExpr_poly_repr e with ⟨P, Q, hPQ⟩
  refine ⟨P - X * Q, ?_, ?_⟩
  · intro hzero
    have hPeQ : P = X * Q := sub_eq_zero.mp hzero
    rcases hmove with ⟨x, hxI, hFx⟩
    rcases hconv x hxI with ⟨v, hv, hvt⟩
    have hvconst : ∀ m, v m = a0 x := by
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
    have hlim : F x = a0 x := tendsto_nhds_unique hvt
      (tendsto_const_nhds.congr fun m => (hvconst m).symm)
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

/-- Helper: any function given by a RatExpr at fixed a = c is algebraic on I. -/
lemma ratExpr_eval_algebraic (s : RatExpr) (c : ℝ) (F : ℝ → ℝ) (I : Set ℝ) (hne : I.Nonempty)
    (heval : ∀ x ∈ I, s.evalOpt x c = some (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  rcases ratExpr_poly_repr s with ⟨P, Q, hPQ⟩
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * Polynomial.C (c ^ i)
  let q : Polynomial ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * Polynomial.C (c ^ i)
  have hp : ∀ x, p.eval x = evalBiv P x c := by
    intro x
    unfold p evalBiv
    rw [Polynomial.eval_finsetSum]
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)]
    · apply Finset.sum_congr rfl
      intro i _
      simp [Polynomial.coeff_map, Polynomial.eval_mul, Polynomial.eval_C]
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  have hq : ∀ x, q.eval x = evalBiv Q x c := by
    intro x
    unfold q evalBiv
    rw [Polynomial.eval_finsetSum]
    rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)]
    · apply Finset.sum_congr rfl
      intro i _
      simp [Polynomial.coeff_map, Polynomial.eval_mul, Polynomial.eval_C]
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  refine ⟨C p - X * C q, ?_, ?_⟩
  · intro hzero
    rcases hne with ⟨x0, hx0⟩
    have hQ0 : evalBiv Q x0 c ≠ 0 := (hPQ x0 c (F x0) (heval x0 hx0)).1
    have hcoeff1 : (C p - X * C q).coeff 1 = -q := by
      simp [Polynomial.coeff_C]
    have hq0 : q = 0 := by
      have := congr_arg (fun r => r.coeff 1) hzero
      rw [hcoeff1, Polynomial.coeff_zero] at this
      exact neg_eq_zero.mp this
    have : evalBiv Q x0 c = 0 := by rw [← hq x0, hq0, Polynomial.eval_zero]
    exact hQ0 this
  · intro x hx
    have hrel := (hPQ x c (F x) (heval x hx)).2
    simp only [evalBiv_sub, evalBiv_mul, evalBiv_X, evalBiv_C, hp x, hq x]
    linarith

/-- If a0(x) is given by ANY RatExpr s(x, c), Family A still yields an algebraic limit. -/
theorem familyA_ratStart_limit_algebraic (e s : RatExpr) (c : ℝ) (a0 F : ℝ → ℝ) (I : Set ℝ)
    (hne : I.Nonempty)
    (ha0 : ∀ x ∈ I, s.evalOpt x c = some (a0 x))
    (hconv : ∀ x ∈ I, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  by_cases hmove : ∃ x ∈ I, F x ≠ a0 x
  · exact familyA_varStart_limit_algebraic e a0 F I hmove hconv
  · push Not at hmove
    exact ratExpr_eval_algebraic s c F I hne (fun x hx => by rw [hmove x hx]; exact ha0 x hx)

theorem familyA_ratStart_cannot_reach_exp (e s : RatExpr) (c u v : ℝ) (huv : u < v)
    (a0 : ℝ → ℝ) (ha0 : ∀ x ∈ Set.Ioo u v, s.evalOpt x c = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.exp x)) :
    False :=
  no_alg_exp u v huv (familyA_ratStart_limit_algebraic e s c a0 Real.exp (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) ha0 hconv)

theorem familyA_ratStart_cannot_reach_ln (e s : RatExpr) (c u v : ℝ) (hu : 0 < u) (huv : u < v)
    (a0 : ℝ → ℝ) (ha0 : ∀ x ∈ Set.Ioo u v, s.evalOpt x c = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.log x)) :
    False :=
  no_alg_ln u v hu huv (familyA_ratStart_limit_algebraic e s c a0 Real.log (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) ha0 hconv)

theorem familyA_ratStart_cannot_reach_sin (e s : RatExpr) (c u v : ℝ) (huv : u < v)
    (a0 : ℝ → ℝ) (ha0 : ∀ x ∈ Set.Ioo u v, s.evalOpt x c = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.sin x)) :
    False :=
  no_alg_sin u v huv (familyA_ratStart_limit_algebraic e s c a0 Real.sin (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) ha0 hconv)

theorem familyA_ratStart_cannot_reach_cos (e s : RatExpr) (c u v : ℝ) (huv : u < v)
    (a0 : ℝ → ℝ) (ha0 : ∀ x ∈ Set.Ioo u v, s.evalOpt x c = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.cos x)) :
    False :=
  no_alg_cos u v huv (familyA_ratStart_limit_algebraic e s c a0 Real.cos (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) ha0 hconv)

-- ============================================================================
-- 2c & 2d. Relaxations: Periodic Orbits (a_{p*m + r}) and Fixed Finite Steps (M)
-- ============================================================================

/-- Substitute g for varA in e. -/
def substA : RatExpr → RatExpr → RatExpr
  | .varA, g => g
  | .varX, _ => .varX
  | .one,  _ => .one
  | .two,  _ => .two
  | .inv e, g => .inv (substA e g)
  | .half e, g => .half (substA e g)
  | .minus e, g => .minus (substA e g)
  | .sqr e, g => .sqr (substA e g)
  | .add e1 e2, g => .add (substA e1 g) (substA e2 g)
  | .sub e1 e2, g => .sub (substA e1 g) (substA e2 g)
  | .mul e1 e2, g => .mul (substA e1 g) (substA e2 g)
  | .div e1 e2, g => .div (substA e1 g) (substA e2 g)
  | .avg e1 e2, g => .avg (substA e1 g) (substA e2 g)

lemma evalOpt_substA (e g : RatExpr) (x a v : ℝ) (hg : g.evalOpt x a = some v) :
    (substA e g).evalOpt x a = e.evalOpt x v := by
  induction e with
  | varA => exact hg
  | varX | one | two => rfl
  | inv e ih => simp [substA, RatExpr.evalOpt, ih]
  | half e ih => simp [substA, RatExpr.evalOpt, ih]
  | minus e ih => simp [substA, RatExpr.evalOpt, ih]
  | sqr e ih => simp [substA, RatExpr.evalOpt, ih]
  | add e1 e2 ih1 ih2 => simp [substA, RatExpr.evalOpt, ih1, ih2]
  | sub e1 e2 ih1 ih2 => simp [substA, RatExpr.evalOpt, ih1, ih2]
  | mul e1 e2 ih1 ih2 => simp [substA, RatExpr.evalOpt, ih1, ih2]
  | div e1 e2 ih1 ih2 => simp [substA, RatExpr.evalOpt, ih1, ih2]
  | avg e1 e2 ih1 ih2 => simp [substA, RatExpr.evalOpt, ih1, ih2]

/-- p-fold composition of e in varA. -/
def compN (e : RatExpr) : ℕ → RatExpr
  | 0 => .varA
  | p + 1 => substA e (compN e p)

lemma evalOpt_compN_eq_partialIter (e : RatExpr) (x : ℝ) :
    ∀ p a, (∀ j ≤ p, (partialIter (e.evalOpt x) j a).isSome) →
      (compN e p).evalOpt x a = partialIter (e.evalOpt x) p a := by
  intro p
  induction p with
  | zero => intro a _; rfl
  | succ p ih =>
    intro a hdef
    have hp : (partialIter (e.evalOpt x) p a).isSome := hdef p (Nat.le_succ p)
    rcases Option.isSome_iff_exists.1 hp with ⟨v, hv⟩
    have ihp := ih a (fun j hj => hdef j (Nat.le_trans hj (Nat.le_succ p)))
    rw [hv] at ihp
    simp only [compN, partialIter, hv, Option.bind_some]
    exact evalOpt_substA e (compN e p) x a v ihp

lemma partialIter_add (f : ℝ → Option ℝ) (m n : ℕ) (a : ℝ) :
    partialIter f (m + n) a = (partialIter f m a).bind (partialIter f n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, partialIter]
    cases partialIter f m a <;> rfl
  | succ n ih =>
    rw [← Nat.add_assoc, partialIter, ih]
    cases partialIter f m a with
    | none => rfl
    | some v => rfl

/-- Relaxation 2d: Stopping after a fixed finite number of steps M yields an algebraic
(in fact rational) function of x, so it can only approximate exp, ln, sin, cos. -/
theorem familyA_finite_steps_algebraic (e : RatExpr) (a0 : ℝ) (M : ℕ) (F : ℝ → ℝ)
    (I : Set ℝ) (hne : I.Nonempty)
    (hfin : ∀ x ∈ I, partialIter (e.evalOpt x) M a0 = some (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  refine ratExpr_eval_algebraic (compN e M) a0 F I hne ?_
  intro x hx
  have hdef : ∀ j ≤ M, (partialIter (e.evalOpt x) j a0).isSome := by
    intro j hj
    have hM := hfin x hx
    have hsplit : M = j + (M - j) := (Nat.add_sub_cancel' hj).symm
    rw [hsplit, partialIter_add] at hM
    cases h : partialIter (e.evalOpt x) j a0 with
    | none => simp [h] at hM
    | some _ => simp
  rw [evalOpt_compN_eq_partialIter e x M a0 hdef]
  exact hfin x hx

theorem familyA_finite_steps_cannot_reach_exp (e : RatExpr) (a0 : ℝ) (M : ℕ) (u v : ℝ) (huv : u < v)
    (hfin : ∀ x ∈ Set.Ioo u v, partialIter (e.evalOpt x) M a0 = some (Real.exp x)) : False :=
  no_alg_exp u v huv (familyA_finite_steps_algebraic e a0 M Real.exp (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hfin)

theorem familyA_finite_steps_cannot_reach_ln (e : RatExpr) (a0 : ℝ) (M : ℕ) (u v : ℝ)
    (hu : 0 < u) (huv : u < v)
    (hfin : ∀ x ∈ Set.Ioo u v, partialIter (e.evalOpt x) M a0 = some (Real.log x)) : False :=
  no_alg_ln u v hu huv (familyA_finite_steps_algebraic e a0 M Real.log (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hfin)

theorem familyA_finite_steps_cannot_reach_sin (e : RatExpr) (a0 : ℝ) (M : ℕ) (u v : ℝ) (huv : u < v)
    (hfin : ∀ x ∈ Set.Ioo u v, partialIter (e.evalOpt x) M a0 = some (Real.sin x)) : False :=
  no_alg_sin u v huv (familyA_finite_steps_algebraic e a0 M Real.sin (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hfin)

theorem familyA_finite_steps_cannot_reach_cos (e : RatExpr) (a0 : ℝ) (M : ℕ) (u v : ℝ) (huv : u < v)
    (hfin : ∀ x ∈ Set.Ioo u v, partialIter (e.evalOpt x) M a0 = some (Real.cos x)) : False :=
  no_alg_cos u v huv (familyA_finite_steps_algebraic e a0 M Real.cos (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hfin)

/-- Relaxation 2c: Reading out every p-th iterate a_{p*m + r} (e.g. a periodic orbit)
is equivalent to Family A iteration of compN e p from rational start a_r(x), so its
limit is STILL algebraic! -/
theorem familyA_periodic_limit_algebraic (e : RatExpr) (a0 : ℝ) (p r : ℕ) (_hp : 0 < p)
    (F : ℝ → ℝ) (I : Set ℝ) (hne : I.Nonempty)
    (hconv : ∀ x ∈ I, PartialConverges (fun m => partialIter (e.evalOpt x) (p * m + r) a0) (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  have har_ex : ∀ x ∈ I, ∃ w, partialIter (e.evalOpt x) r a0 = some w := by
    intro x hx
    rcases hconv x hx with ⟨v, hv, _⟩
    have h0 := hv 0
    simp only [mul_zero, zero_add] at h0
    exact ⟨v 0, h0⟩
  choose ar har using fun x (hx : x ∈ I) => har_ex x hx
  classical
  let a0' : ℝ → ℝ := fun x => if hx : x ∈ I then ar x hx else 0
  have ha0'_eval : ∀ x ∈ I, (compN e r).evalOpt x a0 = some (a0' x) := by
    intro x hx
    have hdef : ∀ j ≤ r, (partialIter (e.evalOpt x) j a0).isSome := by
      intro j hj
      have hr := har x hx
      have hsplit : r = j + (r - j) := (Nat.add_sub_cancel' hj).symm
      rw [hsplit, partialIter_add] at hr
      cases h : partialIter (e.evalOpt x) j a0 with
      | none => simp [h] at hr
      | some _ => simp
    rw [evalOpt_compN_eq_partialIter e x r a0 hdef]
    simp [a0', hx, har x hx]
  refine familyA_ratStart_limit_algebraic (compN e p) (compN e r) a0 a0' F I hne ha0'_eval ?_
  intro x hx
  rcases hconv x hx with ⟨v, hv, hvt⟩
  refine ⟨v, ?_, hvt⟩
  intro m
  induction m with
  | zero =>
    have h0 := hv 0
    simp only [mul_zero, zero_add] at h0
    have hreq : a0' x = v 0 := by
      have : some (a0' x) = some (v 0) := by
        calc some (a0' x) = partialIter (e.evalOpt x) r a0 := by simp [a0', hx, har x hx]
          _ = some (v 0) := h0
      exact Option.some.inj this
    simp [partialIter, hreq]
  | succ m ih =>
    simp only [partialIter, ih, Option.bind_some]
    have hstep : partialIter (e.evalOpt x) p (v m) = some (v (m + 1)) := by
      have h1 : partialIter (e.evalOpt x) (p * (m + 1) + r) a0 = some (v (m + 1)) := hv (m + 1)
      have hsplit : p * (m + 1) + r = (p * m + r) + p := by ring
      have hvm : partialIter (e.evalOpt x) (p * m + r) a0 = some (v m) := hv m
      rw [hsplit, partialIter_add, hvm, Option.bind_some] at h1
      exact h1
    have hdefp : ∀ j ≤ p, (partialIter (e.evalOpt x) j (v m)).isSome := by
      intro j hj
      have hs := hstep
      have hsp : p = j + (p - j) := (Nat.add_sub_cancel' hj).symm
      rw [hsp, partialIter_add] at hs
      cases h : partialIter (e.evalOpt x) j (v m) with
      | none => simp [h] at hs
      | some _ => simp
    rw [evalOpt_compN_eq_partialIter e x p (v m) hdefp, hstep]

theorem familyA_periodic_cannot_reach_exp (e : RatExpr) (a0 : ℝ) (p r : ℕ) (hp : 0 < p)
    (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) (p * m + r) a0) (Real.exp x)) :
    False :=
  no_alg_exp u v huv (familyA_periodic_limit_algebraic e a0 p r hp Real.exp (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hconv)

theorem familyA_periodic_cannot_reach_ln (e : RatExpr) (a0 : ℝ) (p r : ℕ) (hp : 0 < p)
    (u v : ℝ) (hu : 0 < u) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) (p * m + r) a0) (Real.log x)) :
    False :=
  no_alg_ln u v hu huv (familyA_periodic_limit_algebraic e a0 p r hp Real.log (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hconv)

theorem familyA_periodic_cannot_reach_sin (e : RatExpr) (a0 : ℝ) (p r : ℕ) (hp : 0 < p)
    (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) (p * m + r) a0) (Real.sin x)) :
    False :=
  no_alg_sin u v huv (familyA_periodic_limit_algebraic e a0 p r hp Real.sin (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hconv)

theorem familyA_periodic_cannot_reach_cos (e : RatExpr) (a0 : ℝ) (p r : ℕ) (hp : 0 < p)
    (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) (p * m + r) a0) (Real.cos x)) :
    False :=
  no_alg_cos u v huv (familyA_periodic_limit_algebraic e a0 p r hp Real.cos (Set.Ioo u v)
    (Set.nonempty_Ioo.2 huv) hconv)

-- ============================================================================
-- 2b & 2e. 3-Variable Coupled Rational Systems (NO External Counter!)
--           & Direct Hypergeometric Series for ln(x) on all x > 0
-- ============================================================================

/-- Autonomous 3-variable coupled iteration (A', t', k') = step(A, t, k) with no external counter. -/
def iter3 (step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | 0, s => s
  | m + 1, s => step (iter3 step m s)

/-- Mechanically enumerated 3-variable coupled system for exp(x) (total size 4):
(A', t', k') = (add(A, t), mul(t, div(x, k)), add(k, 1)) from (0, 1, 1). -/
noncomputable def expCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * (x / s.2.2), s.2.2 + 1)

lemma expCoupled3_state (x : ℝ) :
    ∀ m, iter3 (expCoupled3Step x) m (0, 1, 1) =
      (∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ),
       x ^ m / (m.factorial : ℝ),
       (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3]
  | succ m ih =>
    simp only [iter3, ih, expCoupled3Step, Finset.sum_range_succ, Nat.cast_succ, Prod.mk.injEq, true_and, and_true]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    field_simp [h1, h2]

theorem coupled3_exp_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (expCoupled3Step x) m (0, 1, 1)).1) atTop (𝓝 (Real.exp x)) := by
  have h : (fun m => (iter3 (expCoupled3Step x) m (0, 1, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ)) := by
    funext m; rw [expCoupled3_state]
  rw [h]
  have hts : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x)
  exact hts.tendsto_sum_nat

/-- 3-variable coupled rational system for cos(x) (from enumerated n=7 C_sep recurrence,
supplied in coupled-3 form, no external counter). -/
noncomputable def cosCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * ((x * x) / (s.2.2 + (s.2.2 - (s.2.2 + s.2.2) * (s.2.2 + s.2.2)))), s.2.2 + 1)

lemma cosCoupled3_state (x : ℝ) :
    ∀ m, iter3 (cosCoupled3Step x) m (0, 1, 1) =
      (∑ j ∈ Finset.range m, termCosN7 x j, termCosN7 x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termCosN7]
  | succ m ih =>
    simp only [iter3, ih, cosCoupled3Step, Finset.sum_range_succ, termCosN7, Nat.cast_succ]

theorem coupled3_cos_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (cosCoupled3Step x) m (0, 1, 1)).1) atTop (𝓝 (Real.cos x)) := by
  have h : (fun m => (iter3 (cosCoupled3Step x) m (0, 1, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termCosN7 x j) := by
    funext m; rw [cosCoupled3_state]
  rw [h]
  exact cos_series_n7_strict x

/-- 3-variable coupled rational system for sin(x) (from enumerated n=8 C_sep recurrence,
supplied in coupled-3 form, no external counter). -/
noncomputable def sinCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * ((x * x) / -(s.2.2 + (s.2.2 + (s.2.2 + s.2.2) * (s.2.2 + s.2.2)))), s.2.2 + 1)

lemma sinCoupled3_state (x : ℝ) :
    ∀ m, iter3 (sinCoupled3Step x) m (0, x, 1) =
      (∑ j ∈ Finset.range m, termSinN8 x j, termSinN8 x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termSinN8]
  | succ m ih =>
    simp only [iter3, ih, sinCoupled3Step, Finset.sum_range_succ, termSinN8, Nat.cast_succ]

theorem coupled3_sin_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (sinCoupled3Step x) m (0, x, 1)).1) atTop (𝓝 (Real.sin x)) := by
  have h : (fun m => (iter3 (sinCoupled3Step x) m (0, x, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termSinN8 x j) := by
    funext m; rw [sinCoupled3_state]
  rw [h]
  exact sin_series_n8_strict x

/-- Direct hypergeometric series & 3-variable coupled rational system for ln(x) on ALL x > 0
(supplied witness; uses rational x-dependent initial term t0(x) = 2 * (x - 1) / (x + 1)):
  A' = A + t, t' = t * ((x - 1)/(x + 1))^2 * (1 - 1 / (k + 1/2)), k' = k + 1,
  from (A0, t0, k0) = (0, 2 * (x - 1) / (x + 1), 1). -/
noncomputable def lnCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let u := (x - 1) / (x + 1)
  (s.1 + s.2.1, s.2.1 * ((u * u) * (1 - (s.2.2 + 1 / 2)⁻¹)), s.2.2 + 1)

lemma lnCoupled3_state (x : ℝ) :
    ∀ m, iter3 (lnCoupled3Step x) m (0, 2 * ((x - 1) / (x + 1)), 1) =
      (2 * ∑ j ∈ Finset.range m, termArtanhN7 ((x - 1) / (x + 1)) j,
       2 * termArtanhN7 ((x - 1) / (x + 1)) m,
       (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termArtanhN7]
  | succ m ih =>
    simp only [iter3, ih, lnCoupled3Step, Finset.sum_range_succ, termArtanhN7, Nat.cast_succ, Prod.mk.injEq, and_true]
    exact ⟨by ring, by ring⟩

/-- Strict convergence of the direct ln(x) series / 3-variable coupled rational system
for all x > 0 (and divergence for x ≤ 0, x ≠ -1; at x = -1 the start t0 divides by zero). -/
theorem coupled3_ln_strict (x : ℝ) (hxne : x + 1 ≠ 0) :
    ((∃ L : ℝ, Tendsto (fun m => (iter3 (lnCoupled3Step x) m (0, 2 * ((x - 1) / (x + 1)), 1)).1)
        atTop (𝓝 L)) ↔ 0 < x) ∧
    (0 < x → Tendsto (fun m => (iter3 (lnCoupled3Step x) m (0, 2 * ((x - 1) / (x + 1)), 1)).1)
        atTop (𝓝 (Real.log x))) := by
  have hfn : (fun m => (iter3 (lnCoupled3Step x) m (0, 2 * ((x - 1) / (x + 1)), 1)).1) =
      (fun m => 2 * ∑ j ∈ Finset.range m, termArtanhN7 ((x - 1) / (x + 1)) j) := by
    funext m; rw [lnCoupled3_state]
  rw [hfn]
  constructor
  · constructor
    · rintro ⟨L, hL⟩
      have hdiv : Tendsto (fun m => ∑ j ∈ Finset.range m, termArtanhN7 ((x - 1) / (x + 1)) j) atTop (𝓝 (L / 2)) := by
        have := hL.const_mul (1 / 2 : ℝ)
        simpa [mul_assoc, div_eq_inv_mul] using this
      have hlt : |(x - 1) / (x + 1)| < 1 := (artanh_series_n7_strict _).1 ⟨L / 2, hdiv⟩
      exact (ln_via_artanh_strict x).1 ⟨hxne, hlt⟩
    · intro hx
      have hlt : |(x - 1) / (x + 1)| < 1 := ((ln_via_artanh_strict x).2 hx).2
      refine ⟨Real.log x, ?_⟩
      have h := (artanh_series_n7_tendsto ((x - 1) / (x + 1)) hlt).const_mul 2
      rwa [ln_via_artanh_value x hx] at h
  · intro hx
    have hlt : |(x - 1) / (x + 1)| < 1 := ((ln_via_artanh_strict x).2 hx).2
    have h := (artanh_series_n7_tendsto ((x - 1) / (x + 1)) hlt).const_mul 2
    rwa [ln_via_artanh_value x hx] at h


/-- The excluded point x = -1 of `coupled3_ln_strict`. Lean's real division is total
(`a / 0 = 0`), so the start t0 = 2 * ((x - 1) / (x + 1)) is 0 there rather than a refusal,
and every term of the series is 0. -/
lemma termArtanhN7_at_zero : ∀ j, termArtanhN7 0 j = 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp [termArtanhN7, ih]

theorem coupled3_ln_at_neg_one :
    ∀ m, iter3 (lnCoupled3Step (-1)) m (0, 2 * (((-1 : ℝ) - 1) / ((-1 : ℝ) + 1)), 1) =
      (0, 0, (m : ℝ) + 1) := by
  intro m
  rw [lnCoupled3_state]
  have h : ((-1 : ℝ) - 1) / ((-1 : ℝ) + 1) = 0 := by norm_num
  rw [h]
  simp [termArtanhN7_at_zero]

/-- At x = -1 the accumulator converges to 0. Since ln is not defined at -1, this is a
spurious value, which is why `coupled3_ln_strict` excludes x = -1. -/
theorem coupled3_ln_at_neg_one_tendsto :
    Tendsto (fun m => (iter3 (lnCoupled3Step (-1)) m (0, 2 * (((-1 : ℝ) - 1) / ((-1 : ℝ) + 1)), 1)).1)
      atTop (𝓝 0) := by
  have h : (fun m => (iter3 (lnCoupled3Step (-1)) m (0, 2 * (((-1 : ℝ) - 1) / ((-1 : ℝ) + 1)), 1)).1) =
      fun _ => (0 : ℝ) := by
    funext m; rw [coupled3_ln_at_neg_one]
  rw [h]
  exact tendsto_const_nhds

end RecheckStage5
