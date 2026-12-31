import OperatorMapStage6

/-!
# Stage 6c — General Orbit-Regime Obstruction Dichotomy for Arbitrary Coupled m = 2 Rational Maps

We consider an **arbitrary** autonomous coupled 2-variable rational map
  `(a', b') = (step1(x, a, b), step2(x, a, b))`
satisfying polynomial relations
  `step1(x, a, b) * Q1(x, a, b) = P1(x, a, b)`
  `step2(x, a, b) * Q2(x, a, b) = P2(x, a, b)`
of arbitrary degree in `(x, a, b)`, where both coordinates may depend on each other,
and `a_m(x) → F(x)` on a non-empty open interval `I = (u, v)`.

Writing `R1 = P1 - a * Q1` and `R2 = P2 - b * Q2` as polynomials in `b` over the bivariate
polynomial ring `A := Polynomial (Polynomial ℝ)` (in `(x, a)`), we prove three broad,
general obstructions organized by the asymptotic behavior of `b_m(x)`:

1. **Divergent `|b_m(x)| → ∞`** (`coupled2_divergent_leading_obstruction`,
   `coupled2_divergent_cannot_reach_exp`):
   Without ANY assumption on the form of `b'` (arbitrary coupled `b'`), if `|b_m(x)| → ∞`
   and `a_m(x) → F(x)` on `I`, then the leading `b`-coefficient of `R1` vanishes on `(x, F(x))`.
   Hence unless `P1_d = a * Q1_d` identically (i.e. `a' = a + O(1/b)`), `F` is algebraic on `I`
   and cannot be `Real.exp`.

2. **Convergent `(a_m(x), b_m(x)) → (F(x), L2(x))` with coprime fixed-point polynomials**
   (`coupled2_convergent_coprime_algebraic`, `coupled2_convergent_coprime_cannot_reach_exp`):
   If `R1` and `R2` are coprime in `(FractionRing A)[b]` (i.e. no shared 1-dimensional curve
   of fixed points), then Bézout elimination produces a nonzero `E ∈ A` with `evalBiv E x (F x) = 0`
   on `I`, so `F` is algebraic on `I` and cannot be `Real.exp`.

3. **Bounded / oscillatory / chaotic `b_m(x)` with `> R1.natDegree` distinct finite accumulation
   points** (`coupled2_many_accum_algebraic`, `coupled2_many_accum_cannot_reach_exp`):
   At every finite subsequential limit `b*` of `b_m(x)`, `R1(x, F(x), b*) = 0`. Thus if
   `{b_m(x)}` has strictly more than `R1.natDegree` distinct finite subsequential limits for each
   `x ∈ I`, every `b`-coefficient of `R1` vanishes on `(x, F(x))`; hence unless `R1 = 0`
   identically, `F` is algebraic on `I` and cannot be `Real.exp`.

Zero sorry, zero native_decide, standard Lean axioms only.
-/

namespace OperatorMapStage6c

open Filter Topology Real BigOperators Polynomial OperatorMapStage5 OperatorMapStage6

/-- The ring `A = ℝ[X][Y]` of bivariate polynomials in `(x, a)`. -/
abbrev BivPoly := Polynomial (Polynomial ℝ)

/-- The ring `A[b]` of trivariate polynomials in `(x, a, b)`, viewed as polynomials in `b`
with coefficients in `A = ℝ[X][Y]`. -/
abbrev TrivPoly := Polynomial BivPoly

/-- Ring homomorphism evaluating a bivariate polynomial `p ∈ ℝ[X][Y]` at `(x, a)`. -/
noncomputable def evalBivHom (x a : ℝ) : BivPoly →+* ℝ :=
  (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

lemma evalBivHom_apply (x a : ℝ) (p : BivPoly) : evalBivHom x a p = evalBiv p x a := by
  rfl

/-- Evaluation of a trivariate polynomial `R ∈ (ℝ[X][Y])[b]` at `(x, a, b)`. -/
noncomputable def evalTriv (R : TrivPoly) (x a b : ℝ) : ℝ :=
  (R.map (evalBivHom x a)).eval b

/-- Ring homomorphism version of `evalTriv` at fixed `(x, a, b)`. -/
noncomputable def evalTrivHom (x a b : ℝ) : TrivPoly →+* ℝ :=
  (Polynomial.evalRingHom b).comp (Polynomial.mapRingHom (evalBivHom x a))

lemma evalTrivHom_apply (x a b : ℝ) (R : TrivPoly) : evalTrivHom x a b R = evalTriv R x a b := by
  rfl

lemma evalTriv_eq_sum (R : TrivPoly) (d : ℕ) (hd : R.natDegree ≤ d) (x a b : ℝ) :
    evalTriv R x a b = ∑ i ∈ Finset.range (d + 1), evalBiv (R.coeff i) x a * b ^ i := by
  unfold evalTriv
  rw [Polynomial.eval_eq_sum_range' (n := d + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hd))]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.coeff_map, evalBivHom_apply]

lemma evalTriv_continuous (R : TrivPoly) (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => evalTriv R x p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => evalTriv R x p.1 p.2) =
      fun p => ∑ i ∈ Finset.range (R.natDegree + 1), evalBiv (R.coeff i) x p.1 * p.2 ^ i := by
    funext p; exact evalTriv_eq_sum R R.natDegree le_rfl x p.1 p.2
  rw [h]
  apply continuous_finsetSum
  intro i _
  have hc1 : Continuous (fun p : ℝ × ℝ => evalBiv (R.coeff i) x p.1) :=
    (((R.coeff i).map (Polynomial.evalRingHom x)).continuous).comp continuous_fst
  exact hc1.mul ((continuous_pow i).comp continuous_snd)

/-- Helper: `Real.exp` is not algebraic on any non-empty open interval `(u, v)`
(wrapping `OperatorMapStage5.complex_exp_transcendental_on_Ioo`). -/
lemma no_alg_exp (u v : ℝ) (huv : u < v) :
    ¬ ∃ R : BivPoly, R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (Real.exp x) = 0 := by
  rintro ⟨R, hRne, hRvan⟩
  have hLne : liftRtoC R ≠ 0 := by
    intro h0
    apply hRne
    ext i j
    have := congr_arg (fun p => (p.coeff i).coeff j) h0
    simpa [liftRtoC, Polynomial.coeff_map] using this
  refine complex_exp_transcendental_on_Ioo 1 one_ne_zero u v huv (liftRtoC R).natDegree
    (liftRtoC R) le_rfl hLne ?_
  intro x hx
  have h1 : Complex.exp (1 * (x : ℂ)) = ((Real.exp x : ℝ) : ℂ) := by
    rw [one_mul, Complex.ofReal_exp]
  rw [h1, evalBivC_liftRtoC, hRvan x hx, Complex.ofReal_zero]

-- ============================================================================
-- 1. Regime 1: Arbitrary Coupled Divergent Orbit |b_m(x)| → ∞
-- ============================================================================

/-- General Regime 1 Obstruction (arbitrary coupled `b'`):
For ANY autonomous 2-variable rational map `(a', b') = step(x, a, b)` where
`a' * Q1(x, a, b) = P1(x, a, b)` with `max(deg_b P1, deg_b Q1) ≤ d`, if on a set `I`
we have `a_m(x) → F(x)` and `|b_m(x)| → ∞`, then for every `x ∈ I`,
  `evalBiv (P1.coeff d - Polynomial.X * Q1.coeff d) x (F x) = 0`.
Hence unless `P1.coeff d = Polynomial.X * Q1.coeff d` identically (i.e. `a' = a + O(1/b)`),
`F` is algebraic on `I`. -/
theorem coupled2_divergent_leading_obstruction
    (d : ℕ) (P1 Q1 : TrivPoly) (hP1 : P1.natDegree ≤ d) (hQ1 : Q1.natDegree ≤ d)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (F : ℝ → ℝ)
    (I : Set ℝ)
    (hstep : ∀ x ∈ I, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (hconvA : ∀ x ∈ I, Tendsto (fun m => (iter2 (step x) m (s0 x)).1) atTop (𝓝 (F x)))
    (hdivB : ∀ x ∈ I, Tendsto (fun m => |(iter2 (step x) m (s0 x)).2|) atTop atTop) :
    ∀ x ∈ I, evalBiv (P1.coeff d - Polynomial.X * Q1.coeff d) x (F x) = 0 := by
  intro x hxI
  let a : ℕ → ℝ := fun m => (iter2 (step x) m (s0 x)).1
  let b : ℕ → ℝ := fun m => (iter2 (step x) m (s0 x)).2
  have ha_lim : Tendsto a atTop (𝓝 (F x)) := hconvA x hxI
  have ha_succ : Tendsto (fun m => a (m + 1)) atTop (𝓝 (F x)) :=
    (tendsto_add_atTop_iff_nat 1).2 ha_lim
  have hinv_b : Tendsto (fun m => (b m)⁻¹) atTop (𝓝 0) := by
    have habs : Tendsto (fun m => |(b m)⁻¹|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => |b m|⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hdivB x hxI)
      exact h1.congr fun m => (abs_inv (b m)).symm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hterm : ∀ (R : TrivPoly) (i : ℕ), i ∈ Finset.range (d + 1) →
      Tendsto (fun m => evalBiv (R.coeff i) x (a m) * ((b m)⁻¹) ^ (d - i))
        atTop (𝓝 (if i = d then evalBiv (R.coeff d) x (F x) else 0)) := by
    intro R i hi
    have hRlim : Tendsto (fun m => evalBiv (R.coeff i) x (a m)) atTop (𝓝 (evalBiv (R.coeff i) x (F x))) :=
      (((R.coeff i).map (Polynomial.evalRingHom x)).continuous.tendsto (F x)).comp ha_lim
    by_cases hid : i = d
    · subst hid; simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one]; exact hRlim
    · simp only [hid, ↓reduceIte]
      have hpos : 0 < d - i := Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid)
      have hpow0 : Tendsto (fun m => ((b m)⁻¹) ^ (d - i)) atTop (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using hinv_b.pow (d - i)
      simpa using hRlim.mul hpow0
  have hsum_lim : ∀ (R : TrivPoly),
      Tendsto (fun m => ∑ i ∈ Finset.range (d + 1), evalBiv (R.coeff i) x (a m) * ((b m)⁻¹) ^ (d - i))
        atTop (𝓝 (evalBiv (R.coeff d) x (F x))) := by
    intro R
    have h := tendsto_finsetSum (Finset.range (d + 1)) (fun i hi => hterm R i hi)
    convert h using 2
    rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  -- Eventually |b m| > 0 so b m ≠ 0:
  have hb_ne : ∀ᶠ m in atTop, b m ≠ 0 := by
    have h1 := (hdivB x hxI).eventually (eventually_gt_atTop (0 : ℝ))
    exact h1.mono fun m hm => abs_pos.mp hm
  have heq_ev : (fun m => a (m + 1) * ∑ i ∈ Finset.range (d + 1),
        evalBiv (Q1.coeff i) x (a m) * ((b m)⁻¹) ^ (d - i)) =ᶠ[atTop]
      (fun m => ∑ i ∈ Finset.range (d + 1), evalBiv (P1.coeff i) x (a m) * ((b m)⁻¹) ^ (d - i)) := by
    refine hb_ne.mono fun m hbm => ?_
    have hrel : a (m + 1) * evalTriv Q1 x (a m) (b m) = evalTriv P1 x (a m) (b m) := by
      simpa [a, b, iter2] using hstep x hxI m
    rw [evalTriv_eq_sum Q1 d hQ1, evalTriv_eq_sum P1 d hP1] at hrel
    have hdiv : ∀ (R : TrivPoly),
        (∑ i ∈ Finset.range (d + 1), evalBiv (R.coeff i) x (a m) * (b m) ^ i) / (b m) ^ d =
        ∑ i ∈ Finset.range (d + 1), evalBiv (R.coeff i) x (a m) * ((b m)⁻¹) ^ (d - i) := by
      intro R
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsp : (b m) ^ d = (b m) ^ i * (b m) ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
      rw [hsp, inv_pow]
      have hpi : (b m) ^ i ≠ 0 := pow_ne_zero _ hbm
      have hpd : (b m) ^ (d - i) ≠ 0 := pow_ne_zero _ hbm
      field_simp [hpi, hpd]
    have hrel_div := congr_arg (fun t => t / (b m) ^ d) hrel
    rw [mul_div_assoc, hdiv Q1, hdiv P1] at hrel_div
    exact hrel_div
  have hlim_eq := tendsto_nhds_unique ((ha_succ.mul (hsum_lim Q1)).congr' heq_ev) (hsum_lim P1)
  simp only [evalBiv_sub, evalBiv_mul, evalBiv_X]
  linarith

/-- Corollary: Under Regime 1 (arbitrary coupled `|b_m(x)| → ∞`), if `P1.coeff d ≠ X * Q1.coeff d`,
the map cannot reach `Real.exp` on any non-empty open interval `(u, v)`. -/
theorem coupled2_divergent_cannot_reach_exp
    (d : ℕ) (P1 Q1 : TrivPoly) (hP1 : P1.natDegree ≤ d) (hQ1 : Q1.natDegree ≤ d)
    (hne : P1.coeff d - Polynomial.X * Q1.coeff d ≠ 0)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (u v : ℝ)
    (hstep : ∀ x ∈ Set.Ioo u v, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (huv : u < v)
    (hconvA : ∀ x ∈ Set.Ioo u v, Tendsto (fun m => (iter2 (step x) m (s0 x)).1) atTop (𝓝 (Real.exp x)))
    (hdivB : ∀ x ∈ Set.Ioo u v, Tendsto (fun m => |(iter2 (step x) m (s0 x)).2|) atTop atTop) :
    False :=
  no_alg_exp u v huv ⟨P1.coeff d - Polynomial.X * Q1.coeff d, hne,
    coupled2_divergent_leading_obstruction d P1 Q1 hP1 hQ1 step s0 Real.exp (Set.Ioo u v) hstep hconvA hdivB⟩

-- ============================================================================
-- 2. Regime 2: Convergent Orbit with Coprime Fixed-Point Polynomials (Bézout)
-- ============================================================================

/-- Clearing denominators in `(FractionRing A)[b]`: if `R1, R2 : Polynomial A` are coprime
over `FractionRing A` (no shared curve of fixed points), there exist `U0, V0 : Polynomial A`
and a nonzero `E : A` such that `U0 * R1 + V0 * R2 = Polynomial.C E`. -/
lemma coprime_fractionRing_elim (R1 R2 : TrivPoly)
    (hcop : IsCoprime (R1.map (algebraMap BivPoly (FractionRing BivPoly)))
                      (R2.map (algebraMap BivPoly (FractionRing BivPoly)))) :
    ∃ (E : BivPoly) (U0 V0 : TrivPoly), E ≠ 0 ∧ U0 * R1 + V0 * R2 = Polynomial.C E := by
  let ι := algebraMap BivPoly (FractionRing BivPoly)
  rcases hcop with ⟨U, V, hUV⟩
  -- For each coefficient of U and V, clear denominators using IsLocalization.exists_integer_multiple!
  have hclear : ∀ (W : Polynomial (FractionRing BivPoly)),
      ∃ (d : nonZeroDivisors BivPoly) (W0 : TrivPoly),
        W0.map ι = Polynomial.C (ι d.1) * W := by
    intro W
    -- Clear denominators for each coefficient in W.support:
    have hcoeff : ∀ i ∈ W.support, ∃ (di : nonZeroDivisors BivPoly) (ci : BivPoly),
        ι ci = ι di.1 * W.coeff i := by
      intro i _
      obtain ⟨⟨ci, di⟩, hci⟩ := IsLocalization.surj (nonZeroDivisors BivPoly) (W.coeff i)
      refine ⟨di, ci, ?_⟩
      simpa [mul_comm] using hci.symm
    choose ds cs hcs using fun i : W.support => hcoeff i.1 i.2
    let dProd : nonZeroDivisors BivPoly := ∏ i : W.support, ds i
    let W0 : TrivPoly := ∑ i : W.support,
      Polynomial.monomial i.1 (cs i * (∏ j ∈ Finset.univ.erase i, (ds j).1))
    refine ⟨dProd, W0, ?_⟩
    ext k
    simp only [W0, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ W.support
    · let ik : W.support := ⟨k, hk⟩
      rw [Finset.sum_eq_single ik]
      · simp only [ik, ↓reduceIte, map_mul]
        rw [hcs ik]
        have hprod : (dProd : BivPoly) = (ds ik).1 * ∏ j ∈ Finset.univ.erase ik, (ds j).1 := by
          have h1 : dProd = ds ik * ∏ j ∈ Finset.univ.erase ik, ds j :=
            (Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ ik)).symm
          rw [h1, Submonoid.coe_mul, Submonoid.coe_finsetProd]
        rw [hprod, map_mul]
        ring
      · intro j _ hjk
        have hne : j.1 ≠ k := fun h => hjk (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ ik) h
    · have hw0 : W.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [hw0, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.1 ≠ k := fun h => hk (h ▸ j.2)
      simp [hne]
  obtain ⟨dU, U1, hU1⟩ := hclear U
  obtain ⟨dV, V1, hV1⟩ := hclear V
  let E : BivPoly := dU.1 * dV.1
  have hEne : E ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero dU.2) (nonZeroDivisors.ne_zero dV.2)
  let U0 : TrivPoly := Polynomial.C dV.1 * U1
  let V0 : TrivPoly := Polynomial.C dU.1 * V1
  refine ⟨E, U0, V0, hEne, ?_⟩
  have hinj : Function.Injective (Polynomial.map ι) :=
    Polynomial.map_injective ι (IsFractionRing.injective BivPoly (FractionRing BivPoly))
  apply hinj
  simp only [U0, V0, E, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU1, hV1]
  have h1 : Polynomial.C (ι dV.1) * (Polynomial.C (ι dU.1) * U) * R1.map ι +
      Polynomial.C (ι dU.1) * (Polynomial.C (ι dV.1) * V) * R2.map ι =
      Polynomial.C (ι dU.1 * ι dV.1) * (U * R1.map ι + V * R2.map ι) := by
    rw [map_mul]; ring
  rw [h1, hUV, mul_one, ← map_mul]

/-- General Regime 2 Obstruction (convergent orbit, coprime fixed-point system):
For ANY autonomous 2-variable rational map `(a', b') = step(x, a, b)` with
`a' * Q1 = P1` and `b' * Q2 = P2`, let `R1 = P1 - a * Q1` and `R2 = P2 - b * Q2` in `(ℝ[X][Y])[b]`.
If `R1` and `R2` are coprime over `FractionRing (ℝ[X][Y])` (no shared curve of fixed points)
and `(a_m(x), b_m(x)) → (F(x), L2(x))` on `I`, then `F` is **algebraic** on `I`. -/
theorem coupled2_convergent_coprime_algebraic
    (P1 Q1 P2 Q2 : TrivPoly)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (I : Set ℝ)
    (hstep : ∀ x ∈ I, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 ∧
      (step x (iter2 (step x) m (s0 x))).2 *
          evalTriv Q2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (hcop : IsCoprime
      ((P1 - Polynomial.C Polynomial.X * Q1).map (algebraMap BivPoly (FractionRing BivPoly)))
      ((P2 - Polynomial.X * Q2).map (algebraMap BivPoly (FractionRing BivPoly))))
    (F L2 : ℝ → ℝ)
    (hconv : ∀ x ∈ I, Tendsto (fun m => iter2 (step x) m (s0 x)) atTop (𝓝 (F x, L2 x))) :
    ∃ E : BivPoly, E ≠ 0 ∧ ∀ x ∈ I, evalBiv E x (F x) = 0 := by
  let R1 : TrivPoly := P1 - Polynomial.C Polynomial.X * Q1
  let R2 : TrivPoly := P2 - Polynomial.X * Q2
  obtain ⟨E, U0, V0, hEne, hbez⟩ := coprime_fractionRing_elim R1 R2 hcop
  refine ⟨E, hEne, fun x hxI => ?_⟩
  have hfp := coupled2_convergent_fixed_point
    (fun x a b => evalTriv P1 x a b) (fun x a b => evalTriv Q1 x a b)
    (fun x a b => evalTriv P2 x a b) (fun x a b => evalTriv Q2 x a b)
    (evalTriv_continuous P1) (evalTriv_continuous Q1)
    (evalTriv_continuous P2) (evalTriv_continuous Q2)
    step s0 F L2 x (fun m => hstep x hxI m) (hconv x hxI)
  have hR1 : evalTrivHom x (F x) (L2 x) R1 = 0 := by
    dsimp [R1]
    rw [evalTrivHom_apply, evalTriv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, evalBivHom_apply, evalBiv_X]
    change evalTriv P1 x (F x) (L2 x) - F x * evalTriv Q1 x (F x) (L2 x) = 0
    linarith [hfp.1]
  have hR2 : evalTrivHom x (F x) (L2 x) R2 = 0 := by
    dsimp [R2]
    rw [evalTrivHom_apply, evalTriv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.map_X, Polynomial.eval_X]
    change evalTriv P2 x (F x) (L2 x) - L2 x * evalTriv Q2 x (F x) (L2 x) = 0
    linarith [hfp.2]
  have hev := congr_arg (evalTrivHom x (F x) (L2 x)) hbez
  simp only [map_add, map_mul, hR1, hR2, mul_zero, add_zero] at hev
  have hCE : evalTrivHom x (F x) (L2 x) (Polynomial.C E) = evalBiv E x (F x) := by
    simp [evalTrivHom_apply, evalTriv, evalBivHom_apply]
  rw [hCE] at hev
  exact hev.symm

/-- Corollary: Under Regime 2 (convergent orbit with coprime fixed-point polynomials),
the map cannot reach `Real.exp` on any non-empty open interval `(u, v)`. -/
theorem coupled2_convergent_coprime_cannot_reach_exp
    (P1 Q1 P2 Q2 : TrivPoly)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (L2 : ℝ → ℝ)
    (u v : ℝ)
    (hstep : ∀ x ∈ Set.Ioo u v, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 ∧
      (step x (iter2 (step x) m (s0 x))).2 *
          evalTriv Q2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P2 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (hcop : IsCoprime
      ((P1 - Polynomial.C Polynomial.X * Q1).map (algebraMap BivPoly (FractionRing BivPoly)))
      ((P2 - Polynomial.X * Q2).map (algebraMap BivPoly (FractionRing BivPoly))))
    (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, Tendsto (fun m => iter2 (step x) m (s0 x)) atTop (𝓝 (Real.exp x, L2 x))) :
    False :=
  no_alg_exp u v huv (coupled2_convergent_coprime_algebraic P1 Q1 P2 Q2 step s0 (Set.Ioo u v) hstep hcop Real.exp L2
    hconv)

-- ============================================================================
-- 3. Regime 3: Oscillatory / Chaotic b_m(x) with > deg_b(R1) Finite Accumulation Points
-- ============================================================================

/-- General Regime 3 Obstruction (many finite accumulation points of `b_m(x)`):
For ANY autonomous 2-variable rational map `(a', b') = step(x, a, b)` with
`a' * Q1 = P1`, let `R1 = P1 - a * Q1 ∈ (ℝ[X][Y])[b]`.
If `R1 ≠ 0` (i.e. `a'` is not identically `a`), `a_m(x) → F(x)` on `I`, and for every `x ∈ I`
the sequence `b_m(x)` has strictly more than `R1.natDegree` distinct finite subsequential limits,
then `F` is **algebraic** on `I`. -/
theorem coupled2_many_accum_algebraic
    (P1 Q1 : TrivPoly)
    (hR1_ne : P1 - Polynomial.C Polynomial.X * Q1 ≠ 0)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (F : ℝ → ℝ)
    (I : Set ℝ)
    (hstep : ∀ x ∈ I, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (hconvA : ∀ x ∈ I, Tendsto (fun m => (iter2 (step x) m (s0 x)).1) atTop (𝓝 (F x)))
    (haccum : ∀ x ∈ I, ∃ S : Finset ℝ,
      (P1 - Polynomial.C Polynomial.X * Q1).natDegree < S.card ∧
      ∀ bstar ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => (iter2 (step x) (φ k) (s0 x)).2) atTop (𝓝 bstar)) :
    ∃ E : BivPoly, E ≠ 0 ∧ ∀ x ∈ I, evalBiv E x (F x) = 0 := by
  let R1 : TrivPoly := P1 - Polynomial.C Polynomial.X * Q1
  -- Pick some index i0 where R1.coeff i0 ≠ 0:
  have hex : ∃ i0 : ℕ, R1.coeff i0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hR1_ne
    exact Polynomial.ext fun i => by simpa [R1] using h i
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨R1.coeff i0, hi0, fun x hxI => ?_⟩
  obtain ⟨S, hScard, hS⟩ := haccum x hxI
  let p : Polynomial ℝ := R1.map (evalBivHom x (F x))
  have hproot : ∀ bstar ∈ S, p.eval bstar = 0 := by
    intro bstar hbstar
    obtain ⟨φ, hφ_mono, hφ_b⟩ := hS bstar hbstar
    have hφ_a : Tendsto (fun k => (iter2 (step x) (φ k) (s0 x)).1) atTop (𝓝 (F x)) :=
      (hconvA x hxI).comp hφ_mono.tendsto_atTop
    have hφ_a1 : Tendsto (fun k => (iter2 (step x) (φ k + 1) (s0 x)).1) atTop (𝓝 (F x)) :=
      ((tendsto_add_atTop_iff_nat 1).2 (hconvA x hxI)).comp hφ_mono.tendsto_atTop
    have hpair : Tendsto (fun k => iter2 (step x) (φ k) (s0 x)) atTop (𝓝 (F x, bstar)) :=
      hφ_a.prodMk_nhds hφ_b
    have hQ : Tendsto (fun k => evalTriv Q1 x (iter2 (step x) (φ k) (s0 x)).1 (iter2 (step x) (φ k) (s0 x)).2)
        atTop (𝓝 (evalTriv Q1 x (F x) bstar)) :=
      ((evalTriv_continuous Q1 x).tendsto _).comp hpair
    have hP : Tendsto (fun k => evalTriv P1 x (iter2 (step x) (φ k) (s0 x)).1 (iter2 (step x) (φ k) (s0 x)).2)
        atTop (𝓝 (evalTriv P1 x (F x) bstar)) :=
      ((evalTriv_continuous P1 x).tendsto _).comp hpair
    have heq_k : ∀ k, (iter2 (step x) (φ k + 1) (s0 x)).1 *
        evalTriv Q1 x (iter2 (step x) (φ k) (s0 x)).1 (iter2 (step x) (φ k) (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) (φ k) (s0 x)).1 (iter2 (step x) (φ k) (s0 x)).2 := by
      intro k
      simpa [iter2] using (hstep x hxI (φ k))
    have hlim := tendsto_nhds_unique ((hφ_a1.mul hQ).congr heq_k) hP
    have hp_eq : p.eval bstar = evalTriv P1 x (F x) bstar - F x * evalTriv Q1 x (F x) bstar := by
      dsimp [p]
      have h1 : (R1.map (evalBivHom x (F x))).eval bstar = evalTrivHom x (F x) bstar R1 := rfl
      rw [h1]
      dsimp [R1]
      rw [evalTrivHom_apply, evalTriv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, evalBivHom_apply, evalBiv_X]
      rfl
    rw [hp_eq]; linarith
  have hp_zero : p = 0 := by
    by_contra hpne
    have hsub : S ⊆ p.roots.toFinset := by
      intro bstar hbstar
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
      exact hproot bstar hbstar
    have hcard : S.card ≤ p.natDegree := by
      calc S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    have hdeg : p.natDegree ≤ (P1 - Polynomial.C Polynomial.X * Q1).natDegree := Polynomial.natDegree_map_le
    omega
  have hc0 := congr_arg (fun q => q.coeff i0) hp_zero
  simpa [p, Polynomial.coeff_map, evalBivHom_apply] using hc0

/-- Corollary: Under Regime 3 (oscillatory/chaotic `b_m(x)` with `> R1.natDegree` distinct finite
subsequential limits), no non-trivial map (`R1 ≠ 0`) can reach `Real.exp` on `(u, v)`. -/
theorem coupled2_many_accum_cannot_reach_exp
    (P1 Q1 : TrivPoly)
    (hR1_ne : P1 - Polynomial.C Polynomial.X * Q1 ≠ 0)
    (step : ℝ → ℝ × ℝ → ℝ × ℝ)
    (s0 : ℝ → ℝ × ℝ)
    (u v : ℝ)
    (hstep : ∀ x ∈ Set.Ioo u v, ∀ m : ℕ,
      (step x (iter2 (step x) m (s0 x))).1 *
          evalTriv Q1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2 =
        evalTriv P1 x (iter2 (step x) m (s0 x)).1 (iter2 (step x) m (s0 x)).2)
    (huv : u < v)
    (hconvA : ∀ x ∈ Set.Ioo u v, Tendsto (fun m => (iter2 (step x) m (s0 x)).1) atTop (𝓝 (Real.exp x)))
    (haccum : ∀ x ∈ Set.Ioo u v, ∃ S : Finset ℝ,
      (P1 - Polynomial.C Polynomial.X * Q1).natDegree < S.card ∧
      ∀ bstar ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => (iter2 (step x) (φ k) (s0 x)).2) atTop (𝓝 bstar)) :
    False :=
  no_alg_exp u v huv (coupled2_many_accum_algebraic P1 Q1 hR1_ne step s0 Real.exp (Set.Ioo u v) hstep
    hconvA haccum)


-- ============================================================================
-- Sanity example: a map with a real pole satisfies the orbit-restricted hypothesis
-- ============================================================================

/-- The map `(a, b) ↦ (1 / b, b + 1)`, which has a pole at `b = 0`. -/
noncomputable def poleStep (_x : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (1 / s.2, s.2 + 1)

lemma poleStep_orbit (x : ℝ) (m : ℕ) :
    iter2 (poleStep x) m (0, 1) = (if m = 0 then 0 else 1 / (m : ℝ), (m : ℝ) + 1) := by
  induction m with
  | zero => simp [iter2]
  | succ m ih =>
    simp only [iter2, ih, poleStep]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ]

/-- Along the orbit starting at `(0, 1)`, `b_m = m + 1 ≠ 0`, so `a' * b = 1` holds at every
iterate, even though the map has a pole at `b = 0`. -/
theorem pole_example_satisfies_orbit_hypothesis (x : ℝ) :
    ∀ m : ℕ,
      (poleStep x (iter2 (poleStep x) m (0, 1))).1 * (iter2 (poleStep x) m (0, 1)).2 = 1 := by
  intro m
  rw [poleStep_orbit]
  simp only [poleStep]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The same map fails the former global hypothesis `∀ x a b, step * Q = P`:
at `b = 0`, Lean's division gives `1 / 0 = 0`, so `0 * 0 = 1` is false. -/
theorem pole_example_fails_global_hypothesis :
    ¬ ∀ x a b : ℝ, (poleStep x (a, b)).1 * b = 1 := by
  intro h
  have := h 0 0 0
  simp [poleStep] at this

end OperatorMapStage6c
