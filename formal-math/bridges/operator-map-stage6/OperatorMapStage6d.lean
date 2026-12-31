import Mathlib
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import OperatorMapStage6
import OperatorMapStage6c

/-!
# Stage 6d: Settling Arbitrary Counter-Driven Additive Systems & Skew-Product Obstructions

Main theorems proved in this file (all with orbit-only pole hypotheses, zero `sorry`,
standard axioms only):
1. `coupled2_additive_arbitrary_rat_cannot_reach_exp`:
   For ANY bivariate rational update `a' = a + P(x, b) / Q(x, b)`, `b' = b + 1`
   with `P, Q ∈ ℝ[x][b]` (`Q ≠ 0`), ANY rational start `a0(x) = N0(x) / D0(x)` (`D0 ≠ 0`),
   and ANY non-empty open interval `(u, v)`, if `D0(x) ≠ 0` and `Q(x, k + 1) ≠ 0` along every
   orbit `k : ℕ` for `x ∈ (u, v)`, then `a_m(x)` CANNOT converge to `exp(x)` on `(u, v)`.
   This completely settles the arbitrary-rational counter-driven additive class (Lead 2, Class A),
   including arbitrary telescoping / pole-cancellation combinations.
2. `skew_indep_attracting_const`:
   For any skew product whose limit `L(b)` is invariant under `h` (`L(h(b)) = L(b)`) on an
   invariant set `J` in the attracting basin of a fixed point `b*` where `L` is continuous,
   `L` is constant on `J` (so cannot be `exp`).
-/

namespace OperatorMapStage6d

open Filter Topology
open OperatorMapStage6c (no_alg_exp)
open OperatorMapStage6 (iter2)

/-- Bivariate real polynomials `ℝ[x][b]`: outer variable is `b`, inner variable is `x`. -/
abbrev BivPoly := Polynomial (Polynomial ℝ)

/-- Evaluate `P ∈ ℝ[x][b]` at inner variable `x : ℝ` and outer variable `b : ℝ`. -/
noncomputable def evalBiv (P : BivPoly) (x b : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom x)).eval b

/-- Lift a real polynomial `p : ℝ[X]` to `ℂ[X]`. -/
noncomputable def liftPoly (p : Polynomial ℝ) : Polynomial ℂ :=
  p.map (algebraMap ℝ ℂ)

lemma liftPoly_eval_real (p : Polynomial ℝ) (x : ℝ) :
    (liftPoly p).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  unfold liftPoly
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast
  rfl

/-- Complex evaluation of `P ∈ ℝ[x][b]` at inner variable `z : ℂ` and outer variable `k : ℂ`. -/
noncomputable def evalC (P : BivPoly) (z k : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (liftPoly (P.coeff i)).eval z * k ^ i

lemma evalC_real (P : BivPoly) (x k : ℝ) :
    evalC P (x : ℂ) (k : ℂ) = ((evalBiv P x k : ℝ) : ℂ) := by
  unfold evalC evalBiv
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, liftPoly_eval_real]

lemma evalC_as_poly_z (P : BivPoly) (k : ℂ) :
    let q : Polynomial ℂ := ∑ i ∈ Finset.range (P.natDegree + 1), liftPoly (P.coeff i) * Polynomial.C (k ^ i)
    ∀ z : ℂ, evalC P z k = q.eval z := by
  intro q z
  dsimp [q, evalC]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.eval_mul, Polynomial.eval_C]

lemma poly_differentiable (q : Polynomial ℂ) : Differentiable ℂ (fun z => q.eval z) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    have h : (fun z => (p + r).eval z) = fun z => p.eval z + r.eval z := by
      funext z; exact Polynomial.eval_add
    rw [h]; exact hp.add hr
  | monomial n a =>
    have h : (fun z => (Polynomial.monomial n a).eval z) = fun z => a * z ^ n := by
      funext z; exact Polynomial.eval_monomial
    rw [h]; exact (differentiable_id.pow n).const_mul a

lemma evalC_differentiable (P : BivPoly) (k : ℂ) : Differentiable ℂ (fun z => evalC P z k) := by
  let q : Polynomial ℂ := ∑ i ∈ Finset.range (P.natDegree + 1), liftPoly (P.coeff i) * Polynomial.C (k ^ i)
  have h : (fun z => evalC P z k) = fun z => q.eval z := funext (evalC_as_poly_z P k)
  rw [h]
  exact poly_differentiable q

lemma summable_one_div_sq_shift (K : ℕ) :
    Summable (fun j : ℕ => (1 : ℝ) / (((K + j : ℕ) : ℝ) + 1) ^ 2) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div]
  have hinj : Function.Injective (fun j : ℕ => K + j + 1) := fun a b h => by dsimp only at h; omega
  refine (h0.comp_injective hinj).congr fun j => ?_
  dsimp only [Function.comp_apply]
  rw [Nat.cast_add, Nat.cast_one]

-- ============================================================================
-- Helper 1: Complement of a countable set in ℂ is preconnected
-- ============================================================================

lemma isPreconnected_compl_countable (S : Set ℂ) (hS : S.Countable) : IsPreconnected Sᶜ := by
  suffices hpc : ∀ z1 ∈ Sᶜ, ∀ z2 ∈ Sᶜ, JoinedIn Sᶜ z1 z2 by
    by_cases hne : Sᶜ.Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      exact (IsPathConnected.isConnected ⟨z0, hz0, fun z hz => hpc z0 hz0 z hz⟩).isPreconnected
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isPreconnected_empty
  intro z1 hz1 z2 hz2
  by_cases h12 : z1 = z2
  · subst h12; exact JoinedIn.refl hz1
  let d : ℂ := z2 - z1
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  let w : ℝ → ℂ := fun t => (z1 + z2) / 2 + (t : ℂ) * Complex.I * d
  have hseg1 : ∀ s ∈ S, Set.Subsingleton {t : ℝ | s ∈ segment ℝ z1 (w t)} := by
    intro s hs t1 ht1 t2 ht2
    rcases ht1 with ⟨a1, b1, ha1, hb1, hab1, h1⟩
    rcases ht2 with ⟨a2, b2, ha2, hb2, hab2, h2⟩
    have hb1_pos : b1 ≠ 0 := by
      intro hb0
      have ha1_1 : a1 = 1 := by linarith
      rw [hb0, ha1_1, zero_smul, one_smul, add_zero] at h1
      exact hz1 (h1 ▸ hs)
    have hb2_pos : b2 ≠ 0 := by
      intro hb0
      have ha2_1 : a2 = 1 := by linarith
      rw [hb0, ha2_1, zero_smul, one_smul, add_zero] at h2
      exact hz1 (h2 ▸ hs)
    have hw : ∀ t : ℝ, w t - z1 = ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * d := by
      intro t; dsimp [w, d]; ring
    have heq : (b1 : ℂ) * (((1 / 2 : ℂ) + (t1 : ℂ) * Complex.I) * d) =
               (b2 : ℂ) * (((1 / 2 : ℂ) + (t2 : ℂ) * Complex.I) * d) := by
      have hs1 : s - z1 = (b1 : ℂ) * (w t1 - z1) := by
        have ha1' : (a1 : ℂ) = 1 - (b1 : ℂ) := by exact_mod_cast (show a1 = 1 - b1 by linarith)
        rw [← h1]; simp only [Complex.real_smul, ha1']; ring
      have hs2 : s - z1 = (b2 : ℂ) * (w t2 - z1) := by
        have ha2' : (a2 : ℂ) = 1 - (b2 : ℂ) := by exact_mod_cast (show a2 = 1 - b2 by linarith)
        rw [← h2]; simp only [Complex.real_smul, ha2']; ring
      rw [← hw t1, ← hw t2, ← hs1, ← hs2]
    have hcancel : (b1 : ℂ) * ((1 / 2 : ℂ) + (t1 : ℂ) * Complex.I) =
                   (b2 : ℂ) * ((1 / 2 : ℂ) + (t2 : ℂ) * Complex.I) :=
      mul_right_cancel₀ hd (by linear_combination heq)
    have hre := congr_arg Complex.re hcancel
    have him := congr_arg Complex.im hcancel
    simp at hre him
    have hb_eq : b1 = b2 := by linarith
    rw [hb_eq] at him
    exact mul_left_cancel₀ hb2_pos him
  have hseg2 : ∀ s ∈ S, Set.Subsingleton {t : ℝ | s ∈ segment ℝ (w t) z2} := by
    intro s hs t1 ht1 t2 ht2
    rcases ht1 with ⟨a1, b1, ha1, hb1, hab1, h1⟩
    rcases ht2 with ⟨a2, b2, ha2, hb2, hab2, h2⟩
    have ha1_pos : a1 ≠ 0 := by
      intro ha0
      have hb1_1 : b1 = 1 := by linarith
      rw [ha0, hb1_1, zero_smul, one_smul, zero_add] at h1
      exact hz2 (h1 ▸ hs)
    have ha2_pos : a2 ≠ 0 := by
      intro ha0
      have hb2_1 : b2 = 1 := by linarith
      rw [ha0, hb2_1, zero_smul, one_smul, zero_add] at h2
      exact hz2 (h2 ▸ hs)
    have hw : ∀ t : ℝ, w t - z2 = (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) * d := by
      intro t; dsimp [w, d]; ring
    have heq : (a1 : ℂ) * ((-(1 / 2 : ℂ) + (t1 : ℂ) * Complex.I) * d) =
               (a2 : ℂ) * ((-(1 / 2 : ℂ) + (t2 : ℂ) * Complex.I) * d) := by
      have hs1 : s - z2 = (a1 : ℂ) * (w t1 - z2) := by
        have hb1' : (b1 : ℂ) = 1 - (a1 : ℂ) := by exact_mod_cast (show b1 = 1 - a1 by linarith)
        rw [← h1]; simp only [Complex.real_smul, hb1']; ring
      have hs2 : s - z2 = (a2 : ℂ) * (w t2 - z2) := by
        have hb2' : (b2 : ℂ) = 1 - (a2 : ℂ) := by exact_mod_cast (show b2 = 1 - a2 by linarith)
        rw [← h2]; simp only [Complex.real_smul, hb2']; ring
      rw [← hw t1, ← hw t2, ← hs1, ← hs2]
    have hcancel : (a1 : ℂ) * (-(1 / 2 : ℂ) + (t1 : ℂ) * Complex.I) =
                   (a2 : ℂ) * (-(1 / 2 : ℂ) + (t2 : ℂ) * Complex.I) :=
      mul_right_cancel₀ hd (by linear_combination heq)
    have hre := congr_arg Complex.re hcancel
    have him := congr_arg Complex.im hcancel
    simp at hre him
    have ha_eq : a1 = a2 := by linarith
    rw [ha_eq] at him
    exact mul_left_cancel₀ ha2_pos him
  let bad : Set ℝ := (⋃ s ∈ S, {t : ℝ | s ∈ segment ℝ z1 (w t)}) ∪
                     (⋃ s ∈ S, {t : ℝ | s ∈ segment ℝ (w t) z2})
  have hbad : bad.Countable :=
    (hS.biUnion fun s hs => (hseg1 s hs).countable).union
      (hS.biUnion fun s hs => (hseg2 s hs).countable)
  have hex : ∃ t : ℝ, t ∉ bad := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hbad.mono fun t _ => h t)
  obtain ⟨t, ht⟩ := hex
  have hsub1 : segment ℝ z1 (w t) ⊆ Sᶜ := fun s hs hS_mem =>
    ht (Or.inl (Set.mem_biUnion hS_mem hs))
  have hsub2 : segment ℝ (w t) z2 ⊆ Sᶜ := fun s hs hS_mem =>
    ht (Or.inr (Set.mem_biUnion hS_mem hs))
  have hj1 : JoinedIn Sᶜ z1 (w t) :=
    ((convex_segment z1 (w t)).isPathConnected ⟨z1, left_mem_segment _ _ _⟩).joinedIn
      z1 (left_mem_segment _ _ _) (w t) (right_mem_segment _ _ _) |>.mono hsub1
  have hj2 : JoinedIn Sᶜ (w t) z2 :=
    ((convex_segment (w t) z2).isPathConnected ⟨w t, left_mem_segment _ _ _⟩).joinedIn
      (w t) (left_mem_segment _ _ _) z2 (right_mem_segment _ _ _) |>.mono hsub2
  exact hj1.trans hj2

-- ============================================================================
-- Helper 2: Elementary Pigeonhole on [R, R + 1] avoiding N complex roots
-- ============================================================================

lemma exists_avoiding_roots_on_unit_interval (R : ℝ) (roots : Finset ℂ) :
    ∃ x ∈ Set.Icc R (R + 1), ∀ r ∈ roots, 1 / (4 * ((roots.card : ℝ) + 1)) ≤ ‖(x : ℂ) - r‖ := by
  let N : ℕ := roots.card
  let M : ℕ := 2 * N + 2
  let δ : ℝ := 1 / (4 * ((N : ℝ) + 1))
  let pts : Fin M → ℝ := fun i => R + (i.1 : ℝ) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep : ∀ i j : Fin M, i ≠ j → 2 * δ ≤ |pts i - pts j| := by
    intro i j hij
    have hne : (i.1 : ℝ) ≠ (j.1 : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hij
    have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdiff : |pts i - pts j| = |(i.1 : ℝ) - (j.1 : ℝ)| / (M : ℝ) := by
      dsimp [pts]
      rw [show R + (i.1 : ℝ) / (M : ℝ) - (R + (j.1 : ℝ) / (M : ℝ)) = ((i.1 : ℝ) - (j.1 : ℝ)) / (M : ℝ) by ring,
        abs_div, abs_of_pos hM_pos]
    rw [hdiff]
    have hM_eq : (M : ℝ) = 2 * ((N : ℝ) + 1) := by dsimp [M]; push_cast; ring
    have h2δ : 2 * δ = 1 / (M : ℝ) := by
      dsimp [δ]; rw [hM_eq]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']; ring
    rw [h2δ]
    exact div_le_div_of_nonneg_right hge1 hM_pos.le
  let hit : ℂ → Finset (Fin M) := fun r => Finset.univ.filter fun i => ‖(pts i : ℂ) - r‖ < δ
  have hhit_card : ∀ r : ℂ, (hit r).card ≤ 1 := by
    intro r
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have hi' : ‖(pts i : ℂ) - r‖ < δ := (Finset.mem_filter.mp hi).2
    have hj' : ‖(pts j : ℂ) - r‖ < δ := (Finset.mem_filter.mp hj).2
    have hdist : ‖(pts i : ℂ) - (pts j : ℂ)‖ < 2 * δ := by
      calc ‖(pts i : ℂ) - (pts j : ℂ)‖
          = ‖((pts i : ℂ) - r) - ((pts j : ℂ) - r)‖ := by ring_nf
        _ ≤ ‖(pts i : ℂ) - r‖ + ‖(pts j : ℂ) - r‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hi' hj'
        _ = 2 * δ := by ring
    have hreal : ‖(pts i : ℂ) - (pts j : ℂ)‖ = |pts i - pts j| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal] at hdist
    linarith [hstep i j hij]
  let bad : Finset (Fin M) := roots.biUnion hit
  have hbad_card : bad.card < (Finset.univ : Finset (Fin M)).card := by
    calc bad.card
        ≤ ∑ r ∈ roots, (hit r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ roots, 1 := Finset.sum_le_sum fun r _ => hhit_card r
      _ = N := by simp [N]
      _ < M := by dsimp [M]; omega
      _ = (Finset.univ : Finset (Fin M)).card := by simp
  have hex : ((Finset.univ : Finset (Fin M)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hbad_card)
  obtain ⟨i, hi⟩ := hex
  have hi_not_bad : i ∉ bad := (Finset.mem_sdiff.mp hi).2
  refine ⟨pts i, ⟨?_, ?_⟩, ?_⟩
  · dsimp [pts]; have : (0 : ℝ) ≤ (i.1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · dsimp [pts]
    have hlt : (i.1 : ℝ) < (M : ℝ) := by exact_mod_cast i.2
    have hle1 : (i.1 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hlt.le
    linarith
  · intro r hr
    by_contra hlt
    push Not at hlt
    exact hi_not_bad (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩)

-- ============================================================================
-- Helper 3: Polynomial upper/lower bounds on [0, ∞) and [R0, ∞)
-- ============================================================================

lemma real_poly_ub (p : Polynomial ℝ) :
    ∃ C ≥ 0, ∀ x : ℝ, 0 ≤ x → |p.eval x| ≤ C * (1 + x) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (1 + x) ^ p.natDegree := by
        apply Finset.sum_le_sum; intro i hi
        rw [abs_mul, abs_pow, abs_of_nonneg hx]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc x ^ i ≤ (1 + x) ^ i := pow_le_pow_left₀ hx (by linarith) i
          _ ≤ (1 + x) ^ p.natDegree :=
              pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (1 + x) ^ p.natDegree := by
        rw [Finset.sum_mul]

lemma real_poly_lb (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ R0 c : ℝ, 1 ≤ R0 ∧ 0 < c ∧ ∀ x : ℝ, R0 ≤ x → c * x ^ p.natDegree ≤ |p.eval x| := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.2 hlc
  let Ssum : ℝ := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
  have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let R0 : ℝ := max 1 (1 + 2 * Ssum / |p.leadingCoeff|)
  refine ⟨R0, |p.leadingCoeff| / 2, le_max_left _ _, half_pos hlc_pos, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hgt : 2 * Ssum / |p.leadingCoeff| ≤ x := by
    have := le_trans (le_max_right 1 _) hx; linarith
  have hsp : p.eval x = p.leadingCoeff * x ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
  have hlow : |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| ≤
      (|p.leadingCoeff| / 2) * x ^ p.natDegree := by
    by_cases hd0 : p.natDegree = 0
    · simp only [hd0, Finset.range_zero, Finset.sum_empty, abs_zero, pow_zero, mul_one]
      linarith
    · have h1 : |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| ≤ Ssum * x ^ (p.natDegree - 1) := by
        calc |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i|
            ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ (p.natDegree - 1) := by
              apply Finset.sum_le_sum; intro i hi
              rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < x)]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
          _ = Ssum * x ^ (p.natDegree - 1) := by rw [Finset.sum_mul]
      have hpow : x ^ p.natDegree = x * x ^ (p.natDegree - 1) := by
        conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ, mul_comm]
      have hSx : Ssum ≤ (|p.leadingCoeff| / 2) * x := by
        have hmul := (div_le_iff₀ hlc_pos).mp hgt
        linarith
      rw [hpow, ← mul_assoc]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hSx (by positivity))
  rw [hsp]
  have htri := abs_sub_abs_le_abs_sub (p.leadingCoeff * x ^ p.natDegree)
    (-(∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < x)] at htri
  have hxp : (0 : ℝ) ≤ x ^ p.natDegree := pow_nonneg (by linarith) _
  nlinarith

-- ============================================================================
-- Helper 4: Degree gap (Step 1 of Whole Class A)
-- ============================================================================

lemma deg_k_gap_of_additive_conv (P Q : BivPoly) (hQ : Q ≠ 0) (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v, ∃ L : ℝ,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1))
        atTop (𝓝 L)) :
    P = 0 ∨ P.natDegree + 2 ≤ Q.natDegree := by
  by_contra h
  push Not at h
  obtain ⟨hP, hbad⟩ := h
  have hlc_ne : P.leadingCoeff * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hex : ∃ x0 ∈ Set.Ioo u v, (P.leadingCoeff * Q.leadingCoeff).eval x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite {x : ℝ | (P.leadingCoeff * Q.leadingCoeff).eval x = 0} :=
      (Set.Ioo_infinite huv).mono fun x hx => hall x hx
    have hfin : {x : ℝ | (P.leadingCoeff * Q.leadingCoeff).eval x = 0}.Finite :=
      (P.leadingCoeff * Q.leadingCoeff).roots.toFinset.finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_roots hlc_ne, Polynomial.IsRoot.def] using hx
    exact hinf hfin
  obtain ⟨x0, hx0, hlc0⟩ := hex
  rw [Polynomial.eval_mul] at hlc0
  have hp_ne : P.leadingCoeff.eval x0 ≠ 0 := left_ne_zero_of_mul hlc0
  have hq_ne : Q.leadingCoeff.eval x0 ≠ 0 := right_ne_zero_of_mul hlc0
  let p : Polynomial ℝ := P.map (Polynomial.evalRingHom x0)
  let q : Polynomial ℝ := Q.map (Polynomial.evalRingHom x0)
  have hp_deg : p.natDegree = P.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact hp_ne
  have hq_deg : q.natDegree = Q.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact hq_ne
  have hp_lc : p.leadingCoeff = P.leadingCoeff.eval x0 := by
    rw [Polynomial.leadingCoeff, hp_deg, Polynomial.coeff_map, Polynomial.coe_evalRingHom]; rfl
  have hq_lc : q.leadingCoeff = Q.leadingCoeff.eval x0 := by
    rw [Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_map, Polynomial.coe_evalRingHom]; rfl
  have hpoly_asymp : ∀ r : Polynomial ℝ,
      Tendsto (fun k : ℕ => r.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ r.natDegree) atTop (𝓝 r.leadingCoeff) := by
    intro r
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : ∀ k : ℕ, r.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ r.natDegree =
        ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * (((k : ℝ) + 1)⁻¹) ^ (r.natDegree - i) := by
      intro k
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [inv_pow, ← div_eq_mul_inv]
      have hpow_eq : ((k : ℝ) + 1) ^ r.natDegree = ((k : ℝ) + 1) ^ i * ((k : ℝ) + 1) ^ (r.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hile]
      rw [hpow_eq, mul_comm (r.coeff i), mul_div_mul_left _ _ (pow_pos hkpos i).ne']
    simp_rw [hsum]
    have hterm : ∀ i ∈ Finset.range (r.natDegree + 1),
        Tendsto (fun k : ℕ => r.coeff i * (((k : ℝ) + 1)⁻¹) ^ (r.natDegree - i))
          atTop (𝓝 (if i = r.natDegree then r.leadingCoeff else 0)) := by
      intro i hi
      by_cases hid : i = r.natDegree
      · subst hid
        simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hid, ↓reduceIte]
        have hpos : 0 < r.natDegree - i :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid)
        have hpow0 : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹) ^ (r.natDegree - i)) atTop (𝓝 0) := by
          simpa [zero_pow hpos.ne'] using hinv.pow (r.natDegree - i)
        simpa using hpow0.const_mul (r.coeff i)
    have hlim := tendsto_finsetSum (Finset.range (r.natDegree + 1)) hterm
    convert hlim using 1
    rw [Finset.sum_eq_single r.natDegree]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  obtain ⟨L, hL⟩ := hconv x0 hx0
  let term : ℕ → ℝ := fun k => p.eval ((k : ℝ) + 1) / q.eval ((k : ℝ) + 1)
  have hterm_eq : ∀ k : ℕ, evalBiv P x0 ((k : ℝ) + 1) / evalBiv Q x0 ((k : ℝ) + 1) = term k := fun _ => rfl
  simp_rw [hterm_eq] at hL
  have hratio : Tendsto (fun k : ℕ =>
      (p.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ p.natDegree) /
      (q.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ q.natDegree))
      atTop (𝓝 (p.leadingCoeff / q.leadingCoeff)) :=
    (hpoly_asymp p).div (hpoly_asymp q) (by rw [hq_lc]; exact hq_ne)
  have hrat_ne : p.leadingCoeff / q.leadingCoeff ≠ 0 :=
    div_ne_zero (by rw [hp_lc]; exact hp_ne) (by rw [hq_lc]; exact hq_ne)
  set c : ℝ := p.leadingCoeff / q.leadingCoeff
  have hc_pos : 0 < |c| / 2 := half_pos (abs_pos.2 hrat_ne)
  have hev_sign : ∀ᶠ k : ℕ in atTop, |c| / 2 ≤ |term k| * ((k : ℝ) + 1) ^ (q.natDegree - p.natDegree) ∧
      (0 < c → 0 ≤ term k) ∧ (c < 0 → term k ≤ 0) := by
    have h1 := hratio.eventually (Metric.ball_mem_nhds c hc_pos)
    refine h1.mono fun k hk => ?_
    rw [Real.dist_eq] at hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrat_eq : (p.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ p.natDegree) /
        (q.eval ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ q.natDegree) =
        term k * (((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree) := by
      dsimp [term]; field_simp [hk1.ne']
    rw [hrat_eq] at hk
    have hmag : |c| / 2 ≤ |term k * (((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree)| := by
      have hsub := abs_sub_abs_le_abs_sub c (term k * (((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree))
      rw [abs_sub_comm] at hk
      linarith
    have hpos_pow : 0 < ((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hpos_pow] at hmag
      by_cases hle : p.natDegree ≤ q.natDegree
      · have hdiv : ((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree =
            ((k : ℝ) + 1) ^ (q.natDegree - p.natDegree) := by
          rw [div_eq_iff (pow_pos hk1 _).ne', ← pow_add, Nat.sub_add_cancel hle]
        rwa [hdiv] at hmag
      · have hge : q.natDegree ≤ p.natDegree := le_of_not_ge hle
        have hsub0 : q.natDegree - p.natDegree = 0 := Nat.sub_eq_zero_of_le hge
        rw [hsub0, pow_zero, mul_one]
        have hle1 : ((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree ≤ 1 := by
          rw [div_le_one (pow_pos hk1 _)]
          exact pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) hge
        exact le_trans hmag (mul_le_of_le_one_right (abs_nonneg _) hle1)
    · intro hc_gt
      have hpos_prod : 0 < term k * (((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree) := by
        rw [abs_of_pos hc_gt] at hk
        linarith [(abs_lt.mp hk).1]
      exact (pos_of_mul_pos_left hpos_prod hpos_pow.le).le
    · intro hc_lt
      have hneg_prod : term k * (((k : ℝ) + 1) ^ q.natDegree / ((k : ℝ) + 1) ^ p.natDegree) < 0 := by
        rw [abs_of_neg hc_lt] at hk
        linarith [(abs_lt.mp hk).2]
      exact (neg_of_mul_neg_left hneg_prod hpos_pow.le).le
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_sign
  have hdeg_diff : q.natDegree - p.natDegree ≤ 1 := by omega
  have hlb_harm : ∀ k ≥ K, (|c| / 2) / ((k : ℝ) + 1) ≤ |term k| := by
    intro k hk
    have h1 := (hK k hk).1
    have hpow_le : ((k : ℝ) + 1) ^ (q.natDegree - p.natDegree) ≤ (k : ℝ) + 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      calc ((k : ℝ) + 1) ^ (q.natDegree - p.natDegree)
          ≤ ((k : ℝ) + 1) ^ 1 := pow_le_pow_right₀ hk1 hdeg_diff
        _ = (k : ℝ) + 1 := pow_one _
    have h2 : |c| / 2 ≤ |term k| * ((k : ℝ) + 1) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
    exact (div_le_iff₀ (by positivity)).mpr h2
  have htail_conv : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, term (K + j)) atTop
      (𝓝 (L - ∑ k ∈ Finset.range K, term k)) := by
    have hshift : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (K + m), term k) atTop (𝓝 L) :=
      (hL.comp (tendsto_add_atTop_nat K)).congr fun m => by dsimp; rw [add_comm]
    have hsub : Tendsto (fun m : ℕ => (∑ k ∈ Finset.range (K + m), term k) - ∑ k ∈ Finset.range K, term k)
        atTop (𝓝 (L - ∑ k ∈ Finset.range K, term k)) := hshift.sub tendsto_const_nhds
    refine hsub.congr fun m => ?_
    rw [Finset.sum_range_add, add_sub_cancel_left]
  have htail_abs : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, |term (K + j)|) atTop
      (𝓝 |L - ∑ k ∈ Finset.range K, term k|) := by
    rcases lt_or_gt_of_ne hrat_ne with hc_lt | hc_gt
    · have heq : ∀ m : ℕ, ∑ j ∈ Finset.range m, |term (K + j)| = -(∑ j ∈ Finset.range m, term (K + j)) := by
        intro m
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _
        exact abs_of_nonpos ((hK (K + j) (Nat.le_add_right K j)).2.2 hc_lt)
      have hnonpos : L - ∑ k ∈ Finset.range K, term k ≤ 0 :=
        le_of_tendsto htail_conv (eventually_atTop.2 ⟨0, fun m _ =>
          Finset.sum_nonpos fun j _ => (hK (K + j) (Nat.le_add_right K j)).2.2 hc_lt⟩)
      rw [abs_of_nonpos hnonpos]
      exact htail_conv.neg.congr fun m => (heq m).symm
    · have heq : ∀ m : ℕ, ∑ j ∈ Finset.range m, |term (K + j)| = ∑ j ∈ Finset.range m, term (K + j) := by
        intro m
        apply Finset.sum_congr rfl; intro j _
        exact abs_of_nonneg ((hK (K + j) (Nat.le_add_right K j)).2.1 hc_gt)
      have hnonneg : 0 ≤ L - ∑ k ∈ Finset.range K, term k :=
        ge_of_tendsto htail_conv (eventually_atTop.2 ⟨0, fun m _ =>
          Finset.sum_nonneg fun j _ => (hK (K + j) (Nat.le_add_right K j)).2.1 hc_gt⟩)
      rw [abs_of_nonneg hnonneg]
      exact htail_conv.congr fun m => (heq m).symm
  have hharm : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (|c| / 2) / (((K + j : ℕ) : ℝ) + 1)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (K + m), (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop :=
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat K)).congr fun m => by dsimp; rw [add_comm]
    have h2 : Tendsto (fun m : ℕ => (∑ k ∈ Finset.range (K + m), (1 : ℝ) / ((k : ℝ) + 1)) -
        ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    have h3 : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (1 : ℝ) / (((K + j : ℕ) : ℝ) + 1)) atTop atTop :=
      h2.congr fun m => by rw [Finset.sum_range_add, add_sub_cancel_left]
    have h4 := Filter.Tendsto.const_mul_atTop hc_pos h3
    refine h4.congr fun m => ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hdiv : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, |term (K + j)|) atTop atTop :=
    tendsto_atTop_mono (fun m => Finset.sum_le_sum fun j _ => hlb_harm (K + j) (Nat.le_add_right K j)) hharm
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ htail_abs

-- ============================================================================
-- Helper 5 (Step 2): Analytic Continuation & Identity Theorem on Ω = Sᶜ
-- ============================================================================

lemma additive_analytic_eq_exp
    (P Q : BivPoly) (hQ : Q ≠ 0) (N0 D0 : Polynomial ℝ) (hD0_ne : D0 ≠ 0)
    (u v : ℝ) (huv : u < v)
    (hgap : P.natDegree + 2 ≤ Q.natDegree)
    (hD0 : ∀ x ∈ Set.Ioo u v, D0.eval x ≠ 0)
    (hQorb : ∀ x ∈ Set.Ioo u v, ∀ k : ℕ, evalBiv Q x ((k : ℝ) + 1) ≠ 0)
    (hsum_conv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1))
        atTop (𝓝 (Real.exp x - N0.eval x / D0.eval x))) :
    let qTop : Polynomial ℂ := liftPoly Q.leadingCoeff
    let S : Set ℂ := {z | qTop.eval z = 0} ∪ {z | (liftPoly D0).eval z = 0} ∪
        ⋃ k : ℕ, {z | evalC Q z ((k : ℂ) + 1) = 0}
    let FC : ℂ → ℂ := fun z =>
      (liftPoly N0).eval z / (liftPoly D0).eval z +
      ∑' k : ℕ, evalC P z ((k : ℂ) + 1) / evalC Q z ((k : ℂ) + 1)
    ∀ z ∈ Sᶜ, FC z = Complex.exp z := by
  intro qTop S FC
  let dP : ℕ := P.natDegree
  let dQ : ℕ := Q.natDegree
  let Ω : Set ℂ := Sᶜ
  have hqTop_ne : qTop ≠ 0 := by
    intro h0
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have : (liftPoly Q.leadingCoeff).map (RingHom.id ℂ) = 0 := by simpa [qTop] using h0
    exact hlc (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [liftPoly, qTop] using h0))
  have hD0C_ne : liftPoly D0 ≠ 0 := fun h0 =>
    hD0_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [liftPoly] using h0))
  let Qk : ℕ → Polynomial ℂ := fun k =>
    ∑ i ∈ Finset.range (dQ + 1), liftPoly (Q.coeff i) * Polynomial.C (((k : ℂ) + 1) ^ i)
  have hQk_eval : ∀ (k : ℕ) (z : ℂ), (Qk k).eval z = evalC Q z ((k : ℂ) + 1) := by
    intro k z; exact (evalC_as_poly_z Q ((k : ℂ) + 1) z).symm
  have hQk_ne : ∀ k : ℕ, Qk k ≠ 0 := by
    intro k h0
    obtain ⟨x0, hx0⟩ := Set.nonempty_Ioo.mpr huv
    have hev : evalC Q (x0 : ℂ) ((k : ℂ) + 1) = 0 := by
      rw [← hQk_eval k (x0 : ℂ), h0, Polynomial.eval_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real] at hev
    exact hQorb x0 hx0 k (Complex.ofReal_eq_zero.mp hev)
  have hS_count : S.Countable := by
    have h1 : {z : ℂ | qTop.eval z = 0}.Countable :=
      (qTop.roots.toFinset.finite_toSet.subset fun z hz => by
        simpa [Polynomial.mem_roots hqTop_ne, Polynomial.IsRoot.def] using hz).countable
    have h2 : {z : ℂ | (liftPoly D0).eval z = 0}.Countable :=
      ((liftPoly D0).roots.toFinset.finite_toSet.subset fun z hz => by
        simpa [Polynomial.mem_roots hD0C_ne, Polynomial.IsRoot.def] using hz).countable
    have h3 : (⋃ k : ℕ, {z : ℂ | evalC Q z ((k : ℂ) + 1) = 0}).Countable :=
      Set.countable_iUnion fun k =>
        ((Qk k).roots.toFinset.finite_toSet.subset fun z hz => by
          rw [Set.mem_ofPred_eq, ← hQk_eval k z] at hz
          simpa [Polynomial.mem_roots (hQk_ne k), Polynomial.IsRoot.def] using hz).countable
    exact (h1.union h2).union h3
  have hloc : ∀ z0 ∈ Ω, ∃ δ > 0, ∃ (K0 : ℕ) (c M : ℝ),
      0 < c ∧ 0 ≤ M ∧
      Metric.ball z0 δ ⊆ Ω ∧
      (∀ z ∈ Metric.ball z0 δ, ∀ k : ℕ, K0 ≤ k → c * ((k : ℝ) + 1) ^ dQ ≤ ‖evalC Q z ((k : ℂ) + 1)‖) ∧
      (∀ z ∈ Metric.ball z0 δ, ∀ k : ℕ, ‖evalC P z ((k : ℂ) + 1)‖ ≤ M * ((k : ℝ) + 1) ^ dP) := by
    intro z0 hz0
    have hq0 : qTop.eval z0 ≠ 0 := fun h => hz0 (Or.inl (Or.inl h))
    have hD0_z0 : (liftPoly D0).eval z0 ≠ 0 := fun h => hz0 (Or.inl (Or.inr h))
    let c0 : ℝ := ‖qTop.eval z0‖ / 2
    have hc0 : 0 < c0 := half_pos (norm_pos_iff.mpr hq0)
    obtain ⟨δq, hδq_pos, hδq⟩ := Metric.continuousAt_iff.mp (poly_differentiable qTop).continuous.continuousAt c0 hc0
    obtain ⟨δD, hδD_pos, hδD⟩ := Metric.continuousAt_iff.mp
      (poly_differentiable (liftPoly D0)).continuous.continuousAt
      (‖(liftPoly D0).eval z0‖ / 2) (half_pos (norm_pos_iff.mpr hD0_z0))
    let δ1 : ℝ := min 1 (min δq δD)
    have hδ1_pos : 0 < δ1 := lt_min one_pos (lt_min hδq_pos hδD_pos)
    have hbdd : ∀ R : BivPoly, ∃ B ≥ 0, ∀ z ∈ Metric.ball z0 δ1,
        ∀ i ∈ Finset.range (R.natDegree + 1), ‖(liftPoly (R.coeff i)).eval z‖ ≤ B := by
      intro R
      have hfin : ∀ i ∈ Finset.range (R.natDegree + 1),
          ∃ Bi ≥ 0, ∀ z ∈ Metric.closedBall z0 δ1, ‖(liftPoly (R.coeff i)).eval z‖ ≤ Bi := by
        intro i _
        obtain ⟨Bi, hBi⟩ := (isCompact_closedBall z0 δ1).exists_bound_of_continuousOn
          (poly_differentiable (liftPoly (R.coeff i))).continuous.continuousOn
        exact ⟨max 0 Bi, le_max_left _ _, fun z hz => le_trans (hBi z hz) (le_max_right _ _)⟩
      choose Bs hBs0 hBs using fun i : Finset.range (R.natDegree + 1) => hfin i.1 i.2
      let B : ℝ := ∑ i : Finset.range (R.natDegree + 1), Bs i
      refine ⟨B, Finset.sum_nonneg fun i _ => hBs0 i, fun z hz i hi => ?_⟩
      have hle : Bs ⟨i, hi⟩ ≤ B :=
        Finset.single_le_sum (fun j _ => hBs0 j) (Finset.mem_univ (⟨i, hi⟩ : Finset.range (R.natDegree + 1)))
      exact le_trans (hBs ⟨i, hi⟩ z (Metric.ball_subset_closedBall hz)) hle
    obtain ⟨BQ, hBQ0, hBQ⟩ := hbdd Q
    obtain ⟨BP, hBP0, hBP⟩ := hbdd P
    let K0 : ℕ := Nat.ceil (2 * ((dQ : ℝ) + 1) * BQ / c0) + 1
    have hQ_lb : ∀ z ∈ Metric.ball z0 δ1, ∀ k : ℕ, K0 ≤ k →
        (c0 / 2) * ((k : ℝ) + 1) ^ dQ ≤ ‖evalC Q z ((k : ℂ) + 1)‖ := by
      intro z hz k hk
      have hzq : dist z z0 < δq := lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _))
      have hq_ge : c0 ≤ ‖qTop.eval z‖ := by
        have h1 := hδq hzq
        rw [dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (qTop.eval z0) (qTop.eval z)
        rw [norm_sub_rev] at h1; dsimp [c0] at h1 ⊢; linarith
      have hsplit : evalC Q z ((k : ℂ) + 1) =
          qTop.eval z * ((k : ℂ) + 1) ^ dQ +
          ∑ i ∈ Finset.range dQ, (liftPoly (Q.coeff i)).eval z * ((k : ℂ) + 1) ^ i := by
        unfold evalC; rw [Finset.sum_range_succ, add_comm]; rfl
      have hnorm_k : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hlow : ‖∑ i ∈ Finset.range dQ, (liftPoly (Q.coeff i)).eval z * ((k : ℂ) + 1) ^ i‖ ≤
          (c0 / 2) * ((k : ℝ) + 1) ^ dQ := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
        calc ‖∑ i ∈ Finset.range dQ, (liftPoly (Q.coeff i)).eval z * ((k : ℂ) + 1) ^ i‖
            ≤ ∑ i ∈ Finset.range dQ, ‖(liftPoly (Q.coeff i)).eval z * ((k : ℂ) + 1) ^ i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range dQ, BQ * ((k : ℝ) + 1) ^ (dQ - 1) := by
              apply Finset.sum_le_sum; intro i hi
              rw [norm_mul, norm_pow, hnorm_k]
              have hi_lt : i < dQ := Finset.mem_range.mp hi
              exact mul_le_mul (hBQ z hz i (Finset.mem_range.mpr (by omega)))
                (pow_le_pow_right₀ hk1 (by omega)) (by positivity) hBQ0
          _ = (dQ : ℝ) * BQ * ((k : ℝ) + 1) ^ (dQ - 1) := by simp [mul_assoc]
          _ ≤ (c0 / 2) * ((k : ℝ) + 1) ^ dQ := by
              by_cases hdQ0 : dQ = 0
              · simp only [hdQ0, Nat.cast_zero, zero_mul, pow_zero, mul_one]; linarith
              · have hpow : ((k : ℝ) + 1) ^ dQ = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (dQ - 1) := by
                  conv_lhs => rw [show dQ = (dQ - 1) + 1 by omega, pow_succ, mul_comm]
                rw [hpow, ← mul_assoc]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hK0_le : 2 * ((dQ : ℝ) + 1) * BQ / c0 ≤ (k : ℝ) + 1 := by
                  have h1 : 2 * ((dQ : ℝ) + 1) * BQ / c0 ≤ (Nat.ceil (2 * ((dQ : ℝ) + 1) * BQ / c0) : ℝ) :=
                    Nat.le_ceil _
                  have h2 : (K0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
                  dsimp [K0] at h2; push_cast at h2; linarith
                have hmul := (div_le_iff₀ hc0).mp hK0_le
                nlinarith
      rw [hsplit]
      have htri := norm_sub_norm_le (qTop.eval z * ((k : ℂ) + 1) ^ dQ)
        (-(∑ i ∈ Finset.range dQ, (liftPoly (Q.coeff i)).eval z * ((k : ℂ) + 1) ^ i))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, hnorm_k] at htri
      nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ dQ by positivity]
    have hP_ub : ∀ z ∈ Metric.ball z0 δ1, ∀ k : ℕ,
        ‖evalC P z ((k : ℂ) + 1)‖ ≤ (((dP : ℝ) + 1) * BP) * ((k : ℝ) + 1) ^ dP := by
      intro z hz k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      have hnorm_k : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      calc ‖evalC P z ((k : ℂ) + 1)‖
          ≤ ∑ i ∈ Finset.range (dP + 1), ‖(liftPoly (P.coeff i)).eval z * ((k : ℂ) + 1) ^ i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (dP + 1), BP * ((k : ℝ) + 1) ^ dP := by
            apply Finset.sum_le_sum; intro i hi
            rw [norm_mul, norm_pow, hnorm_k]
            exact mul_le_mul (hBP z hz i hi)
              (pow_le_pow_right₀ hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (by positivity) hBP0
        _ = (((dP : ℝ) + 1) * BP) * ((k : ℝ) + 1) ^ dP := by simp [mul_assoc]
    have hfin_open : ∀ k ∈ Finset.range K0, ∃ δk > 0,
        ∀ z ∈ Metric.ball z0 δk, evalC Q z ((k : ℂ) + 1) ≠ 0 := by
      intro k _
      have hne : evalC Q z0 ((k : ℂ) + 1) ≠ 0 := fun h => hz0 (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
      obtain ⟨δk, hδk_pos, hδk⟩ := Metric.continuousAt_iff.mp
        (evalC_differentiable Q _).continuous.continuousAt
        (‖evalC Q z0 ((k : ℂ) + 1)‖ / 2) (half_pos (norm_pos_iff.mpr hne))
      refine ⟨δk, hδk_pos, fun z hz h0 => ?_⟩
      have h1 := hδk hz; rw [h0, dist_zero_left] at h1; linarith [norm_pos_iff.mpr hne]
    choose δs hδs_pos hδs using fun k : Finset.range K0 => hfin_open k.1 k.2
    let idx0 : Finset.range K0 := ⟨0, Finset.mem_range.mpr (by dsimp [K0]; omega)⟩
    let δ : ℝ := (Finset.univ : Finset (Finset.range K0)).inf' ⟨idx0, Finset.mem_univ _⟩ (fun k => min δ1 (δs k))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff _).mpr fun k _ => lt_min hδ1_pos (hδs_pos k)
    have hδ_le1 : δ ≤ δ1 := le_trans (Finset.inf'_le _ (Finset.mem_univ idx0)) (min_le_left _ _)
    refine ⟨δ, hδ_pos, K0, c0 / 2, ((dP : ℝ) + 1) * BP, half_pos hc0, by positivity, ?_, ?_, ?_⟩
    · intro z hz hS_mem
      have hz1 : z ∈ Metric.ball z0 δ1 := Metric.ball_subset_ball hδ_le1 hz
      rcases hS_mem with (hq | hD) | hQ_mem
      · have hzq : dist z z0 < δq := lt_of_lt_of_le hz1 (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1 := hδq hzq; rw [hq, dist_zero_left] at h1; dsimp [c0] at h1; linarith [norm_pos_iff.mpr hq0]
      · have hzD : dist z z0 < δD := lt_of_lt_of_le hz1 (le_trans (min_le_right _ _) (min_le_right _ _))
        have h1 := hδD hzD; rw [hD, dist_zero_left] at h1; linarith [norm_pos_iff.mpr hD0_z0]
      · rcases Set.mem_iUnion.mp hQ_mem with ⟨k, hk⟩
        dsimp at hk
        by_cases hk0 : k < K0
        · let ik : Finset.range K0 := ⟨k, Finset.mem_range.mpr hk0⟩
          have hδk : δ ≤ δs ik := le_trans (Finset.inf'_le _ (Finset.mem_univ ik)) (min_le_right _ _)
          exact hδs ik z (Metric.ball_subset_ball hδk hz) hk
        · have hlb := hQ_lb z hz1 k (le_of_not_gt hk0)
          rw [hk, norm_zero] at hlb
          have : (0 : ℝ) < (c0 / 2) * ((k : ℝ) + 1) ^ dQ := by positivity
          linarith
    · intro z hz k hk; exact hQ_lb z (Metric.ball_subset_ball hδ_le1 hz) k hk
    · intro z hz k; exact hP_ub z (Metric.ball_subset_ball hδ_le1 hz) k
  have hΩ_open : IsOpen Ω :=
    Metric.isOpen_iff.mpr fun z0 hz0 => by
      obtain ⟨δ, hδ, _, _, _, _, _, hsub, _, _⟩ := hloc z0 hz0; exact ⟨δ, hδ, hsub⟩
  have hΩ_preconn : IsPreconnected Ω := isPreconnected_compl_countable S hS_count
  have hFC_diff : DifferentiableOn ℂ FC Ω := by
    intro z0 hz0
    obtain ⟨δ, hδ, K0, c, M, hc, hM, hsub, hQlb, hPub⟩ := hloc z0 hz0
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ
        (fun z => evalC P z ((k : ℂ) + 1) / evalC Q z ((k : ℂ) + 1)) (Metric.ball z0 δ) := fun k =>
      ((evalC_differentiable P _).differentiableOn).div
        ((evalC_differentiable Q _).differentiableOn)
        (fun z hz h0 => hsub hz (Or.inr (Set.mem_iUnion.mpr ⟨k, h0⟩)))
    have hbound : ∀ (j : ℕ) (z : ℂ), z ∈ Metric.ball z0 δ →
        ‖evalC P z (((K0 + j : ℕ) : ℂ) + 1) / evalC Q z (((K0 + j : ℕ) : ℂ) + 1)‖ ≤
          (M / c) * ((1 : ℝ) / (((K0 + j : ℕ) : ℝ) + 1) ^ 2) := by
      intro j z hz
      rw [norm_div]
      have h1 := hPub z hz (K0 + j)
      have h2 := hQlb z hz (K0 + j) (Nat.le_add_right K0 j)
      have hk1 : (1 : ℝ) ≤ ((K0 + j : ℕ) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ ((K0 + j : ℕ) : ℝ) from Nat.cast_nonneg _]
      have hpow : (((K0 + j : ℕ) : ℝ) + 1) ^ (dP + 2) ≤ (((K0 + j : ℕ) : ℝ) + 1) ^ dQ :=
        pow_le_pow_right₀ hk1 hgap
      rw [pow_add] at hpow
      have hdiv : (((K0 + j : ℕ) : ℝ) + 1) ^ dP / (((K0 + j : ℕ) : ℝ) + 1) ^ dQ ≤
          1 / (((K0 + j : ℕ) : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc ‖evalC P z (((K0 + j : ℕ) : ℂ) + 1)‖ / ‖evalC Q z (((K0 + j : ℕ) : ℂ) + 1)‖
          ≤ (M * (((K0 + j : ℕ) : ℝ) + 1) ^ dP) / (c * (((K0 + j : ℕ) : ℝ) + 1) ^ dQ) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = (M / c) * ((((K0 + j : ℕ) : ℝ) + 1) ^ dP / (((K0 + j : ℕ) : ℝ) + 1) ^ dQ) := by ring
        _ ≤ (M / c) * ((1 : ℝ) / (((K0 + j : ℕ) : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hu_summable : Summable (fun j : ℕ => (M / c) * ((1 : ℝ) / (((K0 + j : ℕ) : ℝ) + 1) ^ 2)) :=
      (summable_one_div_sq_shift K0).mul_left (M / c)
    have htail_diff : DifferentiableOn ℂ
        (fun z => ∑' j : ℕ, evalC P z (((K0 + j : ℕ) : ℂ) + 1) / evalC Q z (((K0 + j : ℕ) : ℂ) + 1))
        (Metric.ball z0 δ) := by
      have hc : TendstoLocallyUniformlyOn
          (fun s : Finset ℕ => fun z : ℂ => ∑ j ∈ s, evalC P z (((K0 + j : ℕ) : ℂ) + 1) / evalC Q z (((K0 + j : ℕ) : ℂ) + 1))
          (fun z : ℂ => ∑' j : ℕ, evalC P z (((K0 + j : ℕ) : ℂ) + 1) / evalC Q z (((K0 + j : ℕ) : ℂ) + 1))
          atTop (Metric.ball z0 δ) :=
        (tendstoUniformlyOn_tsum hu_summable hbound).tendstoLocallyUniformlyOn
      exact hc.differentiableOn (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun i _ => hterm_diff (K0 + i))
        Metric.isOpen_ball
    have hFC_ball : DifferentiableOn ℂ FC (Metric.ball z0 δ) := by
      have ha0_diff : DifferentiableOn ℂ (fun z => (liftPoly N0).eval z / (liftPoly D0).eval z)
          (Metric.ball z0 δ) :=
        (poly_differentiable (liftPoly N0)).differentiableOn.div
          (poly_differentiable (liftPoly D0)).differentiableOn
          (fun z hz h0 => hsub hz (Or.inl (Or.inr h0)))
      have hhead_diff : DifferentiableOn ℂ
          (fun z => ∑ k ∈ Finset.range K0, evalC P z ((k : ℂ) + 1) / evalC Q z ((k : ℂ) + 1))
          (Metric.ball z0 δ) :=
        DifferentiableOn.fun_sum fun k _ => hterm_diff k
      refine (ha0_diff.add (hhead_diff.add htail_diff)).congr fun z hz => ?_
      dsimp [FC]; congr 1
      have hsumm : Summable (fun k : ℕ => evalC P z ((k : ℂ) + 1) / evalC Q z ((k : ℂ) + 1)) := by
        rw [← summable_nat_add_iff K0]
        refine Summable.of_norm_bounded hu_summable fun j => ?_
        rw [show ((j + K0 : ℕ) : ℂ) = ((K0 + j : ℕ) : ℂ) by rw [add_comm]]
        exact hbound j z hz
      rw [← hsumm.sum_add_tsum_nat_add K0]
      congr 1; apply tsum_congr; intro j; rw [add_comm j K0]
    exact (hFC_ball.differentiableAt (Metric.ball_mem_nhds z0 hδ)).differentiableWithinAt
  have hFC_anal : AnalyticOnNhd ℂ FC Ω := hFC_diff.analyticOnNhd hΩ_open
  have hexp_anal : AnalyticOnNhd ℂ Complex.exp Ω :=
    Complex.differentiable_exp.differentiableOn.analyticOnNhd hΩ_open
  have hex_x0 : ∃ x0 ∈ Set.Ioo u v, Q.leadingCoeff.eval x0 ≠ 0 := by
    by_contra h
    push Not at h
    have hinf : Set.Infinite {x : ℝ | Q.leadingCoeff.eval x = 0} :=
      (Set.Ioo_infinite huv).mono fun x hx => h x hx
    have hfin : {x : ℝ | Q.leadingCoeff.eval x = 0}.Finite :=
      Q.leadingCoeff.roots.toFinset.finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hQ), Polynomial.IsRoot.def] using hx
    exact hinf hfin
  obtain ⟨x0, hx0, hq0_real⟩ := hex_x0
  have hx0_Ω : (x0 : ℂ) ∈ Ω := by
    rintro ((hq | hD) | hQ_mem)
    · dsimp [qTop] at hq; rw [liftPoly_eval_real] at hq; exact hq0_real (Complex.ofReal_eq_zero.mp hq)
    · dsimp at hD; rw [liftPoly_eval_real] at hD; exact hD0 x0 hx0 (Complex.ofReal_eq_zero.mp hD)
    · rcases Set.mem_iUnion.mp hQ_mem with ⟨k, hk⟩
      dsimp at hk
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real] at hk
      exact hQorb x0 hx0 k (Complex.ofReal_eq_zero.mp hk)
  have hFC_eq_real : ∀ x ∈ Set.Ioo u v, (x : ℂ) ∈ Ω → FC (x : ℂ) = Complex.exp (x : ℂ) := by
    intro x hx hxΩ
    dsimp [FC]
    rw [liftPoly_eval_real, liftPoly_eval_real, ← Complex.ofReal_div, ← Complex.ofReal_exp]
    have hterm_c : ∀ k : ℕ, evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1) =
        ((evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1) : ℝ) : ℂ) := fun k => by
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        evalC_real, evalC_real, Complex.ofReal_div]
    simp_rw [hterm_c]
    obtain ⟨δ, hδ, K0, c, M, hc, hM, _, hQlb, hPub⟩ := hloc (x : ℂ) hxΩ
    have hsumm_r : Summable (fun k : ℕ => evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1)) := by
      rw [← summable_nat_add_iff K0]
      refine Summable.of_norm_bounded ((summable_one_div_sq_shift K0).mul_left (M / c)) fun j => ?_
      have h1 := hPub (x : ℂ) (Metric.mem_ball_self hδ) (K0 + j)
      have h2 := hQlb (x : ℂ) (Metric.mem_ball_self hδ) (K0 + j) (Nat.le_add_right K0 j)
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real,
        Complex.norm_real, Real.norm_eq_abs] at h1 h2
      rw [Real.norm_eq_abs, abs_div, show j + K0 = K0 + j by omega]
      have hk1 : (1 : ℝ) ≤ ((K0 + j : ℕ) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ ((K0 + j : ℕ) : ℝ) from Nat.cast_nonneg _]
      have hpow : (((K0 + j : ℕ) : ℝ) + 1) ^ (dP + 2) ≤ (((K0 + j : ℕ) : ℝ) + 1) ^ dQ :=
        pow_le_pow_right₀ hk1 hgap
      rw [pow_add] at hpow
      have hdiv : (((K0 + j : ℕ) : ℝ) + 1) ^ dP / (((K0 + j : ℕ) : ℝ) + 1) ^ dQ ≤
          1 / (((K0 + j : ℕ) : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc |evalBiv P x (((K0 + j : ℕ) : ℝ) + 1)| / |evalBiv Q x (((K0 + j : ℕ) : ℝ) + 1)|
          ≤ (M * (((K0 + j : ℕ) : ℝ) + 1) ^ dP) / (c * (((K0 + j : ℕ) : ℝ) + 1) ^ dQ) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = (M / c) * ((((K0 + j : ℕ) : ℝ) + 1) ^ dP / (((K0 + j : ℕ) : ℝ) + 1) ^ dQ) := by ring
        _ ≤ (M / c) * ((1 : ℝ) / (((K0 + j : ℕ) : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
    have htsum_eq : ∑' k : ℕ, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1) =
        Real.exp x - N0.eval x / D0.eval x :=
      tendsto_nhds_unique hsumm_r.hasSum.tendsto_sum_nat (hsum_conv x hx)
    have htsum_c : ∑' k : ℕ, ((evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1) : ℝ) : ℂ) =
        ((Real.exp x - N0.eval x / D0.eval x : ℝ) : ℂ) := by
      rw [← htsum_eq, Complex.ofReal_tsum]
    rw [htsum_c, ← Complex.ofReal_add, add_sub_cancel]
  have hfreq : ∃ᶠ z in 𝓝[≠] (x0 : ℂ), FC z = Complex.exp z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε, hUsub⟩ := hU
    obtain ⟨δΩ, hδΩ, hballΩ⟩ := Metric.isOpen_iff.mp hΩ_open (x0 : ℂ) hx0_Ω
    let r : ℝ := min (min (ε / 2) (δΩ / 2)) ((v - x0) / 2)
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hε) (half_pos hδΩ)) (half_pos (sub_pos.2 hx0.2))
    refine ⟨((x0 + r : ℝ) : ℂ), hUsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x0 + r - x0 = r by ring, abs_of_pos hr_pos]
      have hr_le : r ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · intro heq; have := Complex.ofReal_injective heq; linarith
    · have hxr_mem : x0 + r ∈ Set.Ioo u v :=
        ⟨by linarith [hx0.1], by linarith [min_le_right (min (ε / 2) (δΩ / 2)) ((v - x0) / 2)]⟩
      have hxr_Ω : ((x0 + r : ℝ) : ℂ) ∈ Ω := hballΩ (by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show x0 + r - x0 = r by ring, abs_of_pos hr_pos]
        have hr_le : r ≤ δΩ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith)
      exact hFC_eq_real (x0 + r) hxr_mem hxr_Ω
  exact hFC_anal.eqOn_of_preconnected_of_frequently_eq hexp_anal hΩ_preconn hx0_Ω hfreq

-- ============================================================================
-- Helper 6 (Step 3): Pigeonhole Polynomial Growth Bound Contradicting exp(R)
-- ============================================================================

set_option maxHeartbeats 800000 in
lemma additive_growth_contradiction
    (P Q : BivPoly) (hQ : Q ≠ 0) (N0 D0 : Polynomial ℝ) (hD0_ne : D0 ≠ 0)
    (u v : ℝ) (huv : u < v)
    (hgap : P.natDegree + 2 ≤ Q.natDegree)
    (hQorb : ∀ x ∈ Set.Ioo u v, ∀ k : ℕ, evalBiv Q x ((k : ℝ) + 1) ≠ 0)
    (hFC_eq_exp : ∀ z ∈ ({z : ℂ | (liftPoly Q.leadingCoeff).eval z = 0} ∪
        {z | (liftPoly D0).eval z = 0} ∪ ⋃ k : ℕ, {z | evalC Q z ((k : ℂ) + 1) = 0})ᶜ,
      (liftPoly N0).eval z / (liftPoly D0).eval z +
      ∑' k : ℕ, evalC P z ((k : ℂ) + 1) / evalC Q z ((k : ℂ) + 1) = Complex.exp z) :
    False := by
  let dP : ℕ := P.natDegree
  let dQ : ℕ := Q.natDegree
  let degX : BivPoly → ℕ := fun R => (Finset.range (R.natDegree + 1)).sup fun i => (R.coeff i).natDegree
  let EP : ℕ := degX P
  let EQ : ℕ := degX Q
  let eTop : ℕ := Q.leadingCoeff.natDegree
  let Qk : ℕ → Polynomial ℂ := fun k =>
    ∑ i ∈ Finset.range (dQ + 1), liftPoly (Q.coeff i) * Polynomial.C (((k : ℂ) + 1) ^ i)
  have hQk_eval : ∀ (k : ℕ) (z : ℂ), (Qk k).eval z = evalC Q z ((k : ℂ) + 1) := fun k z =>
    (evalC_as_poly_z Q ((k : ℂ) + 1) z).symm
  have hQk_ne : ∀ k : ℕ, Qk k ≠ 0 := by
    intro k h0
    obtain ⟨x0, hx0⟩ := Set.nonempty_Ioo.mpr huv
    have hev : evalC Q (x0 : ℂ) ((k : ℂ) + 1) = 0 := by rw [← hQk_eval k (x0 : ℂ), h0, Polynomial.eval_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real] at hev
    exact hQorb x0 hx0 k (Complex.ofReal_eq_zero.mp hev)
  obtain ⟨R_q, c_q, hRq1, hcq, hq_lb⟩ := real_poly_lb Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  obtain ⟨R_D, c_D, hRD1, hcD, hD_lb⟩ := real_poly_lb D0 hD0_ne
  obtain ⟨C_N0, hCN0, hN0_ub⟩ := real_poly_ub N0
  have hBiv_ub : ∀ R : BivPoly, ∃ C ≥ 0, ∀ (x : ℝ) (k : ℕ), 0 ≤ x →
      |evalBiv R x ((k : ℝ) + 1)| ≤ C * (1 + x) ^ degX R * ((k : ℝ) + 1) ^ R.natDegree := by
    intro R
    choose Cs hCs0 hCs using fun i : Finset.range (R.natDegree + 1) => real_poly_ub (R.coeff i.1)
    refine ⟨∑ i : Finset.range (R.natDegree + 1), Cs i, Finset.sum_nonneg fun i _ => hCs0 i, fun x k hx => ?_⟩
    have hev : evalBiv R x ((k : ℝ) + 1) = ∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i).eval x * ((k : ℝ) + 1) ^ i := by
      unfold evalBiv
      rw [Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
      apply Finset.sum_congr rfl; intro i _; simp [Polynomial.coeff_map]
    rw [hev]
    have hsum_attach : ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i).eval x * ((k : ℝ) + 1) ^ i| =
        ∑ i : Finset.range (R.natDegree + 1), |(R.coeff i.1).eval x * ((k : ℝ) + 1) ^ i.1| :=
      (Finset.sum_attach (Finset.range (R.natDegree + 1)) _).symm
    calc |∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i).eval x * ((k : ℝ) + 1) ^ i|
        ≤ ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i).eval x * ((k : ℝ) + 1) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Finset.range (R.natDegree + 1), |(R.coeff i.1).eval x * ((k : ℝ) + 1) ^ i.1| := hsum_attach
      _ ≤ ∑ i : Finset.range (R.natDegree + 1), Cs i * (1 + x) ^ degX R * ((k : ℝ) + 1) ^ R.natDegree := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have hdle : (R.coeff i.1).natDegree ≤ degX R := Finset.le_sup (f := fun j => (R.coeff j).natDegree) i.2
          have h1 : |(R.coeff i.1).eval x| ≤ Cs i * (1 + x) ^ degX R :=
            le_trans (hCs i x hx) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hdle) (hCs0 i))
          have h2 : ((k : ℝ) + 1) ^ i.1 ≤ ((k : ℝ) + 1) ^ R.natDegree :=
            pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))
          exact mul_le_mul h1 h2 (by positivity) (mul_nonneg (hCs0 i) (by positivity))
      _ = (∑ i : Finset.range (R.natDegree + 1), Cs i) * (1 + x) ^ degX R * ((k : ℝ) + 1) ^ R.natDegree := by
          rw [Finset.sum_mul, Finset.sum_mul]
  obtain ⟨C_P, hCP0, hP_ub⟩ := hBiv_ub P
  have hQlow_ub : ∃ C_Ql ≥ 0, ∀ (x : ℝ) (k : ℕ), 0 ≤ x →
      |∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i| ≤
        C_Ql * (1 + x) ^ EQ * ((k : ℝ) + 1) ^ (dQ - 1) := by
    choose Cs hCs0 hCs using fun i : Finset.range dQ => real_poly_ub (Q.coeff i.1)
    refine ⟨∑ i : Finset.range dQ, Cs i, Finset.sum_nonneg fun i _ => hCs0 i, fun x k hx => ?_⟩
    have hsum_attach : ∑ i ∈ Finset.range dQ, |(Q.coeff i).eval x * ((k : ℝ) + 1) ^ i| =
        ∑ i : Finset.range dQ, |(Q.coeff i.1).eval x * ((k : ℝ) + 1) ^ i.1| :=
      (Finset.sum_attach (Finset.range dQ) _).symm
    calc |∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i|
        ≤ ∑ i ∈ Finset.range dQ, |(Q.coeff i).eval x * ((k : ℝ) + 1) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Finset.range dQ, |(Q.coeff i.1).eval x * ((k : ℝ) + 1) ^ i.1| := hsum_attach
      _ ≤ ∑ i : Finset.range dQ, Cs i * (1 + x) ^ EQ * ((k : ℝ) + 1) ^ (dQ - 1) := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have hi_lt : i.1 < dQ := Finset.mem_range.mp i.2
          have hdle : (Q.coeff i.1).natDegree ≤ EQ :=
            Finset.le_sup (f := fun j => (Q.coeff j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi_lt))
          have h1 : |(Q.coeff i.1).eval x| ≤ Cs i * (1 + x) ^ EQ :=
            le_trans (hCs i x hx) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hdle) (hCs0 i))
          have h2 : ((k : ℝ) + 1) ^ i.1 ≤ ((k : ℝ) + 1) ^ (dQ - 1) :=
            pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) (Nat.le_sub_one_of_lt hi_lt)
          exact mul_le_mul h1 h2 (by positivity) (mul_nonneg (hCs0 i) (by positivity))
      _ = (∑ i : Finset.range dQ, Cs i) * (1 + x) ^ EQ * ((k : ℝ) + 1) ^ (dQ - 1) := by
          rw [Finset.sum_mul, Finset.sum_mul]
  obtain ⟨C_Ql, hCQl0, hQl_ub⟩ := hQlow_ub
  let cPoly : ℕ → Polynomial ℝ := fun j =>
    ∑ i ∈ Finset.range (dQ + 1), Polynomial.C ((Q.coeff i).coeff j) * Polynomial.X ^ i
  have hQk_coeff : ∀ (k j : ℕ), (Qk k).coeff j = (((cPoly j).eval ((k : ℝ) + 1) : ℝ) : ℂ) := by
    intro k j
    dsimp [Qk, cPoly]
    rw [Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    simp only [liftPoly, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast; rfl
  have hQk_deg_le : ∀ k : ℕ, (Qk k).natDegree ≤ EQ := fun k =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hQk_coeff]
      have h0 : (cPoly j).eval ((k : ℝ) + 1) = 0 := by
        dsimp [cPoly]; rw [Polynomial.eval_finsetSum]
        apply Finset.sum_eq_zero; intro i hi
        have hdle : (Q.coeff i).natDegree ≤ EQ := Finset.le_sup (f := fun r => (Q.coeff r).natDegree) hi
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdle hj)]
      rw [h0, Complex.ofReal_zero]
  have hlc_lb : ∃ c_lc > 0, ∀ k : ℕ, c_lc ≤ ‖(Qk k).leadingCoeff‖ := by
    have hex_ne : (Finset.filter (fun j => cPoly j ≠ 0) (Finset.range (EQ + 1))).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : Qk 0 = 0 := by
        ext j
        rw [hQk_coeff, Polynomial.coeff_zero]
        by_cases hj : j ≤ EQ
        · have hcj : cPoly j = 0 := by
            by_contra hne
            have hmem : j ∈ Finset.filter (fun j => cPoly j ≠ 0) (Finset.range (EQ + 1)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
            rw [h] at hmem; exact Finset.notMem_empty j hmem
          simp [hcj]
        · have h1 : (Qk 0).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQk_deg_le 0) (by omega))
          rw [hQk_coeff] at h1; exact h1
      exact hQk_ne 0 h0
    let jMax := (Finset.filter (fun j => cPoly j ≠ 0) (Finset.range (EQ + 1))).max' hex_ne
    have hjMax_ne : cPoly jMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hex_ne)).2
    have hjMax_top : ∀ j, jMax < j → cPoly j = 0 := by
      intro j hj
      by_cases hjE : j ≤ EQ
      · by_contra hne
        have hle : j ≤ jMax := Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
        omega
      · ext i
        dsimp [cPoly]; rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero; intro r hr
        have hdle : (Q.coeff r).natDegree ≤ EQ := Finset.le_sup (f := fun s => (Q.coeff s).natDegree) hr
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q.coeff r).natDegree < j)]
    obtain ⟨K_real, c1, _, hc1, hcj_lb⟩ := real_poly_lb (cPoly jMax) hjMax_ne
    let K_lc : ℕ := Nat.ceil K_real + 1
    have hge_K : ∀ k : ℕ, K_lc ≤ k → c1 ≤ ‖(Qk k).leadingCoeff‖ := by
      intro k hk
      have hk_ge : K_real ≤ (k : ℝ) + 1 := by
        have h1 : K_real ≤ (Nat.ceil K_real : ℝ) := Nat.le_ceil K_real
        have h2 : (K_lc : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
        dsimp [K_lc] at h2; push_cast at h2; linarith
      have hval_ge : c1 ≤ |(cPoly jMax).eval ((k : ℝ) + 1)| := by
        have h1 := hcj_lb ((k : ℝ) + 1) hk_ge
        have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (cPoly jMax).natDegree :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
        nlinarith
      have hdeg_eq : (Qk k).natDegree = jMax := by
        apply le_antisymm
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
            rw [hQk_coeff, hjMax_top j hj, Polynomial.eval_zero, Complex.ofReal_zero]
        · apply Polynomial.le_natDegree_of_ne_zero; rw [hQk_coeff]; intro h0
          have : (cPoly jMax).eval ((k : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h0
          rw [this, abs_zero] at hval_ge; linarith
      rw [Polynomial.leadingCoeff, hdeg_eq, hQk_coeff, Complex.norm_real, Real.norm_eq_abs]; exact hval_ge
    let idx0 : Finset.range K_lc := ⟨0, Finset.mem_range.mpr (by dsimp [K_lc]; omega)⟩
    let c_fin : ℝ := (Finset.univ : Finset (Finset.range K_lc)).inf' ⟨idx0, Finset.mem_univ _⟩
      (fun k => ‖(Qk k.1).leadingCoeff‖)
    have hc_fin_pos : 0 < c_fin :=
      (Finset.lt_inf'_iff _).mpr fun k _ => norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hQk_ne k.1))
    refine ⟨min c1 c_fin, lt_min hc1 hc_fin_pos, fun k => ?_⟩
    by_cases hk : K_lc ≤ k
    · exact le_trans (min_le_left _ _) (hge_K k hk)
    · exact le_trans (min_le_right _ _) (Finset.inf'_le (fun r : Finset.range K_lc => ‖(Qk r.1).leadingCoeff‖)
        (Finset.mem_univ (⟨k, Finset.mem_range.mpr (lt_of_not_ge hk)⟩ : Finset.range K_lc)))
  obtain ⟨c_lc, hc_lc, hlc_ge⟩ := hlc_lb
  let R_start : ℝ := max 1 (max R_q R_D)
  let A_K : ℝ := (2 * C_Ql / c_q) * (2 : ℝ) ^ EQ + 2
  have hAK_pos : 0 < A_K := by dsimp [A_K]; positivity
  let K_fn : ℝ → ℕ := fun R => Nat.ceil ((2 * C_Ql / c_q) * (2 + R) ^ EQ) + 1
  have hK_le : ∀ R : ℝ, 1 ≤ R → (K_fn R : ℝ) ≤ A_K * (1 + R) ^ EQ := by
    intro R hR1
    have hpow : (2 + R) ^ EQ ≤ (2 : ℝ) ^ EQ * (1 + R) ^ EQ := by
      calc (2 + R) ^ EQ ≤ (2 * (1 + R)) ^ EQ := pow_le_pow_left₀ (by linarith) (by linarith) EQ
        _ = (2 : ℝ) ^ EQ * (1 + R) ^ EQ := mul_pow 2 (1 + R) EQ
    have hceil : (Nat.ceil ((2 * C_Ql / c_q) * (2 + R) ^ EQ) : ℝ) < (2 * C_Ql / c_q) * (2 + R) ^ EQ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1R : (1 : ℝ) ≤ (1 + R) ^ EQ := one_le_pow₀ (by linarith)
    dsimp [K_fn, A_K]; push_cast
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * C_Ql / c_q)
    nlinarith
  let B_δ : ℝ := 4 * ((EQ : ℝ) * A_K + 1)
  have hBδ_pos : 0 < B_δ := by dsimp [B_δ]; positivity
  let C_init : ℝ := C_N0 * (2 : ℝ) ^ N0.natDegree / c_D
  let C_head : ℝ := C_P * (2 : ℝ) ^ EP * (A_K ^ (dP + 1)) * (B_δ ^ EQ) / c_lc
  let C_tail : ℝ := 4 * C_P * (2 : ℝ) ^ EP / c_q
  let C_tot : ℝ := C_init + C_head + C_tail
  let M_tot : ℕ := max N0.natDegree (EP + EQ * (dP + 1 + EQ))
  let K_big : ℝ := (|C_tot| + 1) * (2 : ℝ) ^ M_tot * (((M_tot + 1).factorial : ℕ) : ℝ)
  let R : ℝ := max R_start (K_big + 1)
  have hR_ge : R_start ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR_ge
  have hRq : R_q ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge
  have hRD : R_D ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_ge
  have hRK : K_big < R := by linarith [le_max_right R_start (K_big + 1)]
  let KR : ℕ := K_fn R
  let roots : Finset ℂ := (Finset.range KR).biUnion fun k => (Qk k).roots.toFinset
  have hroots_card : roots.card ≤ KR * EQ :=
    le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum fun k _ =>
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) (hQk_deg_le k))) (by simp))
  obtain ⟨x, hxI, hx_avoid⟩ := exists_avoiding_roots_on_unit_interval R roots
  have hx0 : 0 ≤ x := by linarith [hxI.1]
  have h1x_le : 1 + x ≤ 2 * (1 + R) := by linarith [hxI.2]
  have h1R : (1 : ℝ) ≤ 1 + R := by linarith
  have hQ_tail : ∀ k : ℕ, KR ≤ k → (c_q / 2) * ((k : ℝ) + 1) ^ dQ ≤ |evalBiv Q x ((k : ℝ) + 1)| := by
    intro k hk
    have hq_ge : c_q ≤ |Q.leadingCoeff.eval x| := by
      have h1 := hq_lb x (le_trans hRq hxI.1)
      have h2 : (1 : ℝ) ≤ x ^ eTop := one_le_pow₀ (by linarith [hxI.1])
      nlinarith
    have hsp : evalBiv Q x ((k : ℝ) + 1) =
        Q.leadingCoeff.eval x * ((k : ℝ) + 1) ^ dQ +
        ∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i := by
      unfold evalBiv
      rw [Polynomial.eval_eq_sum_range' (n := dQ + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)),
        Finset.sum_range_succ, add_comm]
      simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom]; rfl
    have hlow : |∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i| ≤
        (c_q / 2) * ((k : ℝ) + 1) ^ dQ := by
      have h1 := hQl_ub x k hx0
      have hpow_x : (1 + x) ^ EQ ≤ (2 + R) ^ EQ := pow_le_pow_left₀ (by linarith) (by linarith [hxI.2]) EQ
      have hK_ge : (2 * C_Ql / c_q) * (2 + R) ^ EQ ≤ (k : ℝ) + 1 := by
        have ha := Nat.le_ceil ((2 * C_Ql / c_q) * (2 + R) ^ EQ)
        have hb : (KR : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
        dsimp [KR, K_fn] at hb; push_cast at hb; linarith
      have hpow_k : ((k : ℝ) + 1) ^ dQ = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (dQ - 1) := by
        conv_lhs => rw [show dQ = (dQ - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow_k, ← mul_assoc]
      calc |∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i|
          ≤ C_Ql * (2 + R) ^ EQ * ((k : ℝ) + 1) ^ (dQ - 1) :=
            le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_x hCQl0) (by positivity))
        _ ≤ (c_q / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (dQ - 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hK_ge' : 2 * C_Ql * (2 + R) ^ EQ / c_q ≤ (k : ℝ) + 1 := by linarith [show 2 * C_Ql * (2 + R) ^ EQ / c_q = (2 * C_Ql / c_q) * (2 + R) ^ EQ by ring]
            have hmul := (div_le_iff₀ hcq).mp hK_ge'; nlinarith
    rw [hsp]
    have htri := abs_sub_abs_le_abs_sub (Q.leadingCoeff.eval x * ((k : ℝ) + 1) ^ dQ)
      (-(∑ i ∈ Finset.range dQ, (Q.coeff i).eval x * ((k : ℝ) + 1) ^ i))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at htri
    nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ dQ by positivity]
  have hQ_head : ∀ k : ℕ, k < KR →
      c_lc / (B_δ * (1 + R) ^ EQ) ^ EQ ≤ ‖evalC Q (x : ℂ) ((k : ℂ) + 1)‖ := by
    intro k hk
    rw [← hQk_eval k (x : ℂ)]
    have hsplit : Qk k = Polynomial.C (Qk k).leadingCoeff * ((Qk k).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits (Qk k)).natDegree_eq_card_roots.symm).symm
    have hev_prod := congr_arg (fun r => r.eval (x : ℂ)) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev_prod
    have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m => by
      induction m using Multiset.induction_on with
      | empty => simp only [Multiset.prod_zero, norm_one, Multiset.map_zero]
      | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    rw [hev_prod, norm_mul, hnorm_prod, Multiset.map_map, Multiset.map_map]
    let δ : ℝ := 1 / (4 * ((roots.card : ℝ) + 1))
    have hden_δ : 0 < 4 * ((roots.card : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ (roots.card : ℝ) from Nat.cast_nonneg roots.card]
    have hδ_pos : 0 < δ := one_div_pos.mpr hden_δ
    have hδ_le1 : δ ≤ 1 := (div_le_one hden_δ).mpr (by linarith [show (0 : ℝ) ≤ (roots.card : ℝ) from Nat.cast_nonneg roots.card])
    have hδ_ge : 1 / (B_δ * (1 + R) ^ EQ) ≤ δ := by
      apply one_div_le_one_div_of_le hden_δ
      have hrc : (roots.card : ℝ) ≤ (KR : ℝ) * (EQ : ℝ) := by exact_mod_cast hroots_card
      have hKR := hK_le R hR1
      have h1Rpow : (1 : ℝ) ≤ (1 + R) ^ EQ := one_le_pow₀ (by linarith)
      dsimp [B_δ]
      nlinarith [show (0 : ℝ) ≤ (EQ : ℝ) from Nat.cast_nonneg EQ]
    have hprod_ge : δ ^ (Qk k).roots.card ≤ (((Qk k).roots.map fun r => ‖(x : ℂ) - r‖).prod) := by
      have hmult : ∀ m : Multiset ℂ, (∀ r ∈ m, δ ≤ ‖(x : ℂ) - r‖) →
          δ ^ m.card ≤ (m.map fun r => ‖(x : ℂ) - r‖).prod := fun m => by
        induction m using Multiset.induction_on with
        | empty => intro _; simp only [Multiset.card_zero, pow_zero, Multiset.map_zero, Multiset.prod_zero, le_refl]
        | cons a s ih =>
          intro hm; rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (hm a (Multiset.mem_cons_self a s))
            (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)) (pow_nonneg hδ_pos.le _) (le_trans hδ_pos.le (hm a (Multiset.mem_cons_self a s)))
      exact hmult _ fun r hr => hx_avoid r (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk, Multiset.mem_toFinset.mpr hr⟩)
    have hδ_pow : (1 / (B_δ * (1 + R) ^ EQ)) ^ EQ ≤ δ ^ (Qk k).roots.card :=
      le_trans (pow_le_pow_left₀ (by positivity) hδ_ge EQ)
        (pow_le_pow_of_le_one hδ_pos.le hδ_le1 (le_trans (Polynomial.card_roots' _) (hQk_deg_le k)))
    have hmap_eq : ((Qk k).roots.map ((norm ∘ Polynomial.eval (x : ℂ)) ∘ fun a => Polynomial.X - Polynomial.C a)) =
        ((Qk k).roots.map fun r => ‖(x : ℂ) - r‖) := by
      congr 1; funext r; simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hmap_eq]
    calc c_lc / (B_δ * (1 + R) ^ EQ) ^ EQ
        = c_lc * (1 / (B_δ * (1 + R) ^ EQ)) ^ EQ := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ ‖(Qk k).leadingCoeff‖ * (((Qk k).roots.map fun r => ‖(x : ℂ) - r‖).prod) :=
          mul_le_mul (hlc_ge k) (le_trans hδ_pow hprod_ge) (by positivity) (norm_nonneg _)
  have hx_Ω : (x : ℂ) ∈ ({z : ℂ | (liftPoly Q.leadingCoeff).eval z = 0} ∪
      {z | (liftPoly D0).eval z = 0} ∪ ⋃ k : ℕ, {z | evalC Q z ((k : ℂ) + 1) = 0})ᶜ := by
    rintro ((hq | hD) | hQ_mem)
    · dsimp at hq; rw [liftPoly_eval_real] at hq
      have h1 := hq_lb x (le_trans hRq hxI.1)
      rw [Complex.ofReal_eq_zero.mp hq, abs_zero] at h1
      have : (0 : ℝ) < c_q * x ^ eTop := mul_pos hcq (pow_pos (by linarith [hxI.1]) _)
      linarith
    · dsimp at hD; rw [liftPoly_eval_real] at hD
      have h1 := hD_lb x (le_trans hRD hxI.1)
      rw [Complex.ofReal_eq_zero.mp hD, abs_zero] at h1
      have : (0 : ℝ) < c_D * x ^ D0.natDegree := mul_pos hcD (pow_pos (by linarith [hxI.1]) _)
      linarith
    · rcases Set.mem_iUnion.mp hQ_mem with ⟨k, hk⟩; dsimp at hk
      by_cases hkK : k < KR
      · have h1 := hQ_head k hkK; rw [hk, norm_zero] at h1
        have : (0 : ℝ) < c_lc / (B_δ * (1 + R) ^ EQ) ^ EQ := by positivity
        linarith
      · have h1 := hQ_tail k (le_of_not_gt hkK)
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real] at hk
        rw [Complex.ofReal_eq_zero.mp hk, abs_zero] at h1
        have : (0 : ℝ) < (c_q / 2) * ((k : ℝ) + 1) ^ dQ := by positivity
        linarith
  have hInit : ‖(liftPoly N0).eval (x : ℂ) / (liftPoly D0).eval (x : ℂ)‖ ≤ C_init * (1 + R) ^ M_tot := by
    rw [liftPoly_eval_real, liftPoly_eval_real, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hnum : |N0.eval x| ≤ C_N0 * (2 : ℝ) ^ N0.natDegree * (1 + R) ^ N0.natDegree := by
      calc |N0.eval x| ≤ C_N0 * (1 + x) ^ N0.natDegree := hN0_ub x hx0
        _ ≤ C_N0 * ((2 * (1 + R)) ^ N0.natDegree) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1x_le _) hCN0
        _ = C_N0 * (2 : ℝ) ^ N0.natDegree * (1 + R) ^ N0.natDegree := by rw [mul_pow]; ring
    have hden : c_D ≤ |D0.eval x| := by
      have h1 := hD_lb x (le_trans hRD hxI.1)
      have h2 : (1 : ℝ) ≤ x ^ D0.natDegree := one_le_pow₀ (by linarith [hxI.1])
      nlinarith
    calc |N0.eval x| / |D0.eval x|
        ≤ (C_N0 * (2 : ℝ) ^ N0.natDegree * (1 + R) ^ N0.natDegree) / c_D := div_le_div₀ (by positivity) hnum hcD hden
      _ = C_init * (1 + R) ^ N0.natDegree := by dsimp [C_init]; ring
      _ ≤ C_init * (1 + R) ^ M_tot :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1R (le_max_left _ _)) (by dsimp [C_init]; positivity)
  have hHead : ‖∑ k ∈ Finset.range KR, evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)‖ ≤
      C_head * (1 + R) ^ M_tot := by
    have hterm : ∀ k ∈ Finset.range KR,
        ‖evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)‖ ≤
          (C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (B_δ ^ EQ) / c_lc) * (1 + R) ^ (EP + EQ * (dP + EQ)) := by
      intro k hk
      have hklt : k < KR := Finset.mem_range.mp hk
      rw [norm_div]
      have hnum : ‖evalC P (x : ℂ) ((k : ℂ) + 1)‖ ≤
          C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (1 + R) ^ (EP + EQ * dP) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add, evalC_real,
          Complex.norm_real, Real.norm_eq_abs]
        have h2 : (1 + x) ^ EP ≤ (2 : ℝ) ^ EP * (1 + R) ^ EP := by
          calc (1 + x) ^ EP ≤ (2 * (1 + R)) ^ EP := pow_le_pow_left₀ (by linarith) h1x_le EP
            _ = (2 : ℝ) ^ EP * (1 + R) ^ EP := mul_pow 2 (1 + R) EP
        have hk_le : (k : ℝ) + 1 ≤ A_K * (1 + R) ^ EQ :=
          le_trans (by exact_mod_cast hklt) (hK_le R hR1)
        have h3 : ((k : ℝ) + 1) ^ dP ≤ A_K ^ dP * (1 + R) ^ (EQ * dP) := by
          calc ((k : ℝ) + 1) ^ dP ≤ (A_K * (1 + R) ^ EQ) ^ dP := pow_le_pow_left₀ (by positivity) hk_le dP
            _ = A_K ^ dP * (1 + R) ^ (EQ * dP) := by rw [mul_pow, ← pow_mul]
        calc |evalBiv P x ((k : ℝ) + 1)|
            ≤ C_P * ((2 : ℝ) ^ EP * (1 + R) ^ EP) * (A_K ^ dP * (1 + R) ^ (EQ * dP)) :=
              le_trans (hP_ub x k hx0) (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCP0) h3 (by positivity) (by positivity))
          _ = C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (1 + R) ^ (EP + EQ * dP) := by rw [pow_add]; ring
      calc ‖evalC P (x : ℂ) ((k : ℂ) + 1)‖ / ‖evalC Q (x : ℂ) ((k : ℂ) + 1)‖
          ≤ (C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (1 + R) ^ (EP + EQ * dP)) / (c_lc / (B_δ * (1 + R) ^ EQ) ^ EQ) :=
            div_le_div₀ (by positivity) hnum (by positivity) (hQ_head k hklt)
        _ = (C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (B_δ ^ EQ) / c_lc) * (1 + R) ^ (EP + EQ * (dP + EQ)) := by
            rw [mul_pow, ← pow_mul, div_div_eq_mul_div]
            have : (1 + R) ^ (EP + EQ * (dP + EQ)) = (1 + R) ^ (EP + EQ * dP) * (1 + R) ^ (EQ * EQ) := by
              rw [← pow_add]; congr 1; ring
            rw [this]; ring
    calc ‖∑ k ∈ Finset.range KR, evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)‖
        ≤ ∑ _k ∈ Finset.range KR, (C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (B_δ ^ EQ) / c_lc) *
            (1 + R) ^ (EP + EQ * (dP + EQ)) := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
      _ ≤ (A_K * (1 + R) ^ EQ) * ((C_P * (2 : ℝ) ^ EP * (A_K ^ dP) * (B_δ ^ EQ) / c_lc) *
            (1 + R) ^ (EP + EQ * (dP + EQ))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hK_le R hR1) (by positivity)
      _ = C_head * (1 + R) ^ (EP + EQ * (dP + 1 + EQ)) := by
          dsimp [C_head]
          have hpow1 : A_K ^ (dP + 1) = A_K * A_K ^ dP := pow_succ' _ _
          have hpow2 : (1 + R) ^ (EP + EQ * (dP + 1 + EQ)) = (1 + R) ^ EQ * (1 + R) ^ (EP + EQ * (dP + EQ)) := by
            rw [← pow_add]; congr 1; ring
          rw [hpow1, hpow2]; ring
      _ ≤ C_head * (1 + R) ^ M_tot :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1R (le_max_right _ _)) (by dsimp [C_head]; positivity)
  have hterm_t : ∀ j : ℕ,
      ‖evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)‖ ≤
        (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) * ((1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2) := by
    intro j
    rw [norm_div, ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      evalC_real, evalC_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpow_x : (1 + x) ^ EP ≤ (2 : ℝ) ^ EP * (1 + R) ^ EP := by
      calc (1 + x) ^ EP ≤ (2 * (1 + R)) ^ EP := pow_le_pow_left₀ (by linarith) h1x_le EP
        _ = (2 : ℝ) ^ EP * (1 + R) ^ EP := mul_pow 2 (1 + R) EP
    have hk1 : (1 : ℝ) ≤ ((KR + j : ℕ) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ ((KR + j : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hpow_k : (((KR + j : ℕ) : ℝ) + 1) ^ dP / (((KR + j : ℕ) : ℝ) + 1) ^ dQ ≤
        1 / (((KR + j : ℕ) : ℝ) + 1) ^ 2 := by
      have hp : (((KR + j : ℕ) : ℝ) + 1) ^ (dP + 2) ≤ (((KR + j : ℕ) : ℝ) + 1) ^ dQ := pow_le_pow_right₀ hk1 hgap
      rw [pow_add] at hp; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc |evalBiv P x (((KR + j : ℕ) : ℝ) + 1)| / |evalBiv Q x (((KR + j : ℕ) : ℝ) + 1)|
        ≤ (C_P * ((2 : ℝ) ^ EP * (1 + R) ^ EP) * (((KR + j : ℕ) : ℝ) + 1) ^ dP) /
          ((c_q / 2) * (((KR + j : ℕ) : ℝ) + 1) ^ dQ) :=
          div_le_div₀ (by positivity)
            (le_trans (hP_ub x (KR + j) hx0) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_x hCP0) (by positivity)))
            (by positivity) (hQ_tail (KR + j) (Nat.le_add_right KR j))
      _ = (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) *
          ((((KR + j : ℕ) : ℝ) + 1) ^ dP / (((KR + j : ℕ) : ℝ) + 1) ^ dQ) := by ring
      _ ≤ (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) * ((1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_k (by positivity)
  have hsumm_inv := summable_one_div_sq_shift KR
  have hsumm_t : Summable (fun j : ℕ =>
      evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)) :=
    Summable.of_norm_bounded (hsumm_inv.mul_left _) hterm_t
  have htsum_inv_le : ∑' j : ℕ, (1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2 ≤ 2 := by
    refine le_of_tendsto hsumm_inv.hasSum.tendsto_sum_nat (eventually_atTop.2 ⟨0, fun m _ => ?_⟩)
    calc ∑ j ∈ Finset.range m, (1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le (by positivity) (by
            have : (j : ℝ) + 1 ≤ ((KR + j : ℕ) : ℝ) + 1 := by push_cast; linarith [show (0 : ℝ) ≤ (KR : ℝ) from Nat.cast_nonneg KR]
            nlinarith [show (0 : ℝ) < (j : ℝ) + 1 by positivity])
      _ ≤ 2 := by
          cases m with
          | zero => simp
          | succ m =>
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_add, one_pow, div_one]
            have htel : ∑ j ∈ Finset.range m, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
              calc ∑ j ∈ Finset.range m, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2
                  ≤ ∑ j ∈ Finset.range m, ((1 : ℝ) / ((j : ℝ) + 1) - (1 : ℝ) / ((j : ℝ) + 2)) :=
                    Finset.sum_le_sum fun j _ => by
                      rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
                      have h1 : (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
                        one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j])
                      have h2 : (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
                          1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
                        field_simp [(show (j : ℝ) + 1 ≠ 0 by positivity), (show (j : ℝ) + 2 ≠ 0 by positivity)]; ring
                      linarith
                _ = 1 - 1 / ((m : ℝ) + 1) := by
                    have htel_id : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1 : ℝ) / ((j : ℝ) + 1) - (1 : ℝ) / ((j : ℝ) + 2)) =
                        1 - 1 / ((n : ℝ) + 1) := fun n => by
                      induction n with
                      | zero => simp
                      | succ r ihr =>
                        rw [Finset.sum_range_succ, ihr]
                        have hr2 : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
                        rw [hr2]; ring
                    exact htel_id m
                _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
            linarith
  have hTail : ‖∑' j : ℕ, evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)‖ ≤
      C_tail * (1 + R) ^ M_tot := by
    calc ‖∑' j : ℕ, evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)‖
        ≤ ∑' j : ℕ, ‖evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)‖ :=
          norm_tsum_le_tsum_norm hsumm_t.norm
      _ ≤ ∑' j : ℕ, (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) * ((1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2) :=
          Summable.tsum_le_tsum hterm_t hsumm_t.norm (hsumm_inv.mul_left _)
      _ = (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) * ∑' j : ℕ, (1 : ℝ) / (((KR + j : ℕ) : ℝ) + 1) ^ 2 :=
          tsum_mul_left
      _ ≤ (2 * C_P * (2 : ℝ) ^ EP / c_q * (1 + R) ^ EP) * 2 :=
          mul_le_mul_of_nonneg_left htsum_inv_le (by positivity)
      _ = C_tail * (1 + R) ^ EP := by dsimp [C_tail]; ring
      _ ≤ C_tail * (1 + R) ^ M_tot :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1R (le_trans (Nat.le_add_right _ _) (le_max_right _ _)))
            (by dsimp [C_tail]; positivity)
  have hsumm_all : Summable (fun k : ℕ => evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)) := by
    rw [← summable_nat_add_iff KR]
    exact hsumm_t.congr fun j => by rw [add_comm KR j]
  have hFC_le : ‖(liftPoly N0).eval (x : ℂ) / (liftPoly D0).eval (x : ℂ) +
      ∑' k : ℕ, evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)‖ ≤ C_tot * (1 + R) ^ M_tot := by
    rw [← hsumm_all.sum_add_tsum_nat_add KR]
    have hcomm : (∑' j : ℕ, evalC P (x : ℂ) (((j + KR : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((j + KR : ℕ) : ℂ) + 1)) =
        ∑' j : ℕ, evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) :=
      tsum_congr fun j => by rw [add_comm j KR]
    rw [hcomm]
    calc _ ≤ ‖(liftPoly N0).eval (x : ℂ) / (liftPoly D0).eval (x : ℂ)‖ +
            (‖∑ k ∈ Finset.range KR, evalC P (x : ℂ) ((k : ℂ) + 1) / evalC Q (x : ℂ) ((k : ℂ) + 1)‖ +
             ‖∑' j : ℕ, evalC P (x : ℂ) (((KR + j : ℕ) : ℂ) + 1) / evalC Q (x : ℂ) (((KR + j : ℕ) : ℂ) + 1)‖) :=
            le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ C_init * (1 + R) ^ M_tot + (C_head * (1 + R) ^ M_tot + C_tail * (1 + R) ^ M_tot) :=
            add_le_add hInit (add_le_add hHead hTail)
      _ = C_tot * (1 + R) ^ M_tot := by dsimp [C_tot]; ring
  have heq := hFC_eq_exp (x : ℂ) hx_Ω
  rw [heq, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] at hFC_le
  have hexp_ge : Real.exp R ≤ Real.exp x := Real.exp_le_exp.mpr hxI.1
  have h1R2 : 1 + R ≤ 2 * R := by linarith
  have hpow : (1 + R) ^ M_tot ≤ (2 : ℝ) ^ M_tot * R ^ M_tot := by
    calc (1 + R) ^ M_tot ≤ (2 * R) ^ M_tot := pow_le_pow_left₀ (by linarith) h1R2 M_tot
      _ = (2 : ℝ) ^ M_tot * R ^ M_tot := mul_pow 2 R M_tot
  have hC : C_tot * (1 + R) ^ M_tot ≤ (|C_tot| + 1) * ((2 : ℝ) ^ M_tot * R ^ M_tot) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_tot]) (by positivity))
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hexp_lb : R ^ (M_tot + 1) / (((M_tot + 1).factorial : ℕ) : ℝ) ≤ Real.exp R :=
    Real.pow_div_factorial_le_exp R (by linarith) (M_tot + 1)
  have hfac_pos : (0 : ℝ) < (((M_tot + 1).factorial : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hlt : (|C_tot| + 1) * ((2 : ℝ) ^ M_tot * R ^ M_tot) <
      R ^ (M_tot + 1) / (((M_tot + 1).factorial : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hfac_pos, pow_succ]
    have hmul : K_big * R ^ M_tot < R * R ^ M_tot := mul_lt_mul_of_pos_right hRK (by positivity)
    dsimp [K_big] at hmul; linarith
  linarith

-- ============================================================================
-- 1. Main Theorem (Lead 2, Whole Class A):
--    Arbitrary Counter-Driven Additive Rational System Cannot Reach exp(x)
-- ============================================================================

/-- **Stage 6d Main Theorem (Whole Class A — Counter-Driven Additive)**:
For ANY bivariate rational function `P(x, b) / Q(x, b)` with `P, Q ∈ ℝ[x][b]` (`Q ≠ 0`),
ANY rational starting value `a0(x) = N0(x) / D0(x)` (`D0 ≠ 0`), and ANY non-empty open
interval `(u, v)`, if `D0(x) ≠ 0` and `Q(x, k + 1) ≠ 0` along every orbit `k : ℕ`
(orbit-only pole hypothesis), then the 2-variable system `(a', b') = (a + P(x, b)/Q(x, b), b + 1)`
starting at `(a0(x), 1)` CANNOT have its first coordinate converge to `exp(x)` on `(u, v)`. -/
theorem coupled2_additive_arbitrary_rat_cannot_reach_exp
    (P Q : BivPoly) (hQ : Q ≠ 0)
    (N0 D0 : Polynomial ℝ) (hD0_ne : D0 ≠ 0)
    (u v : ℝ) (huv : u < v)
    (hD0 : ∀ x ∈ Set.Ioo u v, D0.eval x ≠ 0)
    (hQorb : ∀ x ∈ Set.Ioo u v, ∀ k : ℕ, evalBiv Q x ((k : ℝ) + 1) ≠ 0)
    (hconv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m : ℕ =>
        (iter2 (fun s : ℝ × ℝ => (s.1 + evalBiv P x s.2 / evalBiv Q x s.2, s.2 + 1))
          m (N0.eval x / D0.eval x, (1 : ℝ))).1)
        atTop (𝓝 (Real.exp x))) :
    False := by
  have hstate : ∀ (x : ℝ) (m : ℕ),
      iter2 (fun s : ℝ × ℝ => (s.1 + evalBiv P x s.2 / evalBiv Q x s.2, s.2 + 1))
        m (N0.eval x / D0.eval x, (1 : ℝ)) =
      (N0.eval x / D0.eval x + ∑ k ∈ Finset.range m, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1),
       (m : ℝ) + 1) := by
    intro x m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih, Finset.sum_range_succ, Nat.cast_succ]
      ext <;> ring
  have hsum_conv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1))
        atTop (𝓝 (Real.exp x - N0.eval x / D0.eval x)) := by
    intro x hx
    have h1 := hconv x hx
    simp_rw [hstate] at h1
    have h2 := h1.sub tendsto_const_nhds (b := N0.eval x / D0.eval x)
    exact h2.congr fun m => by ring
  rcases deg_k_gap_of_additive_conv P Q hQ u v huv (fun x hx => ⟨_, hsum_conv x hx⟩) with hP0 | hgap
  · have hrat : ∀ x ∈ Set.Ioo u v, D0.eval x * Real.exp x - N0.eval x = 0 := by
      intro x hx
      have h0 : ∀ m : ℕ, ∑ k ∈ Finset.range m, evalBiv P x ((k : ℝ) + 1) / evalBiv Q x ((k : ℝ) + 1) = 0 := by
        intro m; apply Finset.sum_eq_zero; intro k _
        simp [hP0, evalBiv]
      have heq0 : Real.exp x - N0.eval x / D0.eval x = 0 :=
        tendsto_nhds_unique (hsum_conv x hx) (tendsto_const_nhds.congr fun m => (h0 m).symm)
      have hD := hD0 x hx
      have : Real.exp x = N0.eval x / D0.eval x := sub_eq_zero.mp heq0
      rw [this, mul_div_cancel₀ _ hD, sub_self]
    let E : Polynomial (Polynomial ℝ) := Polynomial.C (-N0) + Polynomial.C D0 * Polynomial.X
    have hE_ne : E ≠ 0 := by
      intro h0
      have hcoeff1 : E.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
      simp [E] at hcoeff1
      exact hD0_ne hcoeff1
    exact no_alg_exp u v huv ⟨E, hE_ne, fun x hx => by
      have h1 := hrat x hx
      simp [E]
      linarith⟩
  · have hFC_eq_exp := additive_analytic_eq_exp P Q hQ N0 D0 hD0_ne u v huv hgap hD0 hQorb hsum_conv
    exact additive_growth_contradiction P Q hQ N0 D0 hD0_ne u v huv hgap hQorb hFC_eq_exp

-- ============================================================================
-- 2. Lead 1: Skew-Product Functional Equation Obstruction
-- ============================================================================

/-- **Lead 1a (Rank-1 / a-independent skew product)**:
If `L : ℝ → ℝ` satisfies `L (h b) = L b` for all `b ∈ J`, `h` maps `J` into `J`,
`L` is continuous at `b*`, and `h^n(b) → b*` for every `b ∈ J`, then `L` is constant on `J`. -/
theorem skew_indep_attracting_const (h L : ℝ → ℝ) (J : Set ℝ) (bstar : ℝ)
    (hinv : ∀ b ∈ J, L (h b) = L b)
    (hclosed : ∀ b ∈ J, h b ∈ J)
    (hcont : ContinuousAt L bstar)
    (hatt : ∀ b ∈ J, Tendsto (fun n => h^[n] b) atTop (𝓝 bstar)) :
    ∀ b ∈ J, L b = L bstar := by
  intro b hb
  have hconst : ∀ n : ℕ, L (h^[n] b) = L b := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmem : h^[n] b ∈ J := by
        clear ih
        induction n with
        | zero => exact hb
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hclosed _ ihm
      rw [hinv _ hmem, ih]
  have hlim : Tendsto (fun n => L (h^[n] b)) atTop (𝓝 (L bstar)) :=
    hcont.tendsto.comp (hatt b hb)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hconst n).symm) hlim

end OperatorMapStage6d
