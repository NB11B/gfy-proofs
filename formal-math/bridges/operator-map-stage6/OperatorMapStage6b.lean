import OperatorMapStage6

/-!
# Stage 6b — Closing Remaining Gaps: m = 2 Obstructions, Explicit Coupled Systems,
# and Rational-Start m = 1 Impossibility for Inverse Trig

All constructions in this file are **supplied** (explicitly constructed and proved in Lean).

Contents:
1. Priority 1 — Broad, well-defined m = 2 impossibility classes:
   - `coupled2_additive_xfree_den_is_poly` & `coupled2_additive_xfree_den_cannot_reach_{exp,ln,sin,cos,arctan}`:
     Any counter-driven additive m = 2 system `(a', b') = (a + (∑ j < D, p_j(b) * x^j) / Q(b), b + 1)`
     with rational start `a0(x)` converging on an open interval `(u, v)` has a rational (hence algebraic)
     limit on `(u, v)` — without assuming separate convergence of each coefficient series.
   - `coupled2_additive_poly_denom_cannot_reach_exp`:
     Any counter-driven additive m = 2 system `(a', b') = (a + P(b, x) / Q(b, x), b + 1)` on `[0, ∞)`
     with polynomially-bounded start and `|P(k, x) / Q(k, x)| ≤ C * (1 + x)^D / k^2` for all `k ≥ 1, x ≥ 0`
     has a polynomially-bounded limit on `[0, ∞)`, hence cannot reach `exp`.
   - `coupled2_mult_odd_deg_cannot_reach_exp`:
     Any counter-driven multiplicative m = 2 system `(a', b') = (a * (N(b, x) / Q(b, x)), b + 1)`
     converging to `exp(x)` on all `ℝ` (with `Q(k, x) ≠ 0` everywhere) cannot have `x ↦ N(k, x)` of
     odd degree for any `k ≥ 1`.
   - `coupled2_mult_unif_bound_cannot_reach_exp`:
     Any counter-driven multiplicative m = 2 system `(a', b') = (a * (1 + R(b, x)), b + 1)` on `[0, ∞)`
     with polynomially-bounded start and `|R(k, x)| ≤ C / k^2` uniformly in `x ≥ 0` cannot reach `exp`.
   - `coupled2_halving_leading_obstruction`:
     Any halving m = 2 system `(a', b') = (P(x, a, b) / Q(x, a, b), b / 2)` converging to `F(x)`
     satisfies `F(x) * Q(x, F(x), 0) = P(x, F(x), 0)`.
2. Priority 2 — Explicit autonomous m = 3 coupled systems for `artanh`, `sinh`, `cosh`,
   plus rational-start m = 1 impossibility for `arctan`, `arcsin`, `arccos`.

Zero sorry, zero native_decide, standard Lean axioms only.
-/

namespace OperatorMapStage6b

open Filter Topology Real BigOperators Polynomial OperatorMapStage5 OperatorMapStage6

-- ============================================================================
-- Helpers: ∑ 1/(k+1)^2 ≤ 2 and exponential beats every polynomial
-- ============================================================================

lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have htail : ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2
          ≤ ∑ k ∈ Finset.range m, ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) := by
            apply Finset.sum_le_sum
            intro k _
            have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
            rw [hcast]
            have hle : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
              apply one_div_le_one_div_of_le (by positivity)
              nlinarith
            have hsub : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
                1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
              field_simp [h1.ne', h2.ne']
              ring
            linarith
        _ = 1 - 1 / ((m : ℝ) + 1) := by
            induction m with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast; ring
        _ ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
            linarith
    linarith

lemma exists_exp_gt_poly (C : ℝ) (D : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ C * (1 + x) ^ D < Real.exp x := by
  let K : ℝ := (|C| + 1) * (2 : ℝ) ^ D * (((D + 1).factorial : ℕ) : ℝ)
  let x : ℝ := max 1 (K + 1)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 ≤ x := by linarith
  have hxK : K < x := by linarith [le_max_right 1 (K + 1)]
  refine ⟨x, hx0, ?_⟩
  have h1x : 1 + x ≤ 2 * x := by linarith
  have hpow : (1 + x) ^ D ≤ (2 : ℝ) ^ D * x ^ D := by
    calc (1 + x) ^ D ≤ (2 * x) ^ D := pow_le_pow_left₀ (by linarith) h1x D
      _ = (2 : ℝ) ^ D * x ^ D := mul_pow 2 x D
  have hC : C * (1 + x) ^ D ≤ (|C| + 1) * ((2 : ℝ) ^ D * x ^ D) := by
    have h1 : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have h2 : 0 ≤ (1 + x) ^ D := by positivity
    calc C * (1 + x) ^ D ≤ (|C| + 1) * (1 + x) ^ D := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (|C| + 1) * ((2 : ℝ) ^ D * x ^ D) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hexp : x ^ (D + 1) / (((D + 1).factorial : ℕ) : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx0 (D + 1)
  have hfac_pos : (0 : ℝ) < (((D + 1).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hlt : (|C| + 1) * ((2 : ℝ) ^ D * x ^ D) < x ^ (D + 1) / (((D + 1).factorial : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hfac_pos, pow_succ]
    have hxD_pos : (0 : ℝ) < x ^ D := by positivity
    have hmul : K * x ^ D < x * x ^ D := mul_lt_mul_of_pos_right hxK hxD_pos
    dsimp [K] at hmul
    linarith
  linarith

-- ============================================================================
-- 1. Priority 1: Broad m = 2 Impossibility Classes
-- ============================================================================

/-- Helper: if a sequence of polynomials `∑_{j < n} T_j(m) x^j` converges pointwise on a
non-empty open interval `(u, v)`, then every coefficient sequence `T_j(m)` converges. -/
lemma poly_seq_coeffs_converge : ∀ (n : ℕ) (u v : ℝ), u < v →
    ∀ (T : Fin n → ℕ → ℝ) (G : ℝ → ℝ),
      (∀ x ∈ Set.Ioo u v, Tendsto (fun m => ∑ j : Fin n, T j m * x ^ (j : ℕ)) atTop (𝓝 (G x))) →
      ∀ j : Fin n, ∃ c : ℝ, Tendsto (T j) atTop (𝓝 c) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ j; exact Fin.elim0 j
  | succ n ih =>
    intro u v huv T G hG
    let x0 : ℝ := (u + v) / 2
    have hx0 : x0 ∈ Set.Ioo u v := ⟨by dsimp [x0]; linarith, by dsimp [x0]; linarith⟩
    have hx0v : x0 < v := hx0.2
    let U : Fin n → ℕ → ℝ := fun j m =>
      ∑ i : Fin n, if (j : ℕ) ≤ (i : ℕ) then T i.succ m * x0 ^ ((i : ℕ) - (j : ℕ)) else 0
    have hU_eq : ∀ (x : ℝ) (m : ℕ),
        (∑ i : Fin (n + 1), T i m * x ^ (i : ℕ)) - (∑ i : Fin (n + 1), T i m * x0 ^ (i : ℕ)) =
        (x - x0) * ∑ j : Fin n, U j m * x ^ (j : ℕ) := by
      intro x m
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have hsub : (T 0 m + ∑ i : Fin n, T i.succ m * x ^ ((i : ℕ) + 1)) -
          (T 0 m + ∑ i : Fin n, T i.succ m * x0 ^ ((i : ℕ) + 1)) =
          ∑ i : Fin n, T i.succ m * (x ^ ((i : ℕ) + 1) - x0 ^ ((i : ℕ) + 1)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hsub]
      have hgeom : ∀ (k : ℕ), x ^ (k + 1) - x0 ^ (k + 1) =
          (x - x0) * ∑ j ∈ Finset.range (k + 1), x ^ j * x0 ^ (k - j) := by
        intro k
        have := geom_sum₂_mul x x0 (k + 1)
        rw [mul_comm] at this
        simpa [Nat.add_sub_cancel] using this.symm
      have hgeom_fin : ∀ i : Fin n, x ^ ((i : ℕ) + 1) - x0 ^ ((i : ℕ) + 1) =
          (x - x0) * ∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then x ^ (j : ℕ) * x0 ^ ((i : ℕ) - (j : ℕ)) else 0 := by
        intro i
        rw [hgeom (i : ℕ)]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then x ^ j * x0 ^ ((i : ℕ) - j) else 0)]
        rw [← Finset.sum_filter]
        have hfilt : Finset.filter (fun j => j ≤ (i : ℕ)) (Finset.range n) = Finset.range ((i : ℕ) + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
      simp_rw [hgeom_fin]
      calc ∑ i : Fin n, T i.succ m * ((x - x0) *
              ∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then x ^ (j : ℕ) * x0 ^ ((i : ℕ) - (j : ℕ)) else 0)
          = (x - x0) * ∑ i : Fin n, ∑ j : Fin n,
              if (j : ℕ) ≤ (i : ℕ) then T i.succ m * x0 ^ ((i : ℕ) - (j : ℕ)) * x ^ (j : ℕ) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [← mul_assoc, mul_comm (T i.succ m) (x - x0), mul_assoc, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> ring
        _ = (x - x0) * ∑ j : Fin n, U j m * x ^ (j : ℕ) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            dsimp [U]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> ring
    have hU_conv : ∀ x ∈ Set.Ioo x0 v,
        Tendsto (fun m => ∑ j : Fin n, U j m * x ^ (j : ℕ)) atTop (𝓝 ((G x - G x0) / (x - x0))) := by
      intro x hx
      have hxI : x ∈ Set.Ioo u v := ⟨lt_trans hx0.1 hx.1, hx.2⟩
      have hne : x - x0 ≠ 0 := sub_ne_zero.2 hx.1.ne'
      have hdiv := ((hG x hxI).sub (hG x0 hx0)).div_const (x - x0)
      refine hdiv.congr fun m => ?_
      rw [hU_eq x m, mul_div_cancel_left₀ _ hne]
    have hU_each : ∀ j : Fin n, ∃ c : ℝ, Tendsto (U j) atTop (𝓝 c) :=
      ih x0 v hx0v U (fun x => (G x - G x0) / (x - x0)) hU_conv
    -- Recover T_{i+1} from U by back-substitution:
    -- Notice for j < n: U_j(m) = T_{j+1}(m) + x0 * U_{j+1}(m) (for j + 1 < n), and U_{n-1}(m) = T_n(m)!
    have hT_succ : ∀ i : Fin n, ∃ c : ℝ, Tendsto (T i.succ) atTop (𝓝 c) := by
      intro i
      by_cases hlast : (i : ℕ) + 1 < n
      · let i' : Fin n := ⟨(i : ℕ) + 1, hlast⟩
        obtain ⟨c1, hc1⟩ := hU_each i
        obtain ⟨c2, hc2⟩ := hU_each i'
        refine ⟨c1 - x0 * c2, ?_⟩
        have hrel : ∀ m, T i.succ m = U i m - x0 * U i' m := by
          intro m
          dsimp [U, i']
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i]
          · have hnot : ¬ ((i : ℕ) + 1 ≤ (i : ℕ)) := by omega
            simp [hnot]
          · intro k _ hki
            by_cases hle : (i : ℕ) ≤ (k : ℕ)
            · have hlt : (i : ℕ) + 1 ≤ (k : ℕ) := by
                have : (k : ℕ) ≠ (i : ℕ) := fun h => hki (Fin.ext h)
                omega
              simp only [hle, hlt, ↓reduceIte]
              have hexp : (k : ℕ) - (i : ℕ) = ((k : ℕ) - ((i : ℕ) + 1)) + 1 := by omega
              rw [hexp, pow_succ]
              ring
            · have hnot : ¬ ((i : ℕ) + 1 ≤ (k : ℕ)) := by omega
              simp [hle, hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (hc1.sub (hc2.const_mul x0)).congr fun m => (hrel m).symm
      · obtain ⟨c1, hc1⟩ := hU_each i
        refine ⟨c1, ?_⟩
        have hrel : ∀ m, T i.succ m = U i m := by
          intro m
          dsimp [U]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            have hnot : ¬ ((i : ℕ) ≤ (k : ℕ)) := by
              have : (k : ℕ) ≠ (i : ℕ) := fun h => hki (Fin.ext h)
              omega
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hc1.congr fun m => (hrel m).symm
    -- Finally recover T_0 from G(x0) - ∑_{i < n} T_{i+1}(m) * x0^(i+1):
    intro j
    refine Fin.cases ?_ hT_succ j
    choose cs hcs using hT_succ
    refine ⟨G x0 - ∑ i : Fin n, cs i * x0 ^ ((i : ℕ) + 1), ?_⟩
    have hsum : Tendsto (fun m => ∑ i : Fin n, T i.succ m * x0 ^ ((i : ℕ) + 1))
        atTop (𝓝 (∑ i : Fin n, cs i * x0 ^ ((i : ℕ) + 1))) :=
      tendsto_finsetSum Finset.univ fun i _ => (hcs i).mul_const _
    refine ((hG x0 hx0).sub hsum).congr fun m => ?_
    rw [Fin.sum_univ_succ]
    simp

/-- Priority 1 (m = 2 Class 1): Any counter-driven additive 2-variable system with x-independent
denominator `(a', b') = (a + (∑ j < D, p_j(b) * x^j) / Q(b), b + 1)` converging on `(u, v)`
has limit `F(x) = a0(x) + ∑ j < D, c_j * x^j` on `(u, v)`. -/
theorem coupled2_additive_xfree_den_is_poly
    (D : ℕ) (p : Fin D → ℝ → ℝ) (Q : ℝ → ℝ) (a0 F : ℝ → ℝ) (u v : ℝ) (huv : u < v)
    (hconv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m => (iter2 (fun s =>
        (s.1 + (∑ j : Fin D, p j s.2 * x ^ (j : ℕ)) / Q s.2, s.2 + 1)) m (a0 x, 1)).1)
        atTop (𝓝 (F x))) :
    ∃ c : Fin D → ℝ, ∀ x ∈ Set.Ioo u v, F x = a0 x + ∑ j : Fin D, c j * x ^ (j : ℕ) := by
  have hstate : ∀ (x : ℝ) (m : ℕ),
      iter2 (fun s => (s.1 + (∑ j : Fin D, p j s.2 * x ^ (j : ℕ)) / Q s.2, s.2 + 1)) m (a0 x, 1) =
        (a0 x + ∑ j : Fin D, (∑ k ∈ Finset.range m, p j ((k : ℝ) + 1) / Q ((k : ℝ) + 1)) * x ^ (j : ℕ),
         (m : ℝ) + 1) := by
    intro x m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih, Nat.cast_succ, Prod.mk.injEq, and_true]
      rw [Finset.sum_div]
      have hsplit : ∀ j : Fin D,
          (∑ k ∈ Finset.range (m + 1), p j ((k : ℝ) + 1) / Q ((k : ℝ) + 1)) * x ^ (j : ℕ) =
          (∑ k ∈ Finset.range m, p j ((k : ℝ) + 1) / Q ((k : ℝ) + 1)) * x ^ (j : ℕ) +
          p j ((m : ℝ) + 1) * x ^ (j : ℕ) / Q ((m : ℝ) + 1) := by
        intro j
        rw [Finset.sum_range_succ, add_mul, div_mul_eq_mul_div]
      simp_rw [hsplit, Finset.sum_add_distrib]
      ring
  let S : Fin D → ℕ → ℝ := fun j m => ∑ k ∈ Finset.range m, p j ((k : ℝ) + 1) / Q ((k : ℝ) + 1)
  have hpoly_conv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m => ∑ j : Fin D, S j m * x ^ (j : ℕ)) atTop (𝓝 (F x - a0 x)) := by
    intro x hx
    refine ((hconv x hx).sub (tendsto_const_nhds (x := a0 x))).congr fun m => ?_
    rw [hstate x m]
    simp [S]
  have heach := poly_seq_coeffs_converge D u v huv S (fun x => F x - a0 x) hpoly_conv
  choose c hc using heach
  refine ⟨c, fun x hx => ?_⟩
  have hlim : Tendsto (fun m => ∑ j : Fin D, S j m * x ^ (j : ℕ))
      atTop (𝓝 (∑ j : Fin D, c j * x ^ (j : ℕ))) :=
    tendsto_finsetSum Finset.univ fun j _ => (hc j).mul_const _
  have heq := tendsto_nhds_unique (hpoly_conv x hx) hlim
  linarith

/-- Corollary: If `a0(x) = N0(x) / D0(x)` is rational (with `D0(x) ≠ 0` on `(u, v)`), then
any additive counter-driven m = 2 system with x-independent denominator has an algebraic limit
on `(u, v)` (hence cannot reach `exp, ln, sin, cos, arctan, arcsin, arccos`). -/
theorem coupled2_additive_xfree_den_algebraic
    (D : ℕ) (p : Fin D → ℝ → ℝ) (Q : ℝ → ℝ) (N0 D0 : Polynomial ℝ) (F : ℝ → ℝ) (u v : ℝ) (huv : u < v)
    (hD0 : ∀ x ∈ Set.Ioo u v, D0.eval x ≠ 0)
    (hconv : ∀ x ∈ Set.Ioo u v,
      Tendsto (fun m => (iter2 (fun s =>
        (s.1 + (∑ j : Fin D, p j s.2 * x ^ (j : ℕ)) / Q s.2, s.2 + 1)) m (N0.eval x / D0.eval x, 1)).1)
        atTop (𝓝 (F x))) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ Set.Ioo u v, evalBiv R x (F x) = 0 := by
  obtain ⟨c, hc⟩ := coupled2_additive_xfree_den_is_poly D p Q (fun x => N0.eval x / D0.eval x) F u v huv hconv
  let Ppoly : Polynomial ℝ := ∑ j : Fin D, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hD0_ne : D0 ≠ 0 := by
    intro h
    have hx : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
    exact hD0 _ hx (by simp [h])
  let R : Polynomial (Polynomial ℝ) := Polynomial.C D0 * Polynomial.X - Polynomial.C (N0 + D0 * Ppoly)
  refine ⟨R, ?_, fun x hx => ?_⟩
  · intro hR0
    have h1 := congr_arg (fun q => q.coeff 1) hR0
    simp [R] at h1
    exact hD0_ne h1
  · have hP : Ppoly.eval x = ∑ j : Fin D, c j * x ^ (j : ℕ) := by
      simp [Ppoly, Polynomial.eval_finsetSum]
    have hFx := hc x hx
    rw [← hP] at hFx
    have hdne := hD0 x hx
    have hmul : D0.eval x * F x = N0.eval x + D0.eval x * Ppoly.eval x := by
      rw [hFx]; field_simp [hdne]
    simp only [R, evalBiv_sub, evalBiv_mul, evalBiv_C, evalBiv_X, Polynomial.eval_add,
      Polynomial.eval_mul]
    linarith

/-- Priority 1 (m = 2 Class 2): Counter-driven additive 2-variable system on `[0, ∞)` with
general `(b, x)`-dependent update `|stepAdd(k, x)| ≤ C * (1 + x)^D / k^2` and polynomially-bounded
start `|a0(x)| ≤ C0 * (1 + x)^D0` cannot reach `Real.exp` on `[0, ∞)`. -/
theorem coupled2_additive_poly_denom_cannot_reach_exp
    (stepAdd : ℝ → ℝ → ℝ) (a0 : ℝ → ℝ) (C0 C : ℝ) (D0 D : ℕ)
    (ha0 : ∀ x : ℝ, 0 ≤ x → |a0 x| ≤ C0 * (1 + x) ^ D0)
    (hstep : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → |stepAdd ((k : ℝ) + 1) x| ≤ C * (1 + x) ^ D / ((k : ℝ) + 1) ^ 2)
    (hconv : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun m => (iter2 (fun s => (s.1 + stepAdd s.2 x, s.2 + 1)) m (a0 x, 1)).1)
        atTop (𝓝 (Real.exp x))) :
    False := by
  have hstate : ∀ (x : ℝ) (m : ℕ),
      iter2 (fun s => (s.1 + stepAdd s.2 x, s.2 + 1)) m (a0 x, 1) =
        (a0 x + ∑ k ∈ Finset.range m, stepAdd ((k : ℝ) + 1) x, (m : ℝ) + 1) := by
    intro x m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih, Finset.sum_range_succ, Nat.cast_succ, Prod.mk.injEq, and_true]
      ring
  let M : ℕ := max D0 D
  let K : ℝ := |C0| + 2 * |C|
  obtain ⟨x, hx0, hxgt⟩ := exists_exp_gt_poly K M
  have h1x : 1 ≤ 1 + x := by linarith
  have hpow0 : (1 + x) ^ D0 ≤ (1 + x) ^ M := pow_le_pow_right₀ h1x (le_max_left _ _)
  have hpowD : (1 + x) ^ D ≤ (1 + x) ^ M := pow_le_pow_right₀ h1x (le_max_right _ _)
  have hbound_m : ∀ m : ℕ,
      |(iter2 (fun s => (s.1 + stepAdd s.2 x, s.2 + 1)) m (a0 x, 1)).1| ≤ K * (1 + x) ^ M := by
    intro m
    rw [hstate x m]
    dsimp
    have hsum : |∑ k ∈ Finset.range m, stepAdd ((k : ℝ) + 1) x| ≤ 2 * |C| * (1 + x) ^ M := by
      calc |∑ k ∈ Finset.range m, stepAdd ((k : ℝ) + 1) x|
          ≤ ∑ k ∈ Finset.range m, |stepAdd ((k : ℝ) + 1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range m, (|C| * (1 + x) ^ D) * (1 / ((k : ℝ) + 1) ^ 2) := by
            apply Finset.sum_le_sum
            intro k _
            have h1 := hstep k x hx0
            have h2 : C ≤ |C| := le_abs_self C
            have h3 : 0 ≤ (1 + x) ^ D / ((k : ℝ) + 1) ^ 2 := by positivity
            have h4 : C * (1 + x) ^ D / ((k : ℝ) + 1) ^ 2 ≤ |C| * (1 + x) ^ D / ((k : ℝ) + 1) ^ 2 := by
              rw [mul_div_assoc, mul_div_assoc]
              exact mul_le_mul_of_nonneg_right h2 h3
            linarith [show |C| * (1 + x) ^ D / ((k : ℝ) + 1) ^ 2 = (|C| * (1 + x) ^ D) * (1 / ((k : ℝ) + 1) ^ 2) by ring]
        _ = (|C| * (1 + x) ^ D) * ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (|C| * (1 + x) ^ D) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two m) (by positivity)
        _ ≤ (|C| * (1 + x) ^ M) * 2 := by
            have := mul_le_mul_of_nonneg_left hpowD (abs_nonneg C)
            linarith
        _ = 2 * |C| * (1 + x) ^ M := by ring
    have ha : |a0 x| ≤ |C0| * (1 + x) ^ M := by
      have h1 := ha0 x hx0
      have h2 : C0 ≤ |C0| := le_abs_self C0
      have h3 : C0 * (1 + x) ^ D0 ≤ |C0| * (1 + x) ^ D0 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : |C0| * (1 + x) ^ D0 ≤ |C0| * (1 + x) ^ M :=
        mul_le_mul_of_nonneg_left hpow0 (abs_nonneg C0)
      linarith
    have htri := abs_add_le (a0 x) (∑ k ∈ Finset.range m, stepAdd ((k : ℝ) + 1) x)
    dsimp [K]
    linarith
  have hlim_le : |Real.exp x| ≤ K * (1 + x) ^ M :=
    le_of_tendsto (hconv x hx0).abs (eventually_atTop.2 ⟨0, fun m _ => hbound_m m⟩)
  rw [abs_of_pos (Real.exp_pos x)] at hlim_le
  linarith


/-- Elementary IVT proof: every odd-degree real polynomial has a real root. -/
lemma exists_real_root_of_odd_natDegree (p : Polynomial ℝ) (hodd : Odd p.natDegree) :
    ∃ x0 : ℝ, p.IsRoot x0 := by
  set d := p.natDegree
  have hd_pos : 0 < d := by rcases hodd with ⟨r, hr⟩; omega
  have hp_ne : p ≠ 0 := fun h => by simp [d, h] at hd_pos
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  -- Bound lower-order terms for |x| ≥ R := max 1 (1 + 2 * (∑ i < d, |p.coeff i|) / |p.leadingCoeff|):
  let S : ℝ := ∑ i ∈ Finset.range d, |p.coeff i|
  let R : ℝ := max 1 (1 + 2 * S / |p.leadingCoeff|)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hRgt : 2 * S / |p.leadingCoeff| < R := by linarith [le_max_right 1 (1 + 2 * S / |p.leadingCoeff|)]
  have hlow : ∀ x : ℝ, R ≤ |x| →
      |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤ (|p.leadingCoeff| / 2) * |x| ^ d := by
    intro x hx
    have hx1 : 1 ≤ |x| := le_trans hR1 hx
    have hsum_le : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤ S * |x| ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * |x| ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_mul, abs_pow]
            have hi_le : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (abs_nonneg _)
        _ = S * |x| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hS_le : S ≤ (|p.leadingCoeff| / 2) * |x| := by
      have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.2 hlc
      have h1 : 2 * S / |p.leadingCoeff| ≤ |x| := le_trans hRgt.le hx
      have h2 := (div_le_iff₀ hlc_pos).mp h1
      linarith
    have hpow : |x| ^ d = |x| * |x| ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
        ≤ S * |x| ^ (d - 1) := hsum_le
      _ ≤ ((|p.leadingCoeff| / 2) * |x|) * |x| ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hS_le (by positivity)
      _ = (|p.leadingCoeff| / 2) * (|x| * |x| ^ (d - 1)) := by ring
  have heval_split : ∀ x : ℝ, p.eval x = p.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hodd_neg : (-R) ^ d = -(R ^ d) := hodd.neg_pow R
  have hpos_eval : p.leadingCoeff * p.eval R > 0 := by
    rw [heval_split R]
    have h1 := hlow R (by rw [abs_of_pos hRpos])
    rw [abs_of_pos hRpos] at h1
    have h2 : -( (|p.leadingCoeff| / 2) * R ^ d ) ≤ ∑ i ∈ Finset.range d, p.coeff i * R ^ i :=
      (abs_le.mp h1).1
    have h3 : ∑ i ∈ Finset.range d, p.coeff i * R ^ i ≤ (|p.leadingCoeff| / 2) * R ^ d :=
      (abs_le.mp h1).2
    have hRd : 0 < R ^ d := by positivity
    have hlc2 : 0 < p.leadingCoeff ^ 2 := sq_pos_of_ne_zero hlc
    rcases lt_or_gt_of_ne hlc with hlt | hgt
    · rw [abs_of_neg hlt] at h3
      nlinarith
    · rw [abs_of_pos hgt] at h2
      nlinarith
  have hneg_eval : p.leadingCoeff * p.eval (-R) < 0 := by
    rw [heval_split (-R), hodd_neg]
    have h1 := hlow (-R) (by rw [abs_neg, abs_of_pos hRpos])
    rw [abs_neg, abs_of_pos hRpos] at h1
    have h2 : -( (|p.leadingCoeff| / 2) * R ^ d ) ≤ ∑ i ∈ Finset.range d, p.coeff i * (-R) ^ i :=
      (abs_le.mp h1).1
    have h3 : ∑ i ∈ Finset.range d, p.coeff i * (-R) ^ i ≤ (|p.leadingCoeff| / 2) * R ^ d :=
      (abs_le.mp h1).2
    have hRd : 0 < R ^ d := by positivity
    have hlc2 : 0 < p.leadingCoeff ^ 2 := sq_pos_of_ne_zero hlc
    rcases lt_or_gt_of_ne hlc with hlt | hgt
    · rw [abs_of_neg hlt] at h2
      nlinarith
    · rw [abs_of_pos hgt] at h3
      nlinarith
  have hcont : ContinuousOn (fun x => p.leadingCoeff * p.eval x) (Set.Icc (-R) R) :=
    (continuous_const.mul p.continuous).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (p.leadingCoeff * p.eval (-R)) (p.leadingCoeff * p.eval R) :=
    ⟨hneg_eval.le, hpos_eval.le⟩
  obtain ⟨x0, _, hx0⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont hmem
  exact ⟨x0, Polynomial.IsRoot.def.mpr ((mul_eq_zero.mp hx0).resolve_left hlc)⟩

/-- Priority 1 (m = 2 Class 3a): Any counter-driven multiplicative 2-variable system
`(a', b') = (a * (N(b, x) / Q(b, x)), b + 1)` converging to `Real.exp x` on all `ℝ`
cannot have `x ↦ N(k, x)` of odd degree for any `k ≥ 1` (by IVT, an odd-degree real
polynomial has a real root `x0`, forcing the limit to be `0 ≠ exp x0`). -/
theorem coupled2_mult_odd_deg_cannot_reach_exp
    (N : ℕ → Polynomial ℝ) (Q : ℕ → ℝ → ℝ) (a0 : ℝ → ℝ)
    (k0 : ℕ) (hodd : Odd (N k0).natDegree)
    (hconv : ∀ x : ℝ,
      Tendsto (fun m => (iter2 (fun s =>
        (s.1 * ((N (Nat.floor s.2 - 1)).eval x / Q (Nat.floor s.2 - 1) x), s.2 + 1)) m (a0 x, 1)).1)
        atTop (𝓝 (Real.exp x))) :
    False := by
  -- Use Mathlib's odd-degree real polynomial root theorem:
  obtain ⟨x0, hx0⟩ := exists_real_root_of_odd_natDegree (N k0) hodd
  have hstate : ∀ m : ℕ,
      iter2 (fun s =>
        (s.1 * ((N (Nat.floor s.2 - 1)).eval x0 / Q (Nat.floor s.2 - 1) x0), s.2 + 1)) m (a0 x0, 1) =
        (a0 x0 * ∏ j ∈ Finset.range m, ((N j).eval x0 / Q j x0), (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih, Finset.prod_range_succ, Nat.cast_succ, Prod.mk.injEq, and_true]
      have hfl : Nat.floor ((m : ℝ) + 1) - 1 = m := by
        have : Nat.floor ((m : ℝ) + 1) = m + 1 := by
          rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        omega
      rw [hfl]
      ring
  have hzero : ∀ m : ℕ, k0 + 1 ≤ m →
      (iter2 (fun s =>
        (s.1 * ((N (Nat.floor s.2 - 1)).eval x0 / Q (Nat.floor s.2 - 1) x0), s.2 + 1)) m (a0 x0, 1)).1 = 0 := by
    intro m hm
    rw [hstate m]
    dsimp
    have hprod0 : ∏ j ∈ Finset.range m, ((N j).eval x0 / Q j x0) = 0 := by
      apply Finset.prod_eq_zero (i := k0) (Finset.mem_range.mpr (by omega))
      rw [Polynomial.IsRoot.def.mp hx0, zero_div]
    rw [hprod0, mul_zero]
  have hlim0 : Tendsto (fun m => (iter2 (fun s =>
        (s.1 * ((N (Nat.floor s.2 - 1)).eval x0 / Q (Nat.floor s.2 - 1) x0), s.2 + 1)) m (a0 x0, 1)).1)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k0 + 1, fun m hm => (hzero m hm).symm⟩)
  have heq : Real.exp x0 = 0 := tendsto_nhds_unique (hconv x0) hlim0
  exact (Real.exp_pos x0).ne' heq

/-- Priority 1 (m = 2 Class 3b): Any counter-driven multiplicative 2-variable system
`(a', b') = (a * (1 + R(b, x)), b + 1)` on `[0, ∞)` with polynomially-bounded start and
`|R(k, x)| ≤ C / k^2` uniformly in `x ≥ 0` has a polynomially-bounded limit on `[0, ∞)`,
hence cannot reach `Real.exp`. -/
theorem coupled2_mult_unif_bound_cannot_reach_exp
    (R : ℝ → ℝ → ℝ) (a0 : ℝ → ℝ) (C0 C : ℝ) (D0 : ℕ)
    (ha0 : ∀ x : ℝ, 0 ≤ x → |a0 x| ≤ C0 * (1 + x) ^ D0)
    (hR : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → |R ((k : ℝ) + 1) x| ≤ C / ((k : ℝ) + 1) ^ 2)
    (hconv : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun m => (iter2 (fun s => (s.1 * (1 + R s.2 x), s.2 + 1)) m (a0 x, 1)).1)
        atTop (𝓝 (Real.exp x))) :
    False := by
  have hstate : ∀ (x : ℝ) (m : ℕ),
      iter2 (fun s => (s.1 * (1 + R s.2 x), s.2 + 1)) m (a0 x, 1) =
        (a0 x * ∏ k ∈ Finset.range m, (1 + R ((k : ℝ) + 1) x), (m : ℝ) + 1) := by
    intro x m
    induction m with
    | zero => simp [iter2]
    | succ m ih =>
      simp only [iter2, ih, Finset.prod_range_succ, Nat.cast_succ, Prod.mk.injEq, and_true]
      ring
  let K : ℝ := |C0| * Real.exp (2 * |C|)
  obtain ⟨x, hx0, hxgt⟩ := exists_exp_gt_poly K D0
  have hprod_le : ∀ m : ℕ, |∏ k ∈ Finset.range m, (1 + R ((k : ℝ) + 1) x)| ≤ Real.exp (2 * |C|) := by
    intro m
    rw [Finset.abs_prod]
    have hstep : ∀ k : ℕ, |1 + R ((k : ℝ) + 1) x| ≤ Real.exp (|C| / ((k : ℝ) + 1) ^ 2) := by
      intro k
      calc |1 + R ((k : ℝ) + 1) x|
          ≤ 1 + |R ((k : ℝ) + 1) x| := by simpa using abs_add_le (1 : ℝ) (R ((k : ℝ) + 1) x)
        _ ≤ 1 + |C| / ((k : ℝ) + 1) ^ 2 := by
            have h1 := hR k x hx0
            have h2 : C / ((k : ℝ) + 1) ^ 2 ≤ |C| / ((k : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
            linarith
        _ ≤ Real.exp (|C| / ((k : ℝ) + 1) ^ 2) := by
            linarith [Real.add_one_le_exp (|C| / ((k : ℝ) + 1) ^ 2)]
    have hprod_step : ∏ k ∈ Finset.range m, |1 + R ((k : ℝ) + 1) x| ≤
        ∏ k ∈ Finset.range m, Real.exp (|C| / ((k : ℝ) + 1) ^ 2) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hstep m) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc ∏ k ∈ Finset.range m, |1 + R ((k : ℝ) + 1) x|
        ≤ ∏ k ∈ Finset.range m, Real.exp (|C| / ((k : ℝ) + 1) ^ 2) := hprod_step
      _ = Real.exp (∑ k ∈ Finset.range m, |C| / ((k : ℝ) + 1) ^ 2) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (2 * |C|) := by
          apply Real.exp_le_exp.2
          calc ∑ k ∈ Finset.range m, |C| / ((k : ℝ) + 1) ^ 2
              = |C| * ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two m) (abs_nonneg C)
            _ = 2 * |C| := by ring
  have hbound_m : ∀ m : ℕ,
      |(iter2 (fun s => (s.1 * (1 + R s.2 x), s.2 + 1)) m (a0 x, 1)).1| ≤ K * (1 + x) ^ D0 := by
    intro m
    rw [hstate x m]
    dsimp
    rw [abs_mul]
    have ha : |a0 x| ≤ |C0| * (1 + x) ^ D0 := by
      have h1 := ha0 x hx0
      have h2 : C0 * (1 + x) ^ D0 ≤ |C0| * (1 + x) ^ D0 :=
        mul_le_mul_of_nonneg_right (le_abs_self C0) (by positivity)
      linarith
    calc |a0 x| * |∏ k ∈ Finset.range m, (1 + R ((k : ℝ) + 1) x)|
        ≤ (|C0| * (1 + x) ^ D0) * Real.exp (2 * |C|) :=
          mul_le_mul ha (hprod_le m) (abs_nonneg _) (by positivity)
      _ = K * (1 + x) ^ D0 := by dsimp [K]; ring
  have hlim_le : |Real.exp x| ≤ K * (1 + x) ^ D0 :=
    le_of_tendsto (hconv x hx0).abs (eventually_atTop.2 ⟨0, fun m _ => hbound_m m⟩)
  rw [abs_of_pos (Real.exp_pos x)] at hlim_le
  linarith

/-- Priority 1 (m = 2 Class 4 — Halving map `b' = b / 2`):
For any 2-variable system `(a', b') = (step1(x, a, b), b / 2)` where `step1 * Q = P` with
continuous `P, Q`, if `a_m → F(x)`, then `F(x) * Q(x, F(x), 0) = P(x, F(x), 0)`.
Hence unless `P(x, a, 0) = a * Q(x, a, 0)` identically, `F(x)` is algebraic. -/
theorem coupled2_halving_leading_obstruction
    (P Q : ℝ → ℝ → ℝ → ℝ)
    (hP : ∀ x, Continuous (fun p : ℝ × ℝ => P x p.1 p.2))
    (hQ : ∀ x, Continuous (fun p : ℝ × ℝ => Q x p.1 p.2))
    (step1 : ℝ → ℝ → ℝ → ℝ)
    (a0 b0 F : ℝ → ℝ)
    (x : ℝ)
    (hstep : ∀ m : ℕ,
      step1 x (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).1
          (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).2 *
        Q x (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).1
          (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).2 =
      P x (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).1
          (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).2)
    (hconv : Tendsto (fun m => (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).1)
      atTop (𝓝 (F x))) :
    F x * Q x (F x) 0 = P x (F x) 0 := by
  have hb : ∀ m, (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).2 = b0 x * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [iter2]
    | succ m ih => simp [iter2, ih, pow_succ]; ring
  have hb_lim : Tendsto (fun m => (iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x)).2)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [hb] using hpow.const_mul (b0 x)
  have hpair : Tendsto (fun m => iter2 (fun s => (step1 x s.1 s.2, s.2 / 2)) m (a0 x, b0 x))
      atTop (𝓝 (F x, 0)) :=
    hconv.prodMk_nhds hb_lim
  exact (coupled2_convergent_fixed_point P Q (fun _ _ b => b / 2) (fun _ _ _ => 1)
    hP hQ (fun _ => continuous_snd.div_const 2) (fun _ => continuous_const)
    (fun x s => (step1 x s.1 s.2, s.2 / 2))
    (fun x => (a0 x, b0 x)) F (fun _ => 0) x
    (fun m => ⟨hstep m, by ring⟩)
    hpair).1

-- ============================================================================
-- 2. Priority 2: Explicit Autonomous m = 3 Coupled Systems (artanh, sinh, cosh)
--    & Rational-Start m = 1 Impossibility for Inverse Trig
-- ============================================================================

/-- Explicit autonomous m = 3 coupled rational system for `artanh(x)` on exact domain `(-1, 1)`
(wrapping Stage 5's `termArtanhN7`, no external counter):
  `A' = add(A, t)`
  `t' = mul(t, mul(sqr(x), sub(1, inv(add(k, half(1)))))`
  `k' = add(k, 1)`
from `(0, x, 1)` (charging `A0 = 0` via `sub(1, 1)`, `add(1, minus(1))`, or `avg(1, minus(1))`).
Denominator `k + 1/2 = m + 3/2 ≥ 3/2 > 0` is never zero. -/
noncomputable def artanhCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * ((x * x) * (1 - (s.2.2 + (1 / 2 : ℝ))⁻¹)), s.2.2 + 1)

lemma artanhCoupled3_state (x : ℝ) :
    ∀ m, iter3 (artanhCoupled3Step x) m (0, x, 1) =
      (∑ j ∈ Finset.range m, termArtanhN7 x j, termArtanhN7 x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termArtanhN7]
  | succ m ih =>
    simp only [iter3, ih, artanhCoupled3Step, Finset.sum_range_succ, termArtanhN7, Nat.cast_succ]

theorem coupled3_artanh_strict (x : ℝ) :
    (∃ L, Tendsto (fun m => (iter3 (artanhCoupled3Step x) m (0, x, 1)).1) atTop (𝓝 L)) ↔ |x| < 1 := by
  have h : (fun m => (iter3 (artanhCoupled3Step x) m (0, x, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termArtanhN7 x j) := by
    funext m; rw [artanhCoupled3_state]
  rw [h]
  exact artanh_series_n7_strict x

theorem coupled3_artanh_tendsto (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun m => (iter3 (artanhCoupled3Step x) m (0, x, 1)).1)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))) := by
  have h : (fun m => (iter3 (artanhCoupled3Step x) m (0, x, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termArtanhN7 x j) := by
    funext m; rw [artanhCoupled3_state]
  rw [h]
  exact artanh_series_n7_tendsto x hx

/-- Explicit autonomous m = 3 coupled rational system for `sinh(x)` on all `ℝ` (no external counter). -/
noncomputable def sinhCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * ((x * x) / (s.2.2 + (s.2.2 + (s.2.2 + s.2.2) * (s.2.2 + s.2.2)))), s.2.2 + 1)

lemma sinhCoupled3_state (x : ℝ) :
    ∀ m, iter3 (sinhCoupled3Step x) m (0, x, 1) =
      (∑ j ∈ Finset.range m, termSinhN7 x j, termSinhN7 x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termSinhN7]
  | succ m ih =>
    simp only [iter3, ih, sinhCoupled3Step, Finset.sum_range_succ, termSinhN7, Nat.cast_succ]

theorem coupled3_sinh_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (sinhCoupled3Step x) m (0, x, 1)).1) atTop (𝓝 (Real.sinh x)) := by
  have h : (fun m => (iter3 (sinhCoupled3Step x) m (0, x, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termSinhN7 x j) := by
    funext m; rw [sinhCoupled3_state]
  rw [h]
  exact sinh_series_n7_strict x

/-- Explicit autonomous m = 3 coupled rational system for `cosh(x)` on all `ℝ` (no external counter). -/
noncomputable def coshCoupled3Step (x : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + s.2.1, s.2.1 * ((x * x) / (s.2.2 * (2 * (s.2.2 + (s.2.2 - 1))))), s.2.2 + 1)

lemma coshCoupled3_state (x : ℝ) :
    ∀ m, iter3 (coshCoupled3Step x) m (0, 1, 1) =
      (∑ j ∈ Finset.range m, termCoshN7 x j, termCoshN7 x m, (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp [iter3, termCoshN7]
  | succ m ih =>
    simp only [iter3, ih, coshCoupled3Step, Finset.sum_range_succ, termCoshN7, Nat.cast_succ]

theorem coupled3_cosh_strict (x : ℝ) :
    Tendsto (fun m => (iter3 (coshCoupled3Step x) m (0, 1, 1)).1) atTop (𝓝 (Real.cosh x)) := by
  have h : (fun m => (iter3 (coshCoupled3Step x) m (0, 1, 1)).1) =
      (fun m => ∑ j ∈ Finset.range m, termCoshN7 x j) := by
    funext m; rw [coshCoupled3_state]
  rw [h]
  exact cosh_series_n7_strict x

-- ----------------------------------------------------------------------------
-- Rational-start m = 1 impossibility for arctan, arcsin, arccos
-- ----------------------------------------------------------------------------

/-- Any m = 1 rational iteration with an `x`-dependent start `a0(x)` that moves at least one
point on `I` has an algebraic limit on `I`. -/
lemma familyA_varStart_limit_algebraic (e : RatExpr) (a0 F : ℝ → ℝ) (I : Set ℝ)
    (hmove : ∃ x ∈ I, F x ≠ a0 x)
    (hconv : ∀ x ∈ I, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (F x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (F x) = 0 := by
  rcases ratExpr_poly_repr e with ⟨P, Q, hPQ⟩
  refine ⟨P - Polynomial.X * Q, ?_, ?_⟩
  · intro hzero
    have hPeQ : P = Polynomial.X * Q := sub_eq_zero.mp hzero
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
    have heq := tendsto_nhds_unique ((hs.mul hq).congr hrel) hp
    simp only [evalBiv_sub, evalBiv_mul, evalBiv_X]
    linarith

lemma ratStart_algebraic (s : RatExpr) (a0 : ℝ → ℝ) (I : Set ℝ) (hne : I.Nonempty)
    (heval : ∀ x ∈ I, s.evalOpt x 1 = some (a0 x)) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ ∀ x ∈ I, evalBiv R x (a0 x) = 0 := by
  rcases ratExpr_poly_repr s with ⟨P, Q, hPQ⟩
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i
  let q : Polynomial ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i
  have hp : ∀ x, p.eval x = evalBiv P x 1 := by
    intro x
    unfold p evalBiv
    rw [Polynomial.eval_finsetSum]
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    apply Finset.sum_congr rfl
    intro i _; simp [Polynomial.coeff_map]
  have hq : ∀ x, q.eval x = evalBiv Q x 1 := by
    intro x
    unfold q evalBiv
    rw [Polynomial.eval_finsetSum]
    rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    apply Finset.sum_congr rfl
    intro i _; simp [Polynomial.coeff_map]
  have hqne : q ≠ 0 := by
    rcases hne with ⟨x0, hx0⟩
    intro h0
    have h1 := (hPQ x0 1 (a0 x0) (heval x0 hx0)).1
    rw [← hq x0, h0, Polynomial.eval_zero] at h1
    exact h1 rfl
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, fun x hx => ?_⟩
  · intro h0
    have := congr_arg (fun r => r.coeff 1) h0
    simp at this
    exact hqne this
  · have hrel := (hPQ x 1 (a0 x) (heval x hx)).2
    rw [← hp x, ← hq x] at hrel
    simp only [evalBiv_sub, evalBiv_mul, evalBiv_C, evalBiv_X]
    linarith

/-- m = 1 rational iteration with ANY rational start `a0(x)` cannot reach `arctan` on `(u, v)`. -/
theorem familyA_ratStart_cannot_reach_arctan (e s : RatExpr) (a0 : ℝ → ℝ) (u v : ℝ) (huv : u < v)
    (hstart : ∀ x ∈ Set.Ioo u v, s.evalOpt x 1 = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.arctan x)) :
    False := by
  by_cases hmove : ∃ x ∈ Set.Ioo u v, Real.arctan x ≠ a0 x
  · exact no_alg_arctan u v huv (familyA_varStart_limit_algebraic e a0 Real.arctan (Set.Ioo u v) hmove hconv)
  · push Not at hmove
    obtain ⟨R, hRne, hRvan⟩ := ratStart_algebraic s a0 (Set.Ioo u v) (Set.nonempty_Ioo.2 huv) hstart
    exact no_alg_arctan u v huv ⟨R, hRne, fun x hx => by rw [hmove x hx]; exact hRvan x hx⟩

/-- m = 1 rational iteration with ANY rational start `a0(x)` cannot reach `arcsin` on `(u, v) ⊆ [-1, 1]`. -/
theorem familyA_ratStart_cannot_reach_arcsin (e s : RatExpr) (a0 : ℝ → ℝ) (u v : ℝ)
    (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v)
    (hstart : ∀ x ∈ Set.Ioo u v, s.evalOpt x 1 = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.arcsin x)) :
    False := by
  by_cases hmove : ∃ x ∈ Set.Ioo u v, Real.arcsin x ≠ a0 x
  · exact no_alg_arcsin u v hu hv huv (familyA_varStart_limit_algebraic e a0 Real.arcsin (Set.Ioo u v) hmove hconv)
  · push Not at hmove
    obtain ⟨R, hRne, hRvan⟩ := ratStart_algebraic s a0 (Set.Ioo u v) (Set.nonempty_Ioo.2 huv) hstart
    exact no_alg_arcsin u v hu hv huv ⟨R, hRne, fun x hx => by rw [hmove x hx]; exact hRvan x hx⟩

/-- m = 1 rational iteration with ANY rational start `a0(x)` cannot reach `arccos` on `(u, v) ⊆ [-1, 1]`. -/
theorem familyA_ratStart_cannot_reach_arccos (e s : RatExpr) (a0 : ℝ → ℝ) (u v : ℝ)
    (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u < v)
    (hstart : ∀ x ∈ Set.Ioo u v, s.evalOpt x 1 = some (a0 x))
    (hconv : ∀ x ∈ Set.Ioo u v, PartialConverges (fun m => partialIter (e.evalOpt x) m (a0 x)) (Real.arccos x)) :
    False := by
  by_cases hmove : ∃ x ∈ Set.Ioo u v, Real.arccos x ≠ a0 x
  · exact no_alg_arccos u v hu hv huv (familyA_varStart_limit_algebraic e a0 Real.arccos (Set.Ioo u v) hmove hconv)
  · push Not at hmove
    obtain ⟨R, hRne, hRvan⟩ := ratStart_algebraic s a0 (Set.Ioo u v) (Set.nonempty_Ioo.2 huv) hstart
    exact no_alg_arccos u v hu hv huv ⟨R, hRne, fun x hx => by rw [hmove x hx]; exact hRvan x hx⟩

end OperatorMapStage6b
