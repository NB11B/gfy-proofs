import CantorNotHolonomic
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# End-to-End Formalization: Cantor Moments Are Not P-Recursive

Imports `CantorNotHolonomic` and formalizes the algebraic bridge from P-recursiveness of
`cantorMoment : ℕ → ℚ` to a nontrivial homogeneous linear ODE for `cantorEGF`, concluding
`cantorMoment_not_P_recursive` with 0 sorry.
-/

namespace CantorNotHolonomic

open scoped BigOperators
open Polynomial

/-- Falling-factorial polynomial `(X + j)(X + j - 1)⋯(X + j - k + 1)`. -/
noncomputable def fallPoly (j k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (X + C (j : ℂ) - C (i : ℂ))

lemma fallPoly_monic (j k : ℕ) : (fallPoly j k).Monic := by
  induction k with
  | zero => simp [fallPoly, monic_one]
  | succ m ihm =>
    unfold fallPoly
    rw [Finset.prod_range_succ]
    have hm : (X + C (j : ℂ) - C (m : ℂ)).Monic := by
      have : X + C (j : ℂ) - C (m : ℂ) = X + C ((j : ℂ) - (m : ℂ)) := by
        simp [sub_eq_add_neg, add_assoc]
      rw [this]
      exact monic_X_add_C _
    exact ihm.mul hm

lemma fallPoly_natDegree (j k : ℕ) : (fallPoly j k).natDegree = k := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    unfold fallPoly
    rw [Finset.prod_range_succ]
    have hlin : (X + C (j : ℂ) - C (k : ℂ)).Monic := by
      have : X + C (j : ℂ) - C (k : ℂ) = X + C ((j : ℂ) - (k : ℂ)) := by
        simp [sub_eq_add_neg, add_assoc]
      rw [this]
      exact monic_X_add_C _
    change (fallPoly j k * (X + C (j : ℂ) - C (k : ℂ))).natDegree = k + 1
    rw [natDegree_mul (fallPoly_monic j k).ne_zero hlin.ne_zero, ih]
    have hd : (X + C (j : ℂ) - C (k : ℂ)).natDegree = 1 := by
      have : X + C (j : ℂ) - C (k : ℂ) = X + C ((j : ℂ) - (k : ℂ)) := by
        simp [sub_eq_add_neg, add_assoc]
      rw [this, natDegree_X_add_C]
    rw [hd]

lemma fallPoly_eval_nat (j k n : ℕ) :
    (fallPoly j k).eval (n : ℂ) = (((n + j).descFactorial k : ℕ) : ℂ) := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    unfold fallPoly
    rw [Finset.prod_range_succ, eval_mul]
    change (fallPoly j k).eval (n : ℂ) * (X + C (j : ℂ) - C (k : ℂ)).eval (n : ℂ) = _
    rw [ih, Nat.descFactorial_succ]
    simp only [eval_sub, eval_add, eval_X, eval_C]
    by_cases hle : k ≤ n + j
    · push_cast [Nat.cast_sub hle]
      ring
    · push Not at hle
      have h0 : (n + j).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hle
      simp [h0]

/-- Every polynomial of `natDegree ≤ K` expands in the falling-factorial basis `fallPoly j k`. -/
lemma exists_fallPoly_expansion (j : ℕ) :
    ∀ (K : ℕ) (Q : Polynomial ℂ), Q.natDegree ≤ K →
      ∃ c : ℕ → ℂ, Q = ∑ k ∈ Finset.range (K + 1), C (c k) * fallPoly j k := by
  intro K
  induction K with
  | zero =>
    intro Q hQ
    refine ⟨fun _ => Q.coeff 0, ?_⟩
    have h0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQ
    rw [Finset.sum_range_one]
    simp only [fallPoly, Finset.range_zero, Finset.prod_empty, mul_one]
    exact eq_C_of_natDegree_eq_zero h0
  | succ K ih =>
    intro Q hQ
    set a := Q.coeff (K + 1)
    set Q' := Q - C a * fallPoly j (K + 1)
    have hdeg : Q'.natDegree ≤ K := by
      by_cases hQ'0 : Q' = 0
      · simp [hQ'0]
      · refine Nat.le_of_lt_succ ?_
        rw [natDegree_lt_iff_degree_lt hQ'0]
        refine lt_of_le_of_ne ?_ ?_
        · have h1 : Q.degree ≤ ↑(K + 1) := degree_le_of_natDegree_le hQ
          have h2 : (C a * fallPoly j (K + 1)).degree ≤ ↑(K + 1) := by
            refine le_trans (degree_mul_le _ _) ?_
            have ha : (C a).degree ≤ 0 := degree_C_le
            have hf : (fallPoly j (K + 1)).degree ≤ ↑(K + 1) :=
              degree_le_of_natDegree_le (le_of_eq (fallPoly_natDegree j (K + 1)))
            simpa using add_le_add ha hf
          exact (degree_sub_le_of_le h1 h2).trans (by simp)
        · intro heq
          have hc : Q'.coeff (K + 1) = 0 := by
            simp only [Q', coeff_sub, coeff_C_mul]
            have hlead : (fallPoly j (K + 1)).coeff (K + 1) = 1 := by
              have hm := (fallPoly_monic j (K + 1)).leadingCoeff
              rw [Polynomial.leadingCoeff, fallPoly_natDegree] at hm
              exact hm
            rw [hlead, mul_one, sub_self]
          have hne : Q'.coeff (K + 1) ≠ 0 := by
            have hnd : Q'.natDegree = K + 1 := natDegree_eq_of_degree_eq_some heq
            rw [← hnd]
            exact leadingCoeff_ne_zero.mpr hQ'0
          exact hne hc
    obtain ⟨c', hc'⟩ := ih Q' hdeg
    refine ⟨fun k => if k = K + 1 then a else c' k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum :
        ∑ k ∈ Finset.range (K + 1), C (if k = K + 1 then a else c' k) * fallPoly j k =
        ∑ k ∈ Finset.range (K + 1), C (c' k) * fallPoly j k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≠ K + 1 := ne_of_lt (Finset.mem_range.mp hk)
      simp [hk']
    rw [hsum, ← hc']
    simp [Q']

/-- Term-by-term derivative of an entire scalar power series `∑' n, c n * z ^ n`
whose coefficients satisfy `‖c n‖ ≤ 1 / n!`. -/
lemma hasDerivAt_tsum_of_factorial_bound (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ 1 / (n.factorial : ℝ)) (x : ℂ) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, c n * z ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * c (n + 1) * x ^ n) x := by
  set R : ℝ := ‖x‖ + 1
  have hR_pos : 0 < R := by positivity
  let t : Set ℂ := Metric.ball 0 R
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_pre : IsPreconnected t := (convex_ball (0 : ℂ) R).isPreconnected
  have h0_mem : (0 : ℂ) ∈ t := Metric.mem_ball_self hR_pos
  have hx_mem : x ∈ t := by simp [t, Metric.mem_ball, R]
  let g : ℕ → ℂ → ℂ := fun n z => c n * z ^ n
  let g' : ℕ → ℂ → ℂ := fun n z =>
    match n with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * c (m + 1) * z ^ m
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | m + 1 => R ^ m / (m.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial R
  have hg : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (c 0)
    | succ m =>
      have hpow : HasDerivAt (fun z : ℂ => z ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * y ^ m) y := by
        simpa using hasDerivAt_pow (m + 1) y
      simpa [g, g', mul_left_comm, mul_comm, mul_assoc] using hpow.const_mul (c (m + 1))
  have hg' : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hy_le : ‖y‖ ≤ R := le_of_lt (by simpa [t, Metric.mem_ball] using hy)
      simp only [g', u, norm_mul, Complex.norm_natCast, norm_pow]
      have hfac : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1).factorial : ℝ)) = 1 / (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hne1, hne2]
      calc
        ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖y‖ ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1).factorial : ℝ)) * R ^ m := by
            gcongr
            exact hc (m + 1)
        _ = (1 / (m.factorial : ℝ)) * R ^ m := by rw [hfac]
        _ = R ^ m / (m.factorial : ℝ) := by ring
  have hg0 : Summable fun n => g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_pre hg hg' h0_mem hg0 hx_mem
  have hshift : (∑' n : ℕ, g' n x) = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * c (m + 1) * x ^ m := by
    have hsumm : Summable fun n : ℕ => g' n x :=
      .of_norm_bounded hu fun n => hg' n x hx_mem
    rw [hsumm.tsum_eq_zero_add]
    simp [g']
  rw [hshift] at hd
  exact hd

/-- Exact power series for `iteratedDeriv k cantorEGF x`. -/
theorem iteratedDeriv_cantorEGF_eq (k : ℕ) :
    ∀ x : ℂ, iteratedDeriv k cantorEGF x =
      ∑' m : ℕ, (((m + k).descFactorial k : ℕ) : ℂ) * cantorCoeff (m + k) * x ^ m := by
  induction k with
  | zero =>
    intro x
    simp [iteratedDeriv_zero, cantorEGF]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k cantorEGF =
        fun z => ∑' m : ℕ, (((m + k).descFactorial k : ℕ) : ℂ) * cantorCoeff (m + k) * z ^ m := by
      ext z; exact ih z
    rw [hfun]
    have hbound : ∀ m : ℕ,
        ‖(((m + k).descFactorial k : ℕ) : ℂ) * cantorCoeff (m + k)‖ ≤ 1 / (m.factorial : ℝ) := by
      intro m
      rw [norm_mul, Complex.norm_natCast]
      have hfac : ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) = 1 / (m.factorial : ℝ) := by
        have hnat : (m + k).descFactorial k * m.factorial = (m + k).factorial := by
          have := Nat.descFactorial_eq_div (n := m + k) (k := k) (by omega)
          have hdvd : m.factorial ∣ (m + k).factorial := Nat.factorial_dvd_factorial (by omega)
          have hsub : m + k - k = m := by omega
          rw [hsub] at this
          rw [this, Nat.div_mul_cancel hdvd]
        have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hne1, hne2]
        exact_mod_cast hnat
      calc
        ((m + k).descFactorial k : ℝ) * ‖cantorCoeff (m + k)‖
          ≤ ((m + k).descFactorial k : ℝ) * (1 / ((m + k).factorial : ℝ)) := by
            gcongr; exact norm_cantorCoeff_le (m + k)
        _ = ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) := by ring
        _ = 1 / (m.factorial : ℝ) := hfac
    rw [(hasDerivAt_tsum_of_factorial_bound _ hbound x).deriv]
    refine tsum_congr fun m => ?_
    have hdesc : (m + (k + 1)).descFactorial (k + 1) = (m + 1) * (m + 1 + k).descFactorial k := by
      have h1 : m + (k + 1) = (m + 1) + k := by omega
      rw [h1, Nat.descFactorial_succ]
      have h2 : m + 1 + k - k = m + 1 := by omega
      rw [h2]
    have hidx : m + (k + 1) = m + 1 + k := by omega
    rw [hdesc, hidx]
    push_cast
    ring

lemma iteratedDeriv_pow_eq_zero_of_lt {N m : ℕ} (hm : m < N) :
    ∀ x : ℂ, iteratedDeriv N (fun z : ℂ => z ^ m) x = 0 := by
  induction N generalizing m with
  | zero => omega
  | succ N ih =>
    intro x
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z : ℂ => z ^ m) = fun z : ℂ => (m : ℂ) * z ^ (m - 1) := by
      ext z
      cases m with
      | zero => simp
      | succ m' => simp [(hasDerivAt_pow (m' + 1) z).deriv]
    rw [hd]
    cases m with
    | zero => simp
    | succ m' =>
      have hconst : iteratedDeriv N (fun z : ℂ => ((m' + 1 : ℕ) : ℂ) * z ^ m') x =
          ((m' + 1 : ℕ) : ℂ) * iteratedDeriv N (fun z : ℂ => z ^ m') x := by
        exact iteratedDeriv_const_mul ((m' + 1 : ℕ) : ℂ)
          ((contDiffAt_id.pow m').of_le le_top)
      simp only [Nat.add_sub_cancel]; rw [hconst, ih (by omega) x, mul_zero]

/-- **End-to-End Main Theorem**: The Cantor moments `cantorMoment : ℕ → ℚ` are NOT P-recursive
(satisfy NO nontrivial linear recurrence of any finite order `d` with polynomial coefficients
in `ℂ[n]`, holding for all `n ≥ n₀`). -/
theorem cantorMoment_not_P_recursive (d n₀ : ℕ) (P : Fin (d + 1) → Polynomial ℂ)
    (hP : ∃ j : Fin (d + 1), P j ≠ 0) :
    ¬ (∀ n ≥ n₀, ∑ j : Fin (d + 1), (P j).eval (n : ℂ) * (cantorMoment (n + j) : ℂ) = 0) := by
  intro hrec
  -- Step 1: Convert recurrence for μ_n to recurrence for a_n = μ_n / n!
  let risePoly : ℕ → Polynomial ℂ := fun j => ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℂ))
  let Q : Fin (d + 1) → Polynomial ℂ := fun j => P j * risePoly j
  have hQ_ne : ∃ j : Fin (d + 1), Q j ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hP
    refine ⟨j₀, mul_ne_zero hj₀ ?_⟩
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact (monic_X_add_C ((i + 1 : ℕ) : ℂ)).ne_zero
  have hQ_rec : ∀ n ≥ n₀, ∑ j : Fin (d + 1), (Q j).eval (n : ℂ) * cantorCoeff (n + j) = 0 := by
    intro n hn
    have hfac_eval : ∀ j : ℕ, (risePoly j).eval (n : ℂ) * (n.factorial : ℂ) = ((n + j).factorial : ℂ) := by
      intro j
      induction j with
      | zero => simp [risePoly]
      | succ j ih =>
        simp only [risePoly, Finset.prod_range_succ, eval_mul, eval_add, eval_X, eval_C]
        have : (∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℂ))).eval (n : ℂ) *
            ((n : ℂ) + ((j + 1 : ℕ) : ℂ)) * (n.factorial : ℂ) =
            ((n : ℂ) + ((j + 1 : ℕ) : ℂ)) * ((risePoly j).eval (n : ℂ) * (n.factorial : ℂ)) := by
          simp [risePoly]; ring
        rw [this, ih, show n + (j + 1) = (n + j) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum :
        ∑ j : Fin (d + 1), (Q j).eval (n : ℂ) * cantorCoeff (n + j) =
        (∑ j : Fin (d + 1), (P j).eval (n : ℂ) * (cantorMoment (n + j) : ℂ)) / (n.factorial : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q, eval_mul, cantorCoeff]
      have hne2 : ((n + (j : ℕ)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne, hne2]
      have hf := hfac_eval j
      linear_combination (P j).eval (n : ℂ) * (cantorMoment (n + j) : ℂ) * hf
    rw [hsum, hrec n hn, zero_div]
  -- Step 2: Expand each Q j in falling-factorial basis fallPoly j k (k ≤ K)
  let K : ℕ := Finset.univ.sup fun j : Fin (d + 1) => (Q j).natDegree
  have hQ_deg : ∀ j : Fin (d + 1), (Q j).natDegree ≤ K := fun j =>
    Finset.le_sup (f := fun j : Fin (d + 1) => (Q j).natDegree) (Finset.mem_univ j)
  choose c hc using fun j : Fin (d + 1) => exists_fallPoly_expansion j K (Q j) (hQ_deg j)
  -- Step 3: Build polynomial coefficients p_init k = ∑_j c j k * X^{d - j + k}
  let p_init : ℕ → Polynomial ℂ := fun k =>
    ∑ j : Fin (d + 1), Polynomial.monomial (d - (j : ℕ) + k) (c j k)
  have hp_init_ne : ∃ k ∈ Finset.range (K + 1), p_init k ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hQ_ne
    have hex_c : ∃ k ∈ Finset.range (K + 1), c j₀ k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hj₀
      rw [hc j₀]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hall k hk, map_zero, zero_mul]
    obtain ⟨k₀, hk₀, hck₀⟩ := hex_c
    refine ⟨k₀, hk₀, ?_⟩
    intro hp0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (d - (j₀ : ℕ) + k₀)) hp0
    simp only [p_init, finsetSum_coeff, coeff_monomial, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp at hcoeff
      exact hck₀ hcoeff
    · intro j _ hjne
      have hdeg_ne : d - (j : ℕ) + k₀ ≠ d - (j₀ : ℕ) + k₀ := by
        intro heq
        apply hjne
        exact Fin.ext (by omega)
      simp only [hdeg_ne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  -- Pick maximal L₀ ≤ K with p_init L₀ ≠ 0
  classical
  let nonz := (Finset.range (K + 1)).filter (fun k => p_init k ≠ 0)
  have hnonz : nonz.Nonempty := by
    obtain ⟨k₀, hk₀, hne⟩ := hp_init_ne
    exact ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hne⟩⟩
  let L₀ : ℕ := nonz.max' hnonz
  have hL₀_mem : L₀ ∈ nonz := Finset.max'_mem nonz hnonz
  have hL₀_le : L₀ ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hL₀_mem).1)
  have hL₀_ne : p_init L₀ ≠ 0 := (Finset.mem_filter.mp hL₀_mem).2
  have hp_gt : ∀ k ∈ Finset.range (K + 1), L₀ < k → p_init k = 0 := by
    intro k hk hlt
    by_contra hne
    have hmem : k ∈ nonz := Finset.mem_filter.mpr ⟨hk, hne⟩
    have hle := Finset.le_max' nonz k hmem
    omega
  -- Step 4: Show G(x) = ∑_{k ≤ L₀} (p_init k).eval x * Φ^{(k)}(x) is a polynomial of degree < n₀ + d
  -- First rewrite G(x) as ∑_{k ≤ K} ∑_{j : Fin (d+1)} c j k * x^{d - j + k} * Φ^{(k)}(x)
  let N : ℕ := n₀ + d
  have hG_poly : ∃ R : ℕ → ℂ, ∀ x : ℂ,
      (∑ k ∈ Finset.range (L₀ + 1), (p_init k).eval x * iteratedDeriv k cantorEGF x) =
      ∑ m ∈ Finset.range N, R m * x ^ m := by
    -- Expand each term c j k * x^{d - j + k} * Φ^{(k)}(x) as a tsum indexed by m = degree of x!
    let termCoeff : Fin (d + 1) → ℕ → ℕ → ℂ := fun j k m =>
      if d - (j : ℕ) + k ≤ m then
        let idx := m - (d - (j : ℕ))
        c j k * (((idx).descFactorial k : ℕ) : ℂ) * cantorCoeff idx
      else 0
    have hterm_summ : ∀ (j : Fin (d + 1)) (k : ℕ) (x : ℂ),
        Summable fun m : ℕ => termCoeff j k m * x ^ m := by
      intro j k x
      have hsumm0 : Summable fun m : ℕ =>
          c j k * (((m + k).descFactorial k : ℕ) : ℂ) * cantorCoeff (m + k) * x ^ (m + (d - (j : ℕ) + k)) := by
        have hbase : Summable fun m : ℕ =>
            (((m + k).descFactorial k : ℕ) : ℂ) * cantorCoeff (m + k) * x ^ m := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
            (Real.summable_pow_div_factorial ‖x‖)
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have hfac : ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) = 1 / (m.factorial : ℝ) := by
            have hnat : (m + k).descFactorial k * m.factorial = (m + k).factorial := by
              have := Nat.descFactorial_eq_div (n := m + k) (k := k) (by omega)
              have hdvd : m.factorial ∣ (m + k).factorial := Nat.factorial_dvd_factorial (by omega)
              have hsub : m + k - k = m := by omega
              rw [hsub] at this
              rw [this, Nat.div_mul_cancel hdvd]
            have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hne2 : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hne1, hne2]
            exact_mod_cast hnat
          calc ((m + k).descFactorial k : ℝ) * ‖cantorCoeff (m + k)‖ * ‖x‖ ^ m
              ≤ ((m + k).descFactorial k : ℝ) * (1 / ((m + k).factorial : ℝ)) * ‖x‖ ^ m := by
                gcongr; exact norm_cantorCoeff_le (m + k)
            _ = (((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ)) * ‖x‖ ^ m := by ring
            _ = (1 / (m.factorial : ℝ)) * ‖x‖ ^ m := by rw [hfac]
            _ = ‖x‖ ^ m / (m.factorial : ℝ) := by ring
        refine ((hbase.mul_left (c j k)).mul_right (x ^ (d - (j : ℕ) + k))).congr fun m => ?_
        rw [pow_add]; ring
      rw [← summable_nat_add_iff (d - (j : ℕ) + k)]
      refine hsumm0.congr fun m => ?_
      have hidx : m + (d - (j : ℕ) + k) - (d - (j : ℕ)) = m + k := by omega
      simp [termCoeff, hidx]
    have hterm_eq : ∀ (j : Fin (d + 1)) (k : ℕ) (x : ℂ),
        c j k * x ^ (d - (j : ℕ) + k) * iteratedDeriv k cantorEGF x =
        ∑' m : ℕ, termCoeff j k m * x ^ m := by
      intro j k x
      rw [iteratedDeriv_cantorEGF_eq k x, ← tsum_mul_left]
      have hs := hterm_summ j k x
      rw [← hs.sum_add_tsum_nat_add (d - (j : ℕ) + k)]
      have hzero : ∑ m ∈ Finset.range (d - (j : ℕ) + k), termCoeff j k m * x ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hlt : ¬ (d - (j : ℕ) + k ≤ m) := not_le_of_gt (Finset.mem_range.mp hm)
        simp [termCoeff, hlt]
      rw [hzero, zero_add]
      refine tsum_congr fun m => ?_
      have hidx : m + (d - (j : ℕ) + k) - (d - (j : ℕ)) = m + k := by omega
      simp only [termCoeff, Nat.le_add_left, ↓reduceIte, hidx, pow_add]
      ring
    -- Define total coefficient R m = ∑_{k ≤ K} ∑_j termCoeff j k m
    let R : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (K + 1), ∑ j : Fin (d + 1), termCoeff j k m
    have hR_zero : ∀ m ≥ N, R m = 0 := by
      intro m hm
      set n := m - d
      have hn : n ≥ n₀ := by omega
      have hm_eq : m = n + d := by omega
      simp only [R]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (d + 1),
          ∑ k ∈ Finset.range (K + 1), termCoeff j k m = (Q j).eval (n : ℂ) * cantorCoeff (n + j) := by
        intro j
        rw [hc j, eval_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [eval_mul, eval_C, fallPoly_eval_nat]
        have hidx : m - (d - (j : ℕ)) = n + (j : ℕ) := by omega
        by_cases hle : d - (j : ℕ) + k ≤ m
        · simp only [termCoeff, hle, ↓reduceIte, hidx]
        · simp only [termCoeff, hle, ↓reduceIte]
          have hlt : n + (j : ℕ) < k := by omega
          have hd0 : (n + (j : ℕ)).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
          simp [hd0]
      simp_rw [hinner]
      exact hQ_rec n hn
    refine ⟨R, fun x => ?_⟩
    -- Extend sum from L₀ + 1 to K + 1 using hp_gt
    have hext :
        ∑ k ∈ Finset.range (L₀ + 1), (p_init k).eval x * iteratedDeriv k cantorEGF x =
        ∑ k ∈ Finset.range (K + 1), (p_init k).eval x * iteratedDeriv k cantorEGF x := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot => ?_
      have hgt : L₀ < k := by
        have := Finset.mem_range.mp hk
        have h2 : ¬ k < L₀ + 1 := fun h => hknot (Finset.mem_range.mpr h)
        omega
      rw [hp_gt k hk hgt, eval_zero, zero_mul]
    rw [hext]
    have h1 :
        ∑ k ∈ Finset.range (K + 1), (p_init k).eval x * iteratedDeriv k cantorEGF x =
        ∑ k ∈ Finset.range (K + 1), ∑ j : Fin (d + 1), ∑' m : ℕ, termCoeff j k m * x ^ m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [p_init, eval_finsetSum, eval_monomial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => hterm_eq j k x
    rw [h1]
    have h2 :
        ∑ k ∈ Finset.range (K + 1), ∑ j : Fin (d + 1), ∑' m : ℕ, termCoeff j k m * x ^ m =
        ∑' m : ℕ, R m * x ^ m := by
      have hinner_sum : ∀ k ∈ Finset.range (K + 1),
          (∑ j : Fin (d + 1), ∑' m : ℕ, termCoeff j k m * x ^ m) =
          ∑' m : ℕ, (∑ j : Fin (d + 1), termCoeff j k m) * x ^ m := by
        intro k _
        rw [← Summable.tsum_finsetSum (fun j _ => hterm_summ j k x)]
        exact tsum_congr fun m => by rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner_sum]
      have hksumm : ∀ k ∈ Finset.range (K + 1),
          Summable fun m : ℕ => (∑ j : Fin (d + 1), termCoeff j k m) * x ^ m := by
        intro k _
        have := summable_sum (s := (Finset.univ : Finset (Fin (d + 1)))) (fun j _ => hterm_summ j k x)
        exact this.congr fun m => by rw [Finset.sum_mul]
      rw [← Summable.tsum_finsetSum hksumm]
      exact tsum_congr fun m => by simp [R, Finset.sum_mul]
    rw [h2]
    rw [tsum_eq_sum (s := Finset.range N)]
    intro m hm
    have hge : m ≥ N := by
      have : ¬ m < N := fun h => hm (Finset.mem_range.mpr h)
      omega
    rw [hR_zero m hge, zero_mul]
  -- Step 5: Differentiate G(x) = ∑_{m < N} R m * x^m  N times to get a homogeneous ODE with p_final (L₀ + N) = p_init L₀ ≠ 0!
  obtain ⟨R, hGR⟩ := hG_poly
  -- Polynomial derivative helper: formal derivative of p_init k
  let p_final : Fin (L₀ + N + 1) → Polynomial ℂ := fun t =>
    ∑ k ∈ Finset.range (L₀ + 1),
      if (k : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) ≤ k + N then
        C ((N.choose (k + N - (t : ℕ)) : ℕ) : ℂ) *
          (Polynomial.derivative^[k + N - (t : ℕ)] (p_init k))
      else 0
  have hpoly_iterDeriv : ∀ (q : Polynomial ℂ) (i : ℕ) (x : ℂ),
      iteratedDeriv i (fun z : ℂ => q.eval z) x = (Polynomial.derivative^[i] q).eval x := by
    intro q i
    induction i generalizing q with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ i ih =>
      intro x
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hpoly_hd : ∀ (p : Polynomial ℂ) (z : ℂ),
          HasDerivAt (fun w : ℂ => p.eval w) ((Polynomial.derivative p).eval z) z := by
        intro p z
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have h : (fun w => (p₁ + p₂).eval w) = (fun w => p₁.eval w + p₂.eval w) := by
            ext w; simp
          rw [h, map_add, eval_add]
          exact ih₁.add ih₂
        | monomial m a =>
          have h : (fun w => (Polynomial.monomial m a).eval w) = (fun w => a * w ^ m) := by
            ext w; simp [eval_monomial]
          rw [h, derivative_monomial, eval_monomial]
          cases m with
          | zero => simpa using hasDerivAt_const z a
          | succ m' =>
            simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow (m' + 1) z).const_mul a
      have hd : deriv (fun z : ℂ => q.eval z) = fun z : ℂ => (Polynomial.derivative q).eval z := by
        ext z; exact (hpoly_hd q z).deriv
      rw [hd]
      exact ih (Polynomial.derivative q) x
  have hp_final_lead : p_final (Fin.last (L₀ + N)) = p_init L₀ := by
    simp only [p_final, Fin.val_last]
    rw [Finset.sum_eq_single L₀]
    · simp
    · intro k hk hne
      have hk_lt : k < L₀ := by
        have := Finset.mem_range.mp hk; omega
      have hnot : ¬ (k ≤ L₀ + N ∧ L₀ + N ≤ k + N) := by omega
      simp only [hnot, ↓reduceIte]
    · intro h; simp at h
  have hode_final : ∀ x : ℂ,
      ∑ t : Fin (L₀ + N + 1), (p_final t).eval x * iteratedDeriv t cantorEGF x = 0 := by
    intro x
    -- Differentiate hGR N times at x
    have hRHS : iteratedDeriv N (fun z : ℂ => ∑ m ∈ Finset.range N, R m * z ^ m) x = 0 := by
      have hfun : (fun z : ℂ => ∑ m ∈ Finset.range N, R m * z ^ m) =
          ∑ m ∈ Finset.range N, (fun z : ℂ => R m * z ^ m) := by
        ext z; simp [Finset.sum_apply]
      rw [hfun, iteratedDeriv_sum (fun m _ => contDiffAt_const.mul (contDiffAt_id.pow m))]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hcm : iteratedDeriv N (fun z : ℂ => R m * z ^ m) x =
          R m * iteratedDeriv N (fun z : ℂ => z ^ m) x :=
        iteratedDeriv_const_mul (R m) ((contDiffAt_id.pow m).of_le le_top)
      rw [hcm, iteratedDeriv_pow_eq_zero_of_lt (Finset.mem_range.mp hm) x, mul_zero]
    have hLHS_eq :
        iteratedDeriv N (fun z : ℂ => ∑ k ∈ Finset.range (L₀ + 1), (p_init k).eval z * iteratedDeriv k cantorEGF z) x =
        ∑ t : Fin (L₀ + N + 1), (p_final t).eval x * iteratedDeriv t cantorEGF x := by
      have hcontPhi : ∀ k : ℕ, ContDiffAt ℂ N (iteratedDeriv k cantorEGF) x := fun k =>
        (cantorEGF_iteratedDeriv_analyticOnNhd k x (Set.mem_univ _)).contDiffAt.of_le le_top
      have hfun : (fun z : ℂ => ∑ k ∈ Finset.range (L₀ + 1), (p_init k).eval z * iteratedDeriv k cantorEGF z) =
          ∑ k ∈ Finset.range (L₀ + 1), (fun z : ℂ => (p_init k).eval z * iteratedDeriv k cantorEGF z) := by
        ext z; simp [Finset.sum_apply]
      rw [hfun, iteratedDeriv_sum (fun k _ => (poly_contDiffAt (p_init k) N x).mul (hcontPhi k))]
      -- Expand each summand by Leibniz rule
      have hleib : ∀ k ∈ Finset.range (L₀ + 1),
          iteratedDeriv N (fun z : ℂ => (p_init k).eval z * iteratedDeriv k cantorEGF z) x =
          ∑ t : Fin (L₀ + N + 1),
            (if k ≤ (t : ℕ) ∧ (t : ℕ) ≤ k + N then
              ((N.choose (k + N - (t : ℕ)) : ℕ) : ℂ) *
                (Polynomial.derivative^[k + N - (t : ℕ)] (p_init k)).eval x *
                iteratedDeriv t cantorEGF x
            else 0) := by
        intro k hk
        have hk_le : k ≤ L₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        change iteratedDeriv N ((fun z => (p_init k).eval z) * iteratedDeriv k cantorEGF) x = _
        rw [iteratedDeriv_mul (poly_contDiffAt (p_init k) N x) (hcontPhi k)]
        -- Reindex i ∈ range (N + 1) to t = N - i + k ∈ Fin (L₀ + N + 1)
        symm
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_nbij (fun t : Fin (L₀ + N + 1) => k + N - (t : ℕ)) ?_ ?_ ?_ ?_
        · intro t ht
          have hcond := (Finset.mem_filter.mp ht).2
          exact Finset.mem_range.mpr (by omega)
        · intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          exact Fin.ext (by omega)
        · intro i hi
          have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine ⟨⟨k + N - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          dsimp only; omega
        · intro t ht
          have hcond := (Finset.mem_filter.mp ht).2
          rw [hpoly_iterDeriv, iteratedDeriv_add_eq]
          have hsub : N - (k + N - (t : ℕ)) + k = (t : ℕ) := by omega
          rw [hsub]
      rw [Finset.sum_congr rfl hleib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [p_final, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [eval_mul]
    have hfun_eq : (fun z : ℂ => ∑ k ∈ Finset.range (L₀ + 1), (p_init k).eval z * iteratedDeriv k cantorEGF z) =
        (fun z : ℂ => ∑ m ∈ Finset.range N, R m * z ^ m) := by
      ext z; exact hGR z
    rw [← hLHS_eq, hfun_eq, hRHS]
  -- Step 6: Contradiction with cantorEGF_not_D_finite!
  exact cantorEGF_not_D_finite (L₀ + N) p_final (by rw [hp_final_lead]; exact hL₀_ne) hode_final

end CantorNotHolonomic
