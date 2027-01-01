import CantorNotPRecursive
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# Stage 11, Part 2 (Lean Formalization): Complex-Base & Gamma-Ratio Impossibility Extensions

We formalize the core algebraic and analytic ingredients extending the Cantor moment
impossibility theory beyond `ℂ[n]` and positive real bases:

1. **Complex extreme-point & exponential-decay margin** (`complex_extreme_point`,
   `complex_exponential_decay_margin`): for any finite nonempty `S ⊂ ℂˣ`, there exists `λ₀ ∈ S`
   and `δ > 0` such that `Re((λ / λ₀) · s - 1) ≤ -δ` for all `λ ∈ S \ {λ₀}` and all `s ∈ [0, 1]`.
   This is the exact geometric engine lifting Theorem 3 of `cantor-not-holonomic/PROOF.md`
   from positive real bases to **all** complex bases `q₁, ..., q_s ∈ ℂˣ`.
2. **Root-of-unity residue non-degeneracy** (`root_of_unity_residue_nontrivial`): character
   orthogonality for any primitive `M`-th root of unity.
3. **`Γ`-gauge / single-power Gamma-ratio impossibility** (`gammaRatio_cantor_not_P_recursive`):
   for any `α ∈ ℂ \ ℤ_{≤0}` and any `r ∈ ℤ`, the Gamma-weighted Cantor sequence
   `v_n = ((α)_n / n!)^r · μ_n` is NOT P-recursive over `ℂ`.
4. **Coset-divisor obstruction** (`gammaRatio_no_rational_shift`): for any `α ∈ ℂ \ ℤ` and
   `R ≥ 1`, no nonzero polynomials `A, B ∈ ℂ[X]` satisfy
   `A(X + 1) B(X) (X + 1)^R = A(X) B(X + 1) (X + α)^R`, which is the algebraic core of the
   transcendence of `γ_α(n) = Γ(n + α) / Γ(n + 1)` over `ℂ(n)`.
-/

namespace Stage11ImpossibilityExt

open scoped BigOperators Classical
open Complex Polynomial CantorNotHolonomic

-- ============================================================================
-- Section 1: Complex Extreme-Point & Exponential-Decay Margin (Part 2a)
-- ============================================================================

/-- If `‖μ‖ ≤ 1` and `μ ≠ 1`, then `μ.re < 1`. -/
lemma re_lt_one_of_norm_le_one_of_ne_one {μ : ℂ} (hnorm : ‖μ‖ ≤ 1) (hne : μ ≠ 1) :
    μ.re < 1 := by
  by_contra hge
  push Not at hge
  have hsq : μ.re ^ 2 + μ.im ^ 2 ≤ 1 := by
    have h1 : ‖μ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg μ]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have hre : μ.re = 1 := by nlinarith
  have him : μ.im = 0 := by nlinarith
  apply hne
  exact Complex.ext hre him

/-- **Complex Extreme-Point Lemma**: For any finite nonempty set `S ⊂ ℂˣ`, there exists
    `λ₀ ∈ S` such that `(λ / λ₀).re < 1` for all `λ ∈ S \ {λ₀}`. -/
theorem complex_extreme_point (S : Finset ℂ) (hS : S.Nonempty) (h0 : ∀ z ∈ S, z ≠ 0) :
    ∃ z₀ ∈ S, ∀ z ∈ S, z ≠ z₀ → (z / z₀).re < 1 := by
  obtain ⟨z₀, hz₀, hmax⟩ := S.exists_max_image (fun z => ‖z‖) hS
  refine ⟨z₀, hz₀, fun z hz hne => ?_⟩
  have hz₀0 : z₀ ≠ 0 := h0 z₀ hz₀
  have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  have hnorm : ‖z / z₀‖ ≤ 1 := by
    rw [norm_div, div_le_one hpos]
    exact hmax z hz
  have hdiv_ne : z / z₀ ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hz₀0).mp h)
  exact re_lt_one_of_norm_le_one_of_ne_one hnorm hdiv_ne

/-- **Exponential-Decay Margin**: For any finite nonempty `S ⊂ ℂˣ`, there exist `λ₀ ∈ S`
    and `δ > 0` such that `((λ / λ₀) * s - 1).re ≤ -δ` for all `λ ∈ S \ {λ₀}` and
    all `s ∈ [0, 1]`. -/
theorem complex_exponential_decay_margin (S : Finset ℂ) (hS : S.Nonempty) (h0 : ∀ z ∈ S, z ≠ 0) :
    ∃ z₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ S, z ≠ z₀ → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ((z / z₀) * (s : ℂ) - 1).re ≤ -δ := by
  obtain ⟨z₀, hz₀, hre⟩ := complex_extreme_point S hS h0
  let S' := S.erase z₀
  by_cases hS' : S'.Nonempty
  · obtain ⟨z₁, hz₁, hmax⟩ := S'.exists_max_image (fun z => (z / z₀).re) hS'
    have hz₁S : z₁ ∈ S := Finset.mem_of_mem_erase hz₁
    have hz₁ne : z₁ ≠ z₀ := Finset.ne_of_mem_erase hz₁
    let δ : ℝ := min 1 (1 - (z₁ / z₀).re)
    have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr (hre z₁ hz₁S hz₁ne))
    refine ⟨z₀, hz₀, δ, hδ, fun z hz hne s hs0 hs1 => ?_⟩
    have hz' : z ∈ S' := Finset.mem_erase.mpr ⟨hne, hz⟩
    have hle : (z / z₀).re ≤ (z₁ / z₀).re := hmax z hz'
    have hcalc : ((z / z₀) * (s : ℂ) - 1).re = (z / z₀).re * s - 1 := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hcalc]
    by_cases hpos : 0 ≤ (z / z₀).re
    · have h1 : (z / z₀).re * s ≤ (z / z₀).re * 1 := mul_le_mul_of_nonneg_left hs1 hpos
      have h2 : δ ≤ 1 - (z₁ / z₀).re := min_le_right _ _
      linarith
    · push Not at hpos
      have h1 : (z / z₀).re * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hpos) hs0
      have h2 : δ ≤ 1 := min_le_left _ _
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS'
    refine ⟨z₀, hz₀, 1, zero_lt_one, fun z hz hne => ?_⟩
    have : z ∈ S' := Finset.mem_erase.mpr ⟨hne, hz⟩
    rw [hS'] at this
    exact absurd this (Finset.notMem_empty z)

-- ============================================================================
-- Section 2: Root-of-Unity Character Orthogonality (Part 2a)
-- ============================================================================

/-- **Root-of-Unity Non-Degeneracy**: If `q ∈ ℂ` is a primitive `M`-th root of unity (`M ≥ 1`)
    and `P : Fin M → Polynomial ℂ` are not all zero, then there is a residue class `r : Fin M`
    for which `∑ t, q^{t r} • P t ≠ 0`. -/
theorem root_of_unity_residue_nontrivial (M : ℕ) (hM : 1 ≤ M) (q : ℂ)
    (hqM : q ^ M = 1) (hprim : ∀ k : ℕ, 0 < k → k < M → q ^ k ≠ 1)
    (P : Fin M → Polynomial ℂ) (hP : ∃ t : Fin M, P t ≠ 0) :
    ∃ r : Fin M, (∑ t : Fin M, Polynomial.C (q ^ (t.1 * r.1)) * P t) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨t₀, ht₀⟩ := hP
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hqM
    exact zero_ne_one hqM
  -- Multiply hall r by q^{((M - t₀) * r)} and sum over r : Fin M
  have hsum0 :
      ∑ r : Fin M, Polynomial.C (q ^ ((M - t₀.1) * r.1)) *
        (∑ t : Fin M, Polynomial.C (q ^ (t.1 * r.1)) * P t) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [hall r, mul_zero]
  -- Swap sums
  have hswap :
      ∑ t : Fin M, Polynomial.C (∑ r : Fin M, q ^ (((M - t₀.1) + t.1) * r.1)) * P t = 0 := by
    rw [← hsum0]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul, ← pow_add, ← add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
  -- Character orthogonality: ∑_{r < M} (q^a)^r = M if M ∣ a else 0
  have horth : ∀ t : Fin M,
      (∑ r : Fin M, q ^ (((M - t₀.1) + t.1) * r.1)) = if t = t₀ then (M : ℂ) else 0 := by
    intro t
    by_cases ht : t = t₀
    · subst ht
      simp only [↓reduceIte]
      have h1 : ∀ r : Fin M, q ^ ((M - t.1 + t.1) * r.1) = 1 := by
        intro r
        have hadd : M - t.1 + t.1 = M := Nat.sub_add_cancel (le_of_lt t.2)
        rw [hadd, pow_mul, hqM, one_pow]
      rw [Finset.sum_congr rfl fun r _ => h1 r]; simp
    · simp only [ht, ↓reduceIte]
      let a := (M - t₀.1) + t.1
      let w : ℂ := q ^ a
      have hwM : w ^ M = 1 := by
        dsimp only [w]; rw [← pow_mul, mul_comm a M, pow_mul, hqM, one_pow]
      have hw1 : w ≠ 1 := by
        dsimp only [w]
        by_cases hlt : t.1 < t₀.1
        · have ha_pos : 0 < a := by omega
          have ha_lt : a < M := by omega
          exact hprim a ha_pos ha_lt
        · have hgt : t₀.1 < t.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => ht (Fin.ext h.symm))
          have ha_eq : a = M + (t.1 - t₀.1) := by omega
          rw [ha_eq, pow_add, hqM, one_mul]
          exact hprim (t.1 - t₀.1) (by omega) (by omega)
      have hgeom : (w - 1) * ∑ r ∈ Finset.range M, w ^ r = w ^ M - 1 := by
        rw [mul_comm]; exact geom_sum_mul w M
      have hsum_eq : ∑ r : Fin M, q ^ (a * r.1) = ∑ r ∈ Finset.range M, w ^ r := by
        rw [← Fin.sum_univ_eq_sum_range (fun r => w ^ r) M]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [w]; rw [pow_mul]
      rw [hsum_eq]
      rw [hwM, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw1)
  simp_rw [horth] at hswap
  rw [Finset.sum_eq_single t₀] at hswap
  · simp only [↓reduceIte] at hswap
    have hMC : (Polynomial.C (M : ℂ) : Polynomial ℂ) ≠ 0 := by
      rw [map_ne_zero_iff _ Polynomial.C_injective]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hMC ht₀ hswap
  · intro t _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ t₀) h

-- ============================================================================
-- Section 3: Gamma-Gauge / Single-Power Gamma-Ratio Impossibility (Part 2b)
-- ============================================================================

/-- The exact Pochhammer/Gamma ratio `γ_α(n) = (α)_n / n! = Γ(n + α) / (Γ(α) Γ(n + 1))`. -/
noncomputable def gammaRatio (α : ℂ) (n : ℕ) : ℂ :=
  (∏ i ∈ Finset.range n, ((i : ℂ) + α)) / (n.factorial : ℂ)

lemma gammaRatio_ne_zero (α : ℂ) (hα : ∀ k : ℕ, (k : ℂ) + α ≠ 0) (n : ℕ) :
    gammaRatio α n ≠ 0 := by
  unfold gammaRatio
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hα i
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma gammaRatio_shift (α : ℂ) (n j : ℕ) :
    gammaRatio α (n + j) * (∏ i ∈ Finset.range j, ((n + i + 1 : ℕ) : ℂ)) =
      gammaRatio α n * (∏ i ∈ Finset.range j, (((n + i : ℕ) : ℂ) + α)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : gammaRatio α (n + (j + 1)) * ((n + j + 1 : ℕ) : ℂ) =
        gammaRatio α (n + j) * (((n + j : ℕ) : ℂ) + α) := by
      unfold gammaRatio
      rw [show n + (j + 1) = (n + j) + 1 from by omega, Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      have h1 : (((n + j).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n + j : ℕ) : ℂ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (n + j)
      have h3 : ((n : ℂ) + (j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j)
      field_simp [h1, h2, h3]
    calc gammaRatio α (n + (j + 1)) * ((∏ i ∈ Finset.range j, ((n + i + 1 : ℕ) : ℂ)) * ((n + j + 1 : ℕ) : ℂ))
        = (gammaRatio α (n + (j + 1)) * ((n + j + 1 : ℕ) : ℂ)) * ∏ i ∈ Finset.range j, ((n + i + 1 : ℕ) : ℂ) := by ring
      _ = (gammaRatio α (n + j) * ∏ i ∈ Finset.range j, ((n + i + 1 : ℕ) : ℂ)) * (((n + j : ℕ) : ℂ) + α) := by
          rw [hstep]; ring
      _ = gammaRatio α n * ((∏ i ∈ Finset.range j, (((n + i : ℕ) : ℂ) + α)) * (((n + j : ℕ) : ℂ) + α)) := by
          rw [ih]; ring

/-- **`Γ`-Gauge Impossibility Theorem**: For any `α ∈ ℂ \ ℤ_{≤0}` and any integer power `r ∈ ℤ`,
    the Gamma-weighted Cantor moment sequence `v_n = (γ_α(n))^r · μ_n` is NOT P-recursive
    over `ℂ`. -/
theorem gammaRatio_cantor_not_P_recursive (α : ℂ) (hα : ∀ k : ℕ, (k : ℂ) + α ≠ 0) (r : ℤ)
    (d n₀ : ℕ) (P : Fin (d + 1) → Polynomial ℂ) (hP : ∃ j : Fin (d + 1), P j ≠ 0) :
    ¬ (∀ n ≥ n₀,
        ∑ j : Fin (d + 1),
          (P j).eval (n : ℂ) * ((gammaRatio α (n + j)) ^ r * (cantorMoment (n + j) : ℂ)) = 0) := by
  intro hrec
  -- Define rising polynomials A_j(X) = ∏_{i < j} (X + i + α) and B_j(X) = ∏_{i < j} (X + i + 1)
  let A : ℕ → Polynomial ℂ := fun j => ∏ i ∈ Finset.range j, (X + C ((i : ℂ) + α))
  let B : ℕ → Polynomial ℂ := fun j => ∏ i ∈ Finset.range j, (X + C ((i + 1 : ℕ) : ℂ))
  have hA_ne : ∀ j, A j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (monic_X_add_C _).ne_zero
  have hB_ne : ∀ j, B j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (monic_X_add_C _).ne_zero
  have hA_eval : ∀ j n : ℕ, (A j).eval (n : ℂ) = ∏ i ∈ Finset.range j, (((n + i : ℕ) : ℂ) + α) := by
    intro j n
    simp only [A, eval_prod, eval_add, eval_X, eval_C]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  have hB_eval : ∀ j n : ℕ, (B j).eval (n : ℂ) = ∏ i ∈ Finset.range j, ((n + i + 1 : ℕ) : ℂ) := by
    intro j n
    simp only [B, eval_prod, eval_add, eval_X, eval_C]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  have hA_eval_ne : ∀ j n : ℕ, (A j).eval (n : ℂ) ≠ 0 := fun j n => by
    rw [hA_eval]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hα (n + i)
  have hB_eval_ne : ∀ j n : ℕ, (B j).eval (n : ℂ) ≠ 0 := fun j n => by
    rw [hB_eval]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  -- Split on sign of r : ℤ
  cases r with
  | ofNat m =>
    -- Clear denominator ∏_{j} B(j)^m by multiplying by C_j = A(j)^m * ∏_{k ≠ j} B(k)^m
    -- Even simpler: multiply by B(d)^m since B(j) ∣ B(d) for j ≤ d!
    let Btail : Fin (d + 1) → Polynomial ℂ :=
      fun j => ∏ i ∈ Finset.Ico j.1 d, (X + C ((i + 1 : ℕ) : ℂ))
    have hBsplit : ∀ j : Fin (d + 1), B j * Btail j = B d := fun j => by
      dsimp only [B, Btail]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega)]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hj : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      omega
    have hBtail_ne : ∀ j : Fin (d + 1), Btail j ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mpr fun i _ => (monic_X_add_C _).ne_zero
    let Q : Fin (d + 1) → Polynomial ℂ := fun j => P j * (A j) ^ m * (Btail j) ^ m
    have hQ_ne : ∃ j : Fin (d + 1), Q j ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := hP
      exact ⟨j₀, mul_ne_zero (mul_ne_zero hj₀ (pow_ne_zero m (hA_ne j₀.1)))
        (pow_ne_zero m (hBtail_ne j₀))⟩
    apply cantorMoment_not_P_recursive d n₀ Q hQ_ne
    intro n hn
    have hgn : gammaRatio α n ≠ 0 := gammaRatio_ne_zero α hα n
    have hBd : ((B d).eval (n : ℂ)) ^ m ≠ 0 := pow_ne_zero m (hB_eval_ne d n)
    have hmul := hrec n hn
    have hscaled : ((B d).eval (n : ℂ)) ^ m * ((gammaRatio α n) ^ m)⁻¹ *
        (∑ j : Fin (d + 1), (P j).eval (n : ℂ) * ((gammaRatio α (n + j)) ^ (Int.ofNat m) * (cantorMoment (n + j) : ℂ))) = 0 := by
      rw [hmul, mul_zero]
    rw [Finset.mul_sum] at hscaled
    rw [← hscaled]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hshift : gammaRatio α (n + j) * (B j).eval (n : ℂ) = gammaRatio α n * (A j).eval (n : ℂ) := by
      rw [hB_eval, hA_eval]; exact gammaRatio_shift α n j.1
    have hrat : gammaRatio α (n + j) = gammaRatio α n * (A j).eval (n : ℂ) / (B j).eval (n : ℂ) :=
      eq_div_of_mul_eq (hB_eval_ne j.1 n) hshift
    have hBd_eq : (B d).eval (n : ℂ) = (B j).eval (n : ℂ) * (Btail j).eval (n : ℂ) := by
      rw [← hBsplit j, eval_mul]
    simp only [Q, eval_mul, eval_pow, Int.ofNat_eq_natCast, zpow_natCast]
    rw [hrat, hBd_eq]
    have hBj : (B j).eval (n : ℂ) ≠ 0 := hB_eval_ne j.1 n
    rw [div_pow, mul_pow, mul_pow]
    field_simp [hgn, hBj]
  | negSucc m =>
    let k := m + 1
    let Atail : Fin (d + 1) → Polynomial ℂ :=
      fun j => ∏ i ∈ Finset.Ico j.1 d, (X + C ((i : ℂ) + α))
    have hAsplit : ∀ j : Fin (d + 1), A j * Atail j = A d := fun j => by
      dsimp only [A, Atail]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega)]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hj : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      omega
    have hAtail_ne : ∀ j : Fin (d + 1), Atail j ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mpr fun i _ => (monic_X_add_C _).ne_zero
    let Q : Fin (d + 1) → Polynomial ℂ := fun j => P j * (B j) ^ k * (Atail j) ^ k
    have hQ_ne : ∃ j : Fin (d + 1), Q j ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := hP
      exact ⟨j₀, mul_ne_zero (mul_ne_zero hj₀ (pow_ne_zero k (hB_ne j₀.1)))
        (pow_ne_zero k (hAtail_ne j₀))⟩
    apply cantorMoment_not_P_recursive d n₀ Q hQ_ne
    intro n hn
    have hgn : gammaRatio α n ≠ 0 := gammaRatio_ne_zero α hα n
    have hmul := hrec n hn
    have hscaled : ((A d).eval (n : ℂ)) ^ k * (gammaRatio α n) ^ k *
        (∑ j : Fin (d + 1), (P j).eval (n : ℂ) * ((gammaRatio α (n + j)) ^ (Int.negSucc m) * (cantorMoment (n + j) : ℂ))) = 0 := by
      rw [hmul, mul_zero]
    rw [Finset.mul_sum] at hscaled
    rw [← hscaled]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hshift : gammaRatio α (n + j) * (B j).eval (n : ℂ) = gammaRatio α n * (A j).eval (n : ℂ) := by
      rw [hB_eval, hA_eval]; exact gammaRatio_shift α n j.1
    have hrat : (gammaRatio α (n + j))⁻¹ = (B j).eval (n : ℂ) / (gammaRatio α n * (A j).eval (n : ℂ)) := by
      have hne : gammaRatio α (n + j) ≠ 0 := gammaRatio_ne_zero α hα (n + j)
      have hAj : (A j).eval (n : ℂ) ≠ 0 := hA_eval_ne j.1 n
      rw [inv_eq_iff_eq_inv, inv_div]
      exact eq_div_of_mul_eq (hB_eval_ne j.1 n) hshift
    have hAd_eq : (A d).eval (n : ℂ) = (A j).eval (n : ℂ) * (Atail j).eval (n : ℂ) := by
      rw [← hAsplit j, eval_mul]
    simp only [Q, eval_mul, eval_pow, zpow_negSucc]
    rw [← inv_pow, hrat, hAd_eq]
    have hAj : (A j).eval (n : ℂ) ≠ 0 := hA_eval_ne j.1 n
    dsimp only [k]
    rw [div_pow, mul_pow, mul_pow]
    field_simp [hgn, hAj]

-- ============================================================================
-- Section 4: Coset-Divisor Obstruction (Core of Transcendence of γ_α over ℂ(n))
-- ============================================================================

/-- Total root multiplicity of `p : Polynomial ℂ` inside the `ℤ`-coset `c + ℤ`. -/
noncomputable def cosetMult (p : Polynomial ℂ) (c : ℂ) : ℕ :=
  (p.roots.filter (fun z => ∃ k : ℤ, z - c = (k : ℂ))).card

lemma cosetMult_mul {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (c : ℂ) :
    cosetMult (p * q) c = cosetMult p c + cosetMult q c := by
  unfold cosetMult
  rw [Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.filter_add, Multiset.card_add]

lemma cosetMult_pow {p : Polynomial ℂ} (hp : p ≠ 0) (R : ℕ) (c : ℂ) :
    cosetMult (p ^ R) c = R * cosetMult p c := by
  induction R with
  | zero => simp [cosetMult]
  | succ R ih =>
    rw [pow_succ, cosetMult_mul (pow_ne_zero R hp) hp, ih]
    ring

lemma cosetMult_X_add_C (a c : ℂ) :
    cosetMult (X + C a) c = if ∃ k : ℤ, -a - c = (k : ℂ) then 1 else 0 := by
  unfold cosetMult
  have hroots : (X + C a).roots = {-a} := by
    rw [show X + C a = X - C (-a) from by simp, Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.filter_singleton]
  split_ifs with h <;> simp

lemma roots_comp_X_add_one (p : Polynomial ℂ) :
    (p.comp (X + 1)).roots = p.roots.map (fun z => z - 1) := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp' : p.comp (X + 1) ≠ 0 := by
      intro h0
      have h1 : (p.comp (X + 1)).comp (X - 1) = 0 := by rw [h0, zero_comp]
      rw [Polynomial.comp_assoc] at h1
      have h2 : (X + 1 : Polynomial ℂ).comp (X - 1) = X := by simp
      rw [h2, Polynomial.comp_X] at h1
      exact hp h1
    ext w
    rw [Polynomial.count_roots, Multiset.count_map]
    have hcount : (p.roots.filter (fun z => w = z - 1)).card = p.rootMultiplicity (w + 1) := by
      rw [← Polynomial.count_roots]
      have hfilt : p.roots.filter (fun z => w = z - 1) = Multiset.replicate (Multiset.count (w + 1) p.roots) (w + 1) := by
        ext z
        by_cases hz : z = w + 1
        · subst hz; simp
        · have hne : w ≠ z - 1 := fun h => hz (by linear_combination -h)
          simp only [Multiset.count_filter, hne, ↓reduceIte, Multiset.count_replicate, Ne.symm hz]
      rw [hfilt, Multiset.card_replicate]
    rw [hcount]
    -- Show rootMultiplicity w (p.comp (X + 1)) = rootMultiplicity (w + 1) p
    apply le_antisymm
    · rw [Polynomial.le_rootMultiplicity_iff hp]
      have hdvd : (X - C w) ^ (p.comp (X + 1)).rootMultiplicity w ∣ p.comp (X + 1) :=
        Polynomial.pow_rootMultiplicity_dvd _ w
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q.comp (X - 1), ?_⟩
      have hcomp := congrArg (fun r => r.comp (X - 1)) hq
      simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp,
                 Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
                 Polynomial.add_comp, Polynomial.one_comp] at hcomp
      have h1 : (X - 1 + 1 : Polynomial ℂ) = X := by ring
      have h2 : (X - 1 - C w : Polynomial ℂ) = X - C (w + 1) := by simp [map_add]; ring
      rw [h1, Polynomial.comp_X, h2] at hcomp
      exact hcomp
    · rw [Polynomial.le_rootMultiplicity_iff hp']
      have hdvd : (X - C (w + 1)) ^ p.rootMultiplicity (w + 1) ∣ p :=
        Polynomial.pow_rootMultiplicity_dvd p (w + 1)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q.comp (X + 1), ?_⟩
      have hcomp := congrArg (fun r => r.comp (X + 1)) hq
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
                 Polynomial.X_comp, Polynomial.C_comp] at hcomp
      have h2 : (X + 1 - C (w + 1) : Polynomial ℂ) = X - C w := by simp [map_add]
      rw [h2] at hcomp
      exact hcomp

lemma cosetMult_comp_X_add_one (p : Polynomial ℂ) (c : ℂ) :
    cosetMult (p.comp (X + 1)) c = cosetMult p c := by
  unfold cosetMult
  rw [roots_comp_X_add_one, Multiset.filter_map, Multiset.card_map]
  congr 1
  ext z
  simp only [Multiset.count_filter]
  have hiff : (∃ k : ℤ, z - 1 - c = (k : ℂ)) ↔ (∃ k : ℤ, z - c = (k : ℂ)) := by
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; push_cast; linear_combination hk
    · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linear_combination hk
  simp [hiff]

/-- **Coset-Divisor Obstruction**: For any `α ∈ ℂ \ ℤ` and `R ≥ 1`, no nonzero polynomials
    `A, B ∈ ℂ[X]` satisfy `A(X + 1) B(X) (X + 1)^R = A(X) B(X + 1) (X + α)^R`. -/
theorem gammaRatio_no_rational_shift (α : ℂ) (hα : ∀ k : ℤ, α ≠ (k : ℂ))
    (R : ℕ) (hR : 1 ≤ R) (A B : Polynomial ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    A.comp (X + 1) * B * (X + 1) ^ R ≠ A * B.comp (X + 1) * (X + C α) ^ R := by
  intro heq
  have hA1 : A.comp (X + 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => r.comp (X - 1)) h0
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
    exact hA h1
  have hB1 : B.comp (X + 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => r.comp (X - 1)) h0
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
    exact hB h1
  have hX1 : (X + 1 : Polynomial ℂ) ≠ 0 := by
    rw [show (1 : Polynomial ℂ) = C 1 from rfl]; exact (monic_X_add_C 1).ne_zero
  have hXα : (X + C α : Polynomial ℂ) ≠ 0 := (monic_X_add_C α).ne_zero
  have hcm := congrArg (fun p => cosetMult p (-α)) heq
  rw [cosetMult_mul (mul_ne_zero hA1 hB) (pow_ne_zero R hX1) (-α),
      cosetMult_mul hA1 hB (-α), cosetMult_pow hX1 R (-α),
      cosetMult_mul (mul_ne_zero hA hB1) (pow_ne_zero R hXα) (-α),
      cosetMult_mul hA hB1 (-α), cosetMult_pow hXα R (-α),
      cosetMult_comp_X_add_one A (-α), cosetMult_comp_X_add_one B (-α)] at hcm
  have h1 : cosetMult (X + 1) (-α) = 0 := by
    rw [show (1 : Polynomial ℂ) = C 1 from rfl, cosetMult_X_add_C, ite_eq_right_iff]
    rintro ⟨k, hk⟩
    exact absurd (show α = ((k + 1 : ℤ) : ℂ) by push_cast; linear_combination hk) (hα (k + 1))
  have h2 : cosetMult (X + C α) (-α) = 1 := by
    rw [cosetMult_X_add_C, ite_eq_left_iff]
    intro h; exact absurd ⟨0, by simp⟩ h
  rw [h1, h2] at hcm
  omega

end Stage11ImpossibilityExt
