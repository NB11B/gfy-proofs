import Mathlib
import OperatorMapStage10DD

/-!
# Ore Seeds, Multi-Base Commutation, Gamma-Gauge Collapse, and Borel Conjugation

Formalization of Targets 1, 2, 4, and 5 from the fractal-equation pattern audit:
1. Exact power-series seed equations for Cantor EGF and Takagi EGF, from explicit
   coefficient recurrences matching `series_ops.py`.
2. Multi-base commutation rules in normal form on `PowerSeries ℚ`.
4. Exact Gamma-gauge collapse for fractional integrals `J^α`, plus the `H` and `M_x`
   Gamma-gauge pullback identities.
5. Extended Borel conjugation dictionary for OGF operators (`J^2`, `J_q`, differential
   forms, and OGF fixed-point equations).

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators
open OperatorMapStage10DD

namespace OreLean

-- ============================================================================
-- Section 1 (Target 1): Seed Equations for Cantor EGF and Takagi EGF
-- ============================================================================

/-- Target 1a (Cantor EGF seed equation):
    `(1 - ((1 + e^{2x/3})/2) S_{1/3}) cantorEGF = 0`,
    re-expressed directly from `OperatorMapStage10DD.cantorEGF_satisfies_eq`. -/
theorem cantorEGF_seed_eq :
    cantorEGF - cantorA * S (1 / 3 : ℚ) cantorEGF = 0 := by
  rw [sub_eq_zero]
  exact cantorEGF_satisfies_eq

/-- First tent integral `I₁(k) = 1 / ((k + 2) * 2^(k + 2))` matching `series_ops.py`. -/
def takagiI1 (k : ℕ) : ℚ :=
  1 / (((k : ℚ) + 2) * (2 : ℚ) ^ (k + 2))

/-- Second tent integral `I₂(k)` matching `series_ops.py`. -/
def takagiI2 (k : ℕ) : ℚ :=
  (1 / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 2)) -
    (1 / (((k : ℚ) + 1) * (2 : ℚ) ^ (k + 1)) - 1 / (((k : ℚ) + 2) * (2 : ℚ) ^ (k + 2)))

/-- Exact closed form of the tent-moment sum `I₁(k) + I₂(k)`. -/
theorem takagiI1_add_I2 (k : ℕ) :
    takagiI1 k + takagiI2 k = (1 - (1 / 2 : ℚ) ^ (k + 1)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  unfold takagiI1 takagiI2
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have h2p : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
  have h2p2 : (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) := by ring
  rw [h2p2, one_div_pow]
  field_simp [h1, h2, h2p]
  ring

/-- Explicit Takagi moment sequence `τ_k` defined by strong recursion matching
    `takagi_moments` in `series_ops.py`. -/
def takagiMoment : ℕ → ℚ
  | k =>
    (takagiI1 k + takagiI2 k +
      (1 / (2 : ℚ) ^ (k + 2)) *
        ∑ j : Fin k, ((k.choose j.val : ℚ) * takagiMoment j.val)) /
    (1 - 1 / (2 : ℚ) ^ (k + 1))
termination_by k => k
decreasing_by exact j.isLt

lemma one_sub_inv_two_pow_succ_ne_zero (k : ℕ) :
    (1 : ℚ) - 1 / (2 : ℚ) ^ (k + 1) ≠ 0 := by
  have h2 : (2 : ℚ) ^ (k + 1) ≥ 2 := by
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    simpa using this
  have hlt : 1 / (2 : ℚ) ^ (k + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Unfolded recurrence for `takagiMoment k`. -/
lemma takagiMoment_recurrence (k : ℕ) :
    (1 - 1 / (2 : ℚ) ^ (k + 1)) * takagiMoment k =
      takagiI1 k + takagiI2 k +
        (1 / (2 : ℚ) ^ (k + 2)) * ∑ j ∈ Finset.range k, (k.choose j : ℚ) * takagiMoment j := by
  have hne := one_sub_inv_two_pow_succ_ne_zero k
  conv_lhs => rw [takagiMoment]
  rw [mul_div_cancel₀ _ hne]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℚ) * takagiMoment j) k

/-- Explicit Takagi EGF `T(x) = ∑_{k ≥ 0} (τ_k / k!) x^k`. -/
noncomputable def takagiEGF : PowerSeries ℚ :=
  PowerSeries.mk fun k => takagiMoment k / (k.factorial : ℚ)

/-- The Takagi dilation weight `a_T(x) = (1 + e^{x/2}) / 4`. -/
noncomputable def takagiA : PowerSeries ℚ :=
  PowerSeries.C (1 / 4 : ℚ) * (1 + expSeries (1 / 2 : ℚ))

/-- The Takagi right-hand side `R_T(x) = ∑_{k ≥ 0} ((1 - 2^{-(k+1)}) / (k+2)!) x^k`. -/
noncomputable def takagiRHS : PowerSeries ℚ :=
  PowerSeries.mk fun k => (1 - (1 / 2 : ℚ) ^ (k + 1)) / ((k + 2).factorial : ℚ)

@[simp] lemma coeff_takagiEGF (k : ℕ) :
    PowerSeries.coeff k takagiEGF = takagiMoment k / (k.factorial : ℚ) := by
  simp [takagiEGF]

@[simp] lemma coeff_takagiRHS (k : ℕ) :
    PowerSeries.coeff k takagiRHS = (1 - (1 / 2 : ℚ) ^ (k + 1)) / ((k + 2).factorial : ℚ) := by
  simp [takagiRHS]

/-- Exponential multiplication law: `expSeries ρ₁ * expSeries ρ₂ = expSeries (ρ₁ + ρ₂)`. -/
theorem expSeries_mul (ρ₁ ρ₂ : ℚ) :
    expSeries ρ₁ * expSeries ρ₂ = expSeries (ρ₁ + ρ₂) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (expSeries ρ₁) * PowerSeries.coeff j (expSeries ρ₂))]
  simp only [expSeries, PowerSeries.coeff_mk]
  rw [add_pow]
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
  have hnkfac : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hfac, hkfac, hnkfac]
  rw [← hchoose]
  ring

@[simp] lemma expSeries_zero : expSeries 0 = 1 := by
  ext n
  cases n with
  | zero => simp [expSeries]
  | succ n => simp [expSeries]

/-- Removable singularity identity: `x^2 * takagiRHS = (1 - e^{x/2})^2`. -/
theorem takagiRHS_mul_X_sq :
    PowerSeries.X ^ 2 * takagiRHS = (1 - expSeries (1 / 2 : ℚ)) ^ 2 := by
  have hsq : (1 - expSeries (1 / 2 : ℚ)) ^ 2 =
      1 - PowerSeries.C (2 : ℚ) * expSeries (1 / 2 : ℚ) + expSeries (1 : ℚ) := by
    have hmul : expSeries (1 / 2 : ℚ) * expSeries (1 / 2 : ℚ) = expSeries (1 : ℚ) := by
      rw [expSeries_mul]; norm_num
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    calc
      (1 - expSeries (1 / 2 : ℚ)) ^ 2
          = 1 - 2 * expSeries (1 / 2 : ℚ) + expSeries (1 / 2 : ℚ) * expSeries (1 / 2 : ℚ) := by ring
      _ = 1 - PowerSeries.C (2 : ℚ) * expSeries (1 / 2 : ℚ) + expSeries (1 : ℚ) := by rw [hmul, h2]
  rw [hsq]
  have hX2 : PowerSeries.X ^ 2 * takagiRHS = Mx (Mx takagiRHS) := by
    simp only [Mx, pow_two, mul_assoc]
  rw [hX2]
  ext n
  cases n with
  | zero =>
    simp [coeff_Mx_zero, expSeries]
    norm_num
  | succ m =>
    cases m with
    | zero =>
      simp [coeff_Mx_succ, coeff_Mx_zero, expSeries]
    | succ k =>
      rw [coeff_Mx_succ, coeff_Mx_succ]
      simp only [coeff_takagiRHS, map_add, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, expSeries, PowerSeries.coeff_mk]
      have hne : k + 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, zero_sub, one_pow]
      have hfac : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
      have hpow : (2 : ℚ) * (1 / 2 : ℚ) ^ (k + 2) = (1 / 2 : ℚ) ^ (k + 1) := by
        rw [pow_succ]; ring
      field_simp [hfac]
      linarith

/-- Target 1b (Takagi EGF seed equation):
    `(1 - ((1 + e^{x/2})/4) S_{1/2}) takagiEGF = takagiRHS`. -/
theorem takagiEGF_seed_eq :
    takagiEGF - takagiA * S (1 / 2 : ℚ) takagiEGF = takagiRHS := by
  ext k
  simp only [map_sub, coeff_takagiEGF, coeff_takagiRHS, takagiA, mul_assoc,
    PowerSeries.coeff_C_mul]
  rw [one_add_mul, map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (expSeries (1 / 2 : ℚ)) *
        PowerSeries.coeff j (S (1 / 2 : ℚ) takagiEGF))]
  simp only [coeff_S, coeff_takagiEGF, expSeries, PowerSeries.coeff_mk]
  have hrec := takagiMoment_recurrence k
  have hI := takagiI1_add_I2 k
  rw [hI] at hrec
  have hsum_eq :
      ∑ i ∈ Finset.range (k + 1),
        (1 / 2 : ℚ) ^ i / (i.factorial : ℚ) *
          ((1 / 2 : ℚ) ^ (k - i) * (takagiMoment (k - i) / ((k - i).factorial : ℚ))) =
      ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * takagiMoment j := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun j =>
      ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) * ((k.choose j : ℚ) * takagiMoment j)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - 1 - i = k - i := by omega
    rw [hsub]
    have hchoose : (k.choose (k - i) : ℚ) * ((k - i).factorial : ℚ) * (i.factorial : ℚ) =
        (k.factorial : ℚ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k i)
      have hkk : k - (k - i) = i := Nat.sub_sub_self hle
      rw [hkk] at hc
      exact_mod_cast hc
    have hpow : (1 / 2 : ℚ) ^ i * (1 / 2 : ℚ) ^ (k - i) = (1 / 2 : ℚ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
    have hifac : (i.factorial : ℚ) ≠ 0 := by positivity
    have hkifac : ((k - i).factorial : ℚ) ≠ 0 := by positivity
    calc
      (1 / 2 : ℚ) ^ i / (i.factorial : ℚ) *
          ((1 / 2 : ℚ) ^ (k - i) * (takagiMoment (k - i) / ((k - i).factorial : ℚ)))
          = ((1 / 2 : ℚ) ^ i * (1 / 2 : ℚ) ^ (k - i)) * takagiMoment (k - i) /
              ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) := by ring
      _ = (1 / 2 : ℚ) ^ k * takagiMoment (k - i) /
              ((i.factorial : ℚ) * ((k - i).factorial : ℚ)) := by rw [hpow]
      _ = (1 / 2 : ℚ) ^ k / (k.factorial : ℚ) *
              ((k.choose (k - i) : ℚ) * takagiMoment (k - i)) := by
            field_simp [hkfac, hifac, hkifac]
            rw [← hchoose]; ring
  rw [hsum_eq, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul]
  have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
  have hfac2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac2]
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have h2p2 : (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k := by ring
  have h2p1 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by ring
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  simp only [one_div_pow, h2p2, h2p1] at hrec ⊢
  field_simp [hkfac, h1, h2, h2k] at hrec ⊢
  linarith

/-- Cleared-denominator Takagi EGF seed equation:
    `x^2 * (T - ((1 + e^{x/2})/4) S_{1/2} T) = (1 - e^{x/2})^2`. -/
theorem takagiEGF_seed_eq_cleared :
    PowerSeries.X ^ 2 * (takagiEGF - takagiA * S (1 / 2 : ℚ) takagiEGF) =
      (1 - expSeries (1 / 2 : ℚ)) ^ 2 := by
  rw [takagiEGF_seed_eq, takagiRHS_mul_X_sq]

/-- Uniqueness of the Takagi EGF from its functional equation. -/
theorem takagiEGF_unique {T : PowerSeries ℚ}
    (hT : T - takagiA * S (1 / 2 : ℚ) T = takagiRHS) : T = takagiEGF := by
  have hdiff : (T - takagiEGF) = takagiA * S (1 / 2 : ℚ) (T - takagiEGF) := by
    have h1 : T - takagiEGF - takagiA * S (1 / 2 : ℚ) (T - takagiEGF) = 0 := by
      rw [map_sub, mul_sub]
      calc
        T - takagiEGF - (takagiA * S (1 / 2 : ℚ) T - takagiA * S (1 / 2 : ℚ) takagiEGF)
            = (T - takagiA * S (1 / 2 : ℚ) T) -
                (takagiEGF - takagiA * S (1 / 2 : ℚ) takagiEGF) := by ring
        _ = takagiRHS - takagiRHS := by rw [hT, takagiEGF_seed_eq]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp h1
  suffices h0 : ∀ n : ℕ, PowerSeries.coeff n (T - takagiEGF) = 0 by
    ext n
    have := h0 n
    rw [map_sub, sub_eq_zero] at this
    exact this
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcn : PowerSeries.coeff n (T - takagiEGF) =
        PowerSeries.coeff n (takagiA * S (1 / 2 : ℚ) (T - takagiEGF)) := by
      rw [← hdiff]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i takagiA *
        PowerSeries.coeff j (S (1 / 2 : ℚ) (T - takagiEGF)))] at hcn
    have hsum : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i takagiA * PowerSeries.coeff (n - i) (S (1 / 2 : ℚ) (T - takagiEGF)) =
        PowerSeries.coeff 0 takagiA * PowerSeries.coeff n (S (1 / 2 : ℚ) (T - takagiEGF)) := by
      rw [Finset.sum_range_succ']
      have hzero : ∑ i ∈ Finset.range n,
          PowerSeries.coeff (i + 1) takagiA *
            PowerSeries.coeff (n - (i + 1)) (S (1 / 2 : ℚ) (T - takagiEGF)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : n - (i + 1) < n := by
          have := Finset.mem_range.mp hi; omega
        rw [coeff_S, ih _ hlt, mul_zero, mul_zero]
      rw [hzero, zero_add, Nat.sub_zero]
    rw [hsum, coeff_S] at hcn
    have ha0 : PowerSeries.coeff 0 takagiA = 1 / 2 := by
      simp [takagiA, expSeries]; norm_num
    rw [ha0] at hcn
    have hne : (1 : ℚ) - (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ n ≠ 0 := by
      have : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ n = 1 / (2 : ℚ) ^ (n + 1) := by
        rw [← pow_succ', one_div_pow]
      rw [this]
      exact one_sub_inv_two_pow_succ_ne_zero n
    have hmul : (1 - (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ n) * PowerSeries.coeff n (T - takagiEGF) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne

-- ============================================================================
-- Section 2 (Target 2): Multi-Base Commutation Rules on PowerSeries ℚ
-- ============================================================================

lemma S_C (a c : ℚ) : S a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [S, PowerSeries.coeff_rescale]
  | succ n => simp [S, PowerSeries.coeff_rescale]

/-- Iterated derivative commuting past dilation: `D^[i] (S b f) = b^i * S b (D^[i] f)`. -/
theorem D_iter_comp_S (i : ℕ) (b : ℚ) (f : PowerSeries ℚ) :
    (D : PowerSeries ℚ → PowerSeries ℚ)^[i] (S b f) =
      PowerSeries.C (b ^ i) * S b ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] f) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [D_mul]
    have hDC : D (PowerSeries.C (b ^ i)) = 0 := by ext n; simp [D]
    rw [hDC, zero_mul, zero_add, D_comp_S, PowerSeries.smul_eq_C_mul]
    rw [← mul_assoc, ← map_mul, mul_comm (b ^ i) b, ← pow_succ']

/-- Target 2a: Normal-form composition of dilation-derivative monomials:
    `(S_a ∘ D^i) ∘ (S_b ∘ D^j) = b^i * (S_{a*b} ∘ D^{i+j})`. -/
theorem S_D_iter_comp_S_D_iter (a b : ℚ) (i j : ℕ) (f : PowerSeries ℚ) :
    S a ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] (S b ((D : PowerSeries ℚ → PowerSeries ℚ)^[j] f))) =
      PowerSeries.C (b ^ i) * S (a * b) ((D : PowerSeries ℚ → PowerSeries ℚ)^[i + j] f) := by
  rw [D_iter_comp_S, map_mul, S_C, S_comp_S, ← Function.iterate_add_apply]

/-- Target 2b: Left action of `D` on a normal-form term `C * S_a (D^i f)`:
    `D (C * S_a (D^i f)) = D C * S_a (D^i f) + a * C * S_a (D^{i+1} f)`. -/
theorem D_comp_mul_S_D_iter (a : ℚ) (i : ℕ) (C f : PowerSeries ℚ) :
    D (C * S a ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] f)) =
      D C * S a ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] f) +
        PowerSeries.C a * C * S a ((D : PowerSeries ℚ → PowerSeries ℚ)^[i + 1] f) := by
  rw [D_mul, D_comp_S, PowerSeries.smul_eq_C_mul, Function.iterate_succ_apply']
  ring

/-- Target 2c: Left action of `S_b` on a normal-form term `C * S_a (D^i f)`:
    `S_b (C * S_a (D^i f)) = S_b C * S_{b*a} (D^i f)`. -/
theorem S_comp_mul_S_D_iter (b a : ℚ) (i : ℕ) (C f : PowerSeries ℚ) :
    S b (C * S a ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] f)) =
      S b C * S (b * a) ((D : PowerSeries ℚ → PowerSeries ℚ)^[i] f) := by
  rw [map_mul, S_comp_S]

-- ============================================================================
-- Section 3 (Target 4): Gamma-Gauge Collapse and Pullback Identities
-- ============================================================================

/-- Gamma-unweighting map `c̃_n = c_n * (β + 1)_n / n!`. -/
noncomputable def gammaUnweight (β : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n f * rising (β + 1) n / (n.factorial : ℚ)

@[simp] lemma coeff_gammaUnweight (β : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (gammaUnweight β f) =
      PowerSeries.coeff n f * rising (β + 1) n / (n.factorial : ℚ) := by
  simp [gammaUnweight]

/-- Fractional integral `J^α` on `x^β / Γ(β+1) * f(x)`, where `β + α = m + r`,
    matching `op_J_alpha` in `series_ops.py`:
    `[x^{n+m}] = c_n * (β + 1)_n / (r + 1)_{n+m}` and `0` for degree `< m`. -/
noncomputable def opJAlpha (β : ℚ) (m : ℕ) (r : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k < m then 0
    else PowerSeries.coeff (k - m) f * rising (β + 1) (k - m) / rising (r + 1) k

/-- Closed form for the `m`-fold integral `J^[m] g`. -/
lemma coeff_J_iter (m : ℕ) (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (J^[m] g) =
      if k < m then 0
      else PowerSeries.coeff (k - m) g * ((k - m).factorial : ℚ) / (k.factorial : ℚ) := by
  induction m generalizing k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hfac : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hfac]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [coeff_J_succ, ih k]
      by_cases hkm : k < m
      · have hkm' : k + 1 < m + 1 := by omega
        simp [hkm, hkm']
      · have hkm' : ¬ (k + 1 < m + 1) := by omega
        simp only [hkm, hkm', ↓reduceIte, Nat.add_sub_add_right]
        rw [Nat.factorial_succ]
        push_cast
        have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
        have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp [h1, h2]

/-- Target 4a (Gamma-gauge collapse):
    For any `β : ℚ`, `m : ℕ`, and `r : ℚ` with `-1 < r` (in particular `r ∈ [0, 1)`),
    `gammaUnweight r (opJAlpha β m r f) = J^[m] (gammaUnweight β f)`. -/
theorem gammaUnweight_JAlpha {β r : ℚ} (hr : -1 < r) (m : ℕ) (f : PowerSeries ℚ) :
    gammaUnweight r (opJAlpha β m r f) = J^[m] (gammaUnweight β f) := by
  ext k
  rw [coeff_gammaUnweight, coeff_J_iter]
  simp only [opJAlpha, PowerSeries.coeff_mk]
  split_ifs with hk
  · simp
  · rw [coeff_gammaUnweight]
    have hrpos : 0 < rising (r + 1) k := rising_pos_of_pos (by linarith) k
    have hrne : rising (r + 1) k ≠ 0 := ne_of_gt hrpos
    have hfac1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfac2 : ((k - m).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hrne, hfac1, hfac2]

/-- Corollary: at `β = 0, m = 0` (e.g. `J^{1/2}` or `J^{1/3}` on an unweighted series),
    Gamma-unweighting `opJAlpha 0 0 α f` recovers `f` identically. -/
theorem gammaUnweight_JAlpha_zero_offset {α : ℚ} (hα : -1 < α) (f : PowerSeries ℚ) :
    gammaUnweight α (opJAlpha 0 0 α f) = f := by
  rw [gammaUnweight_JAlpha hα 0 f]
  simp only [Function.iterate_zero_apply]
  ext n
  rw [coeff_gammaUnweight]
  have hr : rising (0 + 1 : ℚ) n = (n.factorial : ℚ) := by
    induction n with
    | zero => simp [rising]
    | succ n ih =>
      rw [rising_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [hr]
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hfac]

/-- Hadamard integral `H_β` on `x^β / Γ(β+1) * f(x)` for `β > 0`:
    `[x^n] H_β(f) = c_n / (n + β)`, matching `op_H` in `series_ops.py`. -/
noncomputable def opHBeta (β : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n f / ((n : ℚ) + β)

/-- Target 4b (Gamma-gauge pullback for `H` at `β > 0`):
    `(x D + β) (gammaUnweight β (opHBeta β f)) = gammaUnweight β f`. -/
theorem gammaUnweight_HBeta {β : ℚ} (hβ : 0 < β) (f : PowerSeries ℚ) :
    Mx (D (gammaUnweight β (opHBeta β f))) + PowerSeries.C β * gammaUnweight β (opHBeta β f) =
      gammaUnweight β f := by
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_gammaUnweight, opHBeta, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [coeff_Mx_zero, zero_add, Nat.cast_zero, rising, Nat.factorial_zero,
      Nat.cast_one, div_one]
    have hβne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβne]
  | succ n =>
    rw [coeff_Mx_succ, coeff_D, coeff_gammaUnweight]
    simp only [PowerSeries.coeff_mk]
    have hne : ((n + 1 : ℕ) : ℚ) + β ≠ 0 := by positivity
    have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne, hfac]

/-- Target 4c (Gamma-gauge pullback for `M_x` at any `β`):
    `D (gammaUnweight β (Mx f)) = Mx (D (gammaUnweight β f)) + (β + 1) * gammaUnweight β f`. -/
theorem gammaUnweight_Mx (β : ℚ) (f : PowerSeries ℚ) :
    D (gammaUnweight β (Mx f)) =
      Mx (D (gammaUnweight β f)) + PowerSeries.C (β + 1) * gammaUnweight β f := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul]
  simp only [coeff_D, coeff_gammaUnweight, coeff_Mx_succ, rising_succ, Nat.factorial_succ]
  cases n with
  | zero =>
    simp only [coeff_Mx_zero, zero_add, Nat.cast_zero, rising, Nat.factorial_zero, Nat.cast_one]
    ring
  | succ n =>
    rw [coeff_Mx_succ, coeff_D, coeff_gammaUnweight]
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast at h1 h2 ⊢
    field_simp [h1, h2, hfac]
    ring

-- ============================================================================
-- Section 4 (Target 5): Extended Borel Conjugation Dictionary
-- ============================================================================

lemma Borel_add (f g : PowerSeries ℚ) :
    OperatorMapStage10DD.Borel (f + g) =
      OperatorMapStage10DD.Borel f + OperatorMapStage10DD.Borel g := by
  ext n
  simp [OperatorMapStage10DD.Borel, add_div]

/-- Target 5a: Borel conjugation of `J^2`. -/
theorem Borel_J2 (f : PowerSeries ℚ) :
    OperatorMapStage10DD.Borel (J (J f)) = H (J (H (J (OperatorMapStage10DD.Borel f)))) := by
  rw [Borel_J, Borel_J]

/-- Target 5b: Borel conjugation of `J_q`: `Borel (J_q f) = H (J_q (Borel f))`. -/
theorem Borel_Jq (q : ℚ) (f : PowerSeries ℚ) :
    OperatorMapStage10DD.Borel (Jq q f) = H (Jq q (OperatorMapStage10DD.Borel f)) := by
  ext n
  cases n with
  | zero => simp [Jq, OperatorMapStage10DD.Borel, H]
  | succ n =>
    simp only [coeff_Borel, coeff_H_succ, coeff_Jq_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2]

/-- Target 5c: Differential Borel rule for `M_x`: `D (Borel (M_x f)) = Borel f`. -/
theorem Borel_Mx_diff (f : PowerSeries ℚ) :
    D (OperatorMapStage10DD.Borel (Mx f)) = OperatorMapStage10DD.Borel f := by
  rw [Borel_Mx, D_comp_J]

/-- Target 5d: Differential Borel rule for `J`: `D (M_x (D (Borel (J f)))) = Borel f`. -/
theorem Borel_J_diff (f : PowerSeries ℚ) :
    D (Mx (D (OperatorMapStage10DD.Borel (J f)))) = OperatorMapStage10DD.Borel f := by
  rw [Borel_J, Mx_comp_D_comp_H]
  have hc0 : PowerSeries.constantCoeff (J (OperatorMapStage10DD.Borel f)) = 0 := by simp [J]
  rw [hc0, map_zero, sub_zero, D_comp_J]

/-- Target 5e: Differential Borel rule for `J_q`:
    `(I - S_q) (M_x (D (Borel (J_q f)))) = (1 - q) * M_x (Borel f)`. -/
theorem Borel_Jq_diff {q : ℚ} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (f : PowerSeries ℚ) :
    Mx (D (OperatorMapStage10DD.Borel (Jq q f))) - S q (Mx (D (OperatorMapStage10DD.Borel (Jq q f)))) =
      PowerSeries.C (1 - q) * Mx (OperatorMapStage10DD.Borel f) := by
  rw [Borel_Jq, Mx_comp_D_comp_H]
  have hc0 : PowerSeries.constantCoeff (Jq q (OperatorMapStage10DD.Borel f)) = 0 := by simp [Jq]
  rw [hc0, map_zero, sub_zero, ← PowerSeries.smul_eq_C_mul]
  exact I_sub_S_comp_Jq hq (OperatorMapStage10DD.Borel f)

/-- Target 5f: Borel conjugation of `Fix(f; M_x)`:
    if `g = f + M_x g`, then `D (Borel g) - Borel g = D (Borel f)`. -/
theorem Borel_Fix_Mx {f g : PowerSeries ℚ} (hg : g = f + Mx g) :
    D (OperatorMapStage10DD.Borel g) - OperatorMapStage10DD.Borel g =
      D (OperatorMapStage10DD.Borel f) := by
  have hB : OperatorMapStage10DD.Borel g =
      OperatorMapStage10DD.Borel f + J (OperatorMapStage10DD.Borel g) := by
    conv_lhs => rw [hg]
    rw [Borel_add, Borel_Mx]
  have hD : D (OperatorMapStage10DD.Borel g) =
      D (OperatorMapStage10DD.Borel f) + OperatorMapStage10DD.Borel g := by
    conv_lhs => rw [hB]
    rw [map_add, D_comp_J]
  rw [hD]; ring

/-- Target 5g: Borel conjugation of `Fix(f; J)`:
    if `g = f + J g`, then `D (M_x (D (Borel g))) - Borel g = D (M_x (D (Borel f)))`. -/
theorem Borel_Fix_J {f g : PowerSeries ℚ} (hg : g = f + J g) :
    D (Mx (D (OperatorMapStage10DD.Borel g))) - OperatorMapStage10DD.Borel g =
      D (Mx (D (OperatorMapStage10DD.Borel f))) := by
  have hB : OperatorMapStage10DD.Borel g =
      OperatorMapStage10DD.Borel f + OperatorMapStage10DD.Borel (J g) := by
    conv_lhs => rw [hg]; rw [Borel_add]
  have hD : D (Mx (D (OperatorMapStage10DD.Borel g))) =
      D (Mx (D (OperatorMapStage10DD.Borel f))) + OperatorMapStage10DD.Borel g := by
    conv_lhs => rw [hB]
    rw [map_add, Mx, mul_add, map_add]
    change D (Mx (D (OperatorMapStage10DD.Borel f))) +
      D (Mx (D (OperatorMapStage10DD.Borel (J g)))) =
      D (Mx (D (OperatorMapStage10DD.Borel f))) + OperatorMapStage10DD.Borel g
    rw [Borel_J_diff]
  rw [hD]; ring

/-- Target 5h: Borel conjugation of `Fix(f; J_q)`:
    if `g = f + J_q g`, then
    `(I - S_q)(M_x (D (Borel g))) - (1 - q) M_x (Borel g) = (I - S_q)(M_x (D (Borel f)))`. -/
theorem Borel_Fix_Jq {q : ℚ} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) {f g : PowerSeries ℚ}
    (hg : g = f + Jq q g) :
    (Mx (D (OperatorMapStage10DD.Borel g)) - S q (Mx (D (OperatorMapStage10DD.Borel g)))) -
        PowerSeries.C (1 - q) * Mx (OperatorMapStage10DD.Borel g) =
      Mx (D (OperatorMapStage10DD.Borel f)) - S q (Mx (D (OperatorMapStage10DD.Borel f))) := by
  have hB : OperatorMapStage10DD.Borel g =
      OperatorMapStage10DD.Borel f + OperatorMapStage10DD.Borel (Jq q g) := by
    conv_lhs => rw [hg]; rw [Borel_add]
  have hMD : Mx (D (OperatorMapStage10DD.Borel g)) =
      Mx (D (OperatorMapStage10DD.Borel f)) + Mx (D (OperatorMapStage10DD.Borel (Jq q g))) := by
    conv_lhs => rw [hB]
    simp only [map_add, Mx, mul_add]
  rw [hMD, map_add]
  have hJq := Borel_Jq_diff hq g
  calc
    (Mx (D (OperatorMapStage10DD.Borel f)) + Mx (D (OperatorMapStage10DD.Borel (Jq q g))) -
        (S q (Mx (D (OperatorMapStage10DD.Borel f))) + S q (Mx (D (OperatorMapStage10DD.Borel (Jq q g)))))) -
        PowerSeries.C (1 - q) * Mx (OperatorMapStage10DD.Borel g)
        = (Mx (D (OperatorMapStage10DD.Borel f)) - S q (Mx (D (OperatorMapStage10DD.Borel f)))) +
            ((Mx (D (OperatorMapStage10DD.Borel (Jq q g))) - S q (Mx (D (OperatorMapStage10DD.Borel (Jq q g))))) -
              PowerSeries.C (1 - q) * Mx (OperatorMapStage10DD.Borel g)) := by ring
    _ = Mx (D (OperatorMapStage10DD.Borel f)) - S q (Mx (D (OperatorMapStage10DD.Borel f))) := by
          rw [hJq, sub_self, add_zero]

end OreLean
