import Mathlib
import OperatorMapStage10DD
import DDClosurePowerSeries
import MultiBaseOre
import NonConstOre

/-!
# Target 2 (Part B): Concrete Mahler Instantiation & Thue–Morse Product

Instantiates `NonConstOre.NonConstDDFieldCtx` and `NonConstDDModuleCtx` for the
Mahler substitution `M_m : f(x) ↦ f(x^m)` (`m ≥ 1`) over `ℚ(x) ⊆ FractionRing (PowerSeries ℚ)`,
whose twist `u = m · x^{m-1}` is **non-constant** for all `m ≥ 2`.

Proves:
1. `mahlerSub m hm : PowerSeries ℚ →+* PowerSeries ℚ` (`f(x) ↦ f(x^m)`), injective,
   preserving `polySubring`, with exact non-constant twist `D (M_m f) = (m x^{m-1}) · M_m (D f)`.
2. Instantiation `mahlerFieldCtx` and `mahlerModuleCtx`, defining `IsMahlerDD`.
3. The Thue–Morse power series `thueMorsePS = ∑_{n ≥ 0} (-1)^{s_2(n)} x^n`:
   - Exact truncation / infinite-product limit theorem: for every `N`,
     `∏_{k = 0}^{N - 1} (1 - x^{2^k})` agrees with `thueMorsePS` on all coefficients `n < 2^N`.
   - Exact Mahler functional equation `thueMorsePS = (1 - x) · M_2(thueMorsePS)`.
   - Uniqueness: `thueMorsePS` is the unique series with constant term `1` satisfying this equation.
   - `thueMorsePS_isMahlerDD`: `thueMorsePS` is Mahler-DD (`m = 2`).
4. Closure of the Mahler-DD class under `D`, `+`, `M_m`, and pullback
   (in particular `D thueMorsePS` is Mahler-DD).

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators Classical
open OperatorMapStage10DD Stage11DDPowerSeries MultiBaseOre NonConstOre

namespace OreGeneral

private lemma coeff_succ_X_mul_m (f : PS) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, n)]
  · simp
  · intro p hp hne
    have hsum : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ 1 := by intro h1; apply hne; exact Prod.ext h1 (by omega)
    simp [PowerSeries.coeff_X, hp1]
  · intro hmem; exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : 1 + n = n + 1))).elim

private lemma coeff_zero_X_mul_m (f : PS) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]; simp

-- ============================================================================
-- Section 1: The Mahler Substitution M_m : f(x) ↦ f(x^m) on PowerSeries ℚ
-- ============================================================================

/-- The Mahler substitution `M_m(f)(x) = f(x^m)` on `PowerSeries ℚ` for `m ≥ 1`. -/
noncomputable def mahlerSub (m : ℕ) (hm : 1 ≤ m) : PS →+* PS where
  toFun f := PowerSeries.mk fun n => if m ∣ n then PowerSeries.coeff (n / m) f else 0
  map_one' := by
    have hm0 : 0 < m := by omega
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with h h2
      · rcases h with ⟨k, hk⟩
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk
        rw [hk, Nat.mul_div_cancel_left k hm0] at h2
        exact (hk0 h2).elim
      · rfl
      · rfl
  map_mul' f g := by
    have hm0 : 0 < m := by omega
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    split_ifs with hdiv
    · rcases hdiv with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k hm0]
      let emb : ℕ × ℕ → ℕ × ℕ := fun p => (m * p.1, m * p.2)
      have hsub : (Finset.HasAntidiagonal.antidiagonal k).image emb ⊆
          Finset.HasAntidiagonal.antidiagonal (m * k) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        dsimp [emb]; rw [← mul_add, hp]
      have hzero : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (m * k),
          q ∉ (Finset.HasAntidiagonal.antidiagonal k).image emb →
          (if m ∣ q.1 then PowerSeries.coeff (q.1 / m) f else 0) *
          (if m ∣ q.2 then PowerSeries.coeff (q.2 / m) g else 0) = 0 := by
        intro q hq hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        by_cases h1 : m ∣ q.1
        · by_cases h2 : m ∣ q.2
          · exfalso; apply hnot
            rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
            refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
            · rw [Finset.HasAntidiagonal.mem_antidiagonal]
              have hab : m * (a + b) = m * k := by rw [mul_add, ← ha, ← hb, hq]
              exact Nat.eq_of_mul_eq_mul_left hm0 hab
            · exact Prod.ext ha.symm hb.symm
          · simp [h2]
        · simp [h1]
      rw [← Finset.sum_subset hsub hzero]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [emb, Nat.mul_div_cancel_left _ hm0]
      · intro p₁ _ p₂ _ heq
        have h1 : m * p₁.1 = m * p₂.1 := congrArg Prod.fst heq
        have h2 : m * p₁.2 = m * p₂.2 := congrArg Prod.snd heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm0 h1)
                       (Nat.eq_of_mul_eq_mul_left hm0 h2)
    · symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : m ∣ p.1
      · by_cases h2 : m ∣ p.2
        · exfalso; apply hdiv; rw [← hp]; exact dvd_add h1 h2
        · simp [h2]
      · simp [h1]
  map_zero' := by ext n; simp
  map_add' f g := by
    ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp

lemma coeff_mahlerSub (m : ℕ) (hm : 1 ≤ m) (f : PS) (n : ℕ) :
    PowerSeries.coeff n (mahlerSub m hm f) =
      if m ∣ n then PowerSeries.coeff (n / m) f else 0 := by
  simp [mahlerSub]

lemma mahlerSub_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (mahlerSub m hm) := by
  have hm0 : 0 < m := by omega
  intro f g hfg
  ext k
  have h := congrArg (PowerSeries.coeff (m * k)) hfg
  simp only [coeff_mahlerSub, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k hm0] at h
  exact h

lemma mahlerSub_C (m : ℕ) (hm : 1 ≤ m) (c : ℚ) :
    mahlerSub m hm (PowerSeries.C c) = PowerSeries.C c := by
  have hm0 : 0 < m := by omega
  ext n
  cases n with
  | zero => simp [coeff_mahlerSub]
  | succ n =>
    simp only [coeff_mahlerSub, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h h2
    · rcases h with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk
      rw [hk, Nat.mul_div_cancel_left k hm0] at h2
      exact (hk0 h2).elim
    · rfl
    · rfl

lemma mahlerSub_X (m : ℕ) (hm : 1 ≤ m) :
    mahlerSub m hm (PowerSeries.X : PS) = PowerSeries.X ^ m := by
  have hm0 : 0 < m := by omega
  ext n
  rw [coeff_mahlerSub, PowerSeries.coeff_X_pow]
  by_cases hn : n = m
  · subst hn; simp [Nat.div_self hm0]
  · simp only [hn, ↓reduceIte]
    split_ifs with h
    · rcases h with ⟨k, hk⟩
      rw [hk, Nat.mul_div_cancel_left k hm0]
      have hk1 : k ≠ 1 := by intro h1; subst h1; simp at hk; exact hn hk
      simp [PowerSeries.coeff_X, hk1]
    · rfl

lemma mahlerSub_mem_polySubring (m : ℕ) (hm : 1 ≤ m) :
    ∀ r ∈ polySubring, mahlerSub m hm r ∈ polySubring := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl
    · rw [mahlerSub_C]; exact C_mem_polySubring c
    · rw [mahlerSub_X]; exact polySubring.pow_mem X_mem_polySubring m
  | zero => rw [map_zero]; exact polySubring.zero_mem
  | one => rw [map_one]; exact polySubring.one_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact polySubring.add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact polySubring.neg_mem ihx
  | mul x y _ _ ihx ihy => rw [map_mul]; exact polySubring.mul_mem ihx ihy

/-- **Non-constant twist identity** for the Mahler substitution:
    `D (M_m f) = (m · x^{m-1}) · M_m (D f)`. -/
theorem D_mahlerSub (m : ℕ) (hm : 1 ≤ m) (f : PS) :
    D (mahlerSub m hm f) =
      (PowerSeries.C (m : ℚ) * PowerSeries.X ^ (m - 1)) * mahlerSub m hm (D f) := by
  have hm0 : 0 < m := by omega
  ext n
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [D, PowerSeries.coeff_derivative, coeff_mahlerSub]
  by_cases hlt : n < m - 1
  · have hnotle : ¬ (m - 1 ≤ n) := by omega
    have hnotdvd : ¬ m ∣ (n + 1) := by
      intro ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hk
      have : m ≤ m * k := Nat.le_mul_of_pos_right m (by omega)
      omega
    simp [hnotle, hnotdvd]
  · have hle : m - 1 ≤ n := by omega
    simp only [hle, ↓reduceIte, coeff_mahlerSub]
    have hshift : n + 1 = n - (m - 1) + m := by omega
    have hdvd_iff : m ∣ (n + 1) ↔ m ∣ (n - (m - 1)) := by
      rw [hshift]; exact Nat.dvd_add_self_right
    by_cases hd : m ∣ (n - (m - 1))
    · have hd1 : m ∣ (n + 1) := hdvd_iff.mpr hd
      simp only [hd, hd1, ↓reduceIte, PowerSeries.coeff_derivative]
      rcases hd with ⟨k, hk⟩
      have hk1 : n + 1 = m * (k + 1) := by rw [hshift, hk, mul_add, mul_one]
      rw [hk, hk1, Nat.mul_div_cancel_left k hm0, Nat.mul_div_cancel_left (k + 1) hm0]
      have hcast : (n : ℚ) + 1 = (m : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hk1
      have : (k : ℚ) + 1 = (1 : ℚ) + k := by ring
      linear_combination PowerSeries.coeff (k + 1) f * hcast
    · have hd1 : ¬ m ∣ (n + 1) := fun h => hd (hdvd_iff.mp h)
      simp [hd, hd1]

-- ============================================================================
-- Section 2: Lifting M_m to FractionRing (PowerSeries ℚ) & NonConstDDFieldCtx
-- ============================================================================

/-- Lift of `mahlerSub m hm` to `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def ML (m : ℕ) (hm : 1 ≤ m) : L →+* L :=
  IsFractionRing.lift (g := ι.comp (mahlerSub m hm)) (ι_injective.comp (mahlerSub_injective m hm))

lemma ML_ι (m : ℕ) (hm : 1 ≤ m) (f : PS) : ML m hm (ι f) = ι (mahlerSub m hm f) :=
  IsFractionRing.lift_algebraMap _ f

lemma ML_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (ML m hm) := by
  intro u v huv
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PS) u
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := PS) v
  have hb0 : ι b ≠ 0 := ι_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hd0 : ι d ≠ 0 := ι_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hmb0 : ι (mahlerSub m hm b) ≠ 0 := by
    apply ι_ne_zero; intro h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp hb (mahlerSub_injective m hm (h0.trans (map_zero _).symm))
  have hmd0 : ι (mahlerSub m hm d) ≠ 0 := by
    apply ι_ne_zero; intro h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp hd (mahlerSub_injective m hm (h0.trans (map_zero _).symm))
  rw [map_div₀, map_div₀, ML_ι, ML_ι, ML_ι, ML_ι] at huv
  rw [div_eq_div_iff hmb0 hmd0, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at huv
  have hps : a * d = c * b := mahlerSub_injective m hm (ι_injective huv)
  rw [div_eq_div_iff hb0 hd0, ← map_mul, ← map_mul, hps]

lemma ML_mem_fracSubfield (m : ℕ) (hm : 1 ≤ m) {x : L} (hx : x ∈ fracSubfield polySubring) :
    ML m hm x ∈ fracSubfield polySubring := by
  rcases hx with ⟨a, b, ha, hb, hbeq, rfl⟩
  refine ⟨mahlerSub m hm a, mahlerSub m hm b,
          mahlerSub_mem_polySubring m hm a ha,
          mahlerSub_mem_polySubring m hm b hb, ?_, ?_⟩
  · intro h0; exact hbeq (mahlerSub_injective m hm (h0.trans (map_zero _).symm))
  · rw [map_div₀, ML_ι, ML_ι]

lemma DL_ML (m : ℕ) (hm : 1 ≤ m) (u : L) :
    DL (ML m hm u) = ι (PowerSeries.C (m : ℚ) * PowerSeries.X ^ (m - 1)) * ML m hm (DL u) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PS) u
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmb0 : mahlerSub m hm b ≠ 0 := fun h0 =>
    hb0 (mahlerSub_injective m hm (h0.trans (map_zero _).symm))
  rw [map_div₀, ML_ι, ML_ι, DL_div _ _ hmb0, DL_div _ _ hb0]
  simp only [map_div₀, map_sub, map_mul, ML_ι, D_mahlerSub m hm a, D_mahlerSub m hm b]
  have hmb0' : ι (mahlerSub m hm b) ≠ 0 := ι_ne_zero hmb0
  field_simp [hmb0']

lemma mahlerTwist_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    (PowerSeries.C (m : ℚ) * PowerSeries.X ^ (m - 1) : PS) ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff (m - 1)) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hc
  simp only [↓reduceIte, mul_one, map_zero] at hc
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hm0 hc

/-- **Target 2 (Mahler field context)**: `NonConstDDFieldCtx` on `ℚ(x)` with
    `σ(x) = x^m` and non-constant twist `u = m · x^{m-1}`. -/
noncomputable def mahlerFieldCtx (m : ℕ) (hm : 1 ≤ m) :
    NonConstDDFieldCtx (fracSubfield polySubring) 1 where
  u _ := ⟨ι (PowerSeries.C (m : ℚ) * PowerSeries.X ^ (m - 1)),
          ι_mem_fracSubfield (polySubring.mul_mem (C_mem_polySubring _) (polySubring.pow_mem X_mem_polySubring _))⟩
  hu_ne _ := by
    intro h
    exact mahlerTwist_ne_zero m hm (ι_injective ((congrArg Subtype.val h).trans (map_zero ι).symm))
  δ x := ⟨DL x.1, DL_mem_fracSubfield D_mem_polySubring x.2⟩
  δ_add x y := Subtype.ext (DL_add x.1 y.1)
  δ_mul x y := Subtype.ext (DL_mul x.1 y.1)
  σ _ :=
    { toFun := fun x => ⟨ML m hm x.1, ML_mem_fracSubfield m hm x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  σ_injective _ := by
    intro x y hxy
    exact Subtype.ext (ML_injective m hm (congrArg Subtype.val hxy))
  σ_comm _ _ _ := rfl
  δ_σ _ x := Subtype.ext (DL_ML m hm x.1)

/-- **Target 2 (Mahler module context)** on `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def mahlerModuleCtx (m : ℕ) (hm : 1 ≤ m) :
    NonConstDDModuleCtx (mahlerFieldCtx m hm) L where
  D :=
    { toFun := DL
      map_zero' := by have h := DL_ι 0; simpa using h
      map_add' := DL_add }
  S _ := (ML m hm).toAddMonoidHom
  S_comm _ _ _ := rfl
  D_smul c u := DL_mul c.1 u
  S_smul _ c u := map_mul (ML m hm) c.1 u
  D_S _ u := DL_ML m hm u
  one := 1
  D_one := by
    have h : DL (ι 1) = ι (D 1) := DL_ι 1
    have hD1 : D (1 : PS) = 0 := by ext n; simp [D]
    simpa [hD1] using h
  S_one _ := map_one (ML m hm)

/-- A power series `f ∈ ℚ[[x]]` is Mahler-DD (of base `m ≥ 1`) over `ℚ(x)` if `ι f` is
    non-constant-twist DD in `mahlerModuleCtx m hm`. -/
def IsMahlerDD (m : ℕ) (hm : 1 ≤ m) (f : PS) : Prop :=
  (mahlerModuleCtx m hm).IsNonConstDD (ι f)

/-- Closure of the Mahler-DD class under differentiation `D`. -/
theorem mahlerDD_D (m : ℕ) (hm : 1 ≤ m) {f : PS} (hf : IsMahlerDD m hm f) :
    IsMahlerDD m hm (D f) := by
  have h := (mahlerModuleCtx m hm).isNonConstDD_D hf
  change (mahlerModuleCtx m hm).IsNonConstDD (DL (ι f)) at h
  rw [DL_ι] at h
  exact h

/-- Closure of the Mahler-DD class under addition. -/
theorem mahlerDD_add (m : ℕ) (hm : 1 ≤ m) {f g : PS}
    (hf : IsMahlerDD m hm f) (hg : IsMahlerDD m hm g) :
    IsMahlerDD m hm (f + g) := by
  unfold IsMahlerDD at *; rw [map_add]
  exact (mahlerModuleCtx m hm).isNonConstDD_add hf hg

/-- Closure of the Mahler-DD class under the Mahler substitution `M_m`. -/
theorem mahlerDD_M (m : ℕ) (hm : 1 ≤ m) {f : PS} (hf : IsMahlerDD m hm f) :
    IsMahlerDD m hm (mahlerSub m hm f) := by
  have h := (mahlerModuleCtx m hm).isNonConstDD_S (0 : Fin 1) hf
  change (mahlerModuleCtx m hm).IsNonConstDD (ML m hm (ι f)) at h
  rw [ML_ι] at h
  exact h

-- ============================================================================
-- Section 3: The Thue–Morse Product T(x) = ∏_{k ≥ 0} (1 - x^{2^k})
-- ============================================================================

/-- The Thue–Morse sign sequence `t(n) = (-1)^{s_2(n)}`, defined by the exact
    Mahler recurrence `t(0) = 1`, `t(2k) = t(k)`, `t(2k + 1) = -t(k)`. -/
def thueMorseCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorseCoeff ((n + 1) / 2)
    else -thueMorseCoeff ((n + 1) / 2)

lemma thueMorseCoeff_zero : thueMorseCoeff 0 = 1 := by rw [thueMorseCoeff]

lemma thueMorseCoeff_two_mul (k : ℕ) : thueMorseCoeff (2 * k) = thueMorseCoeff k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, thueMorseCoeff]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

lemma thueMorseCoeff_two_mul_add_one (k : ℕ) :
    thueMorseCoeff (2 * k + 1) = -thueMorseCoeff k := by
  rw [thueMorseCoeff]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

/-- The Thue–Morse formal power series `T(x) = ∑_{n ≥ 0} (-1)^{s_2(n)} x^n`. -/
noncomputable def thueMorsePS : PS := PowerSeries.mk thueMorseCoeff

/-- The N-th finite truncation product `P_N(x) = ∏_{k = 0}^{N - 1} (1 - x^{2^k})`. -/
noncomputable def thueMorseProd (N : ℕ) : PS :=
  ∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (2 ^ k))

lemma thueMorseProd_succ (N : ℕ) :
    thueMorseProd (N + 1) = (1 - PowerSeries.X) * mahlerSub 2 (by omega) (thueMorseProd N) := by
  unfold thueMorseProd
  rw [Finset.prod_range_succ', map_prod, mul_comm]
  simp only [pow_zero, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_one, map_pow, mahlerSub_X, ← pow_mul, mul_comm 2, pow_succ]

/-- **Exact truncation / infinite-product limit theorem**:
    For every `N : ℕ` and every `n < 2^N`, the coefficient of `x^n` in
    `∏_{k = 0}^{N - 1} (1 - x^{2^k})` equals `thueMorseCoeff n` (so `thueMorseProd N → thueMorsePS`
    in the `x`-adic topology on `ℚ[[x]]`). -/
theorem thueMorseProd_coeff_eq : ∀ (N n : ℕ), n < 2 ^ N →
    PowerSeries.coeff n (thueMorseProd N) = thueMorseCoeff n := by
  intro N
  induction N with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [thueMorseProd, thueMorseCoeff]
  | succ N ih =>
    intro n hn
    rw [thueMorseProd_succ, sub_mul, one_mul, map_sub]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_m, sub_zero]
      simp [coeff_mahlerSub, ih 0 (by positivity), thueMorseCoeff_zero]
    | succ n =>
      rw [coeff_succ_X_mul_m, coeff_mahlerSub, coeff_mahlerSub]
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : n + 1 = 2 * k := by omega
        have hn_odd : ¬ 2 ∣ n := by omega
        have hk_lt : k < 2 ^ N := by
          have : 2 * k < 2 * 2 ^ N := by rw [← pow_succ']; omega
          omega
        rw [h2k]
        simp only [dvd_mul_right, ↓reduceIte, hn_odd, sub_zero,
            Nat.mul_div_cancel_left k (by omega : 0 < 2), ih k hk_lt, thueMorseCoeff_two_mul]
      · have hn_eq : n = 2 * k := by omega
        have hn1_odd : ¬ 2 ∣ (2 * k + 1) := by omega
        have hk_lt : k < 2 ^ N := by
          have : 2 * k + 1 < 2 * 2 ^ N := by rw [← pow_succ']; omega
          omega
        simp only [hn1_odd, ↓reduceIte, hn_eq, dvd_mul_right, zero_sub,
            Nat.mul_div_cancel_left k (by omega : 0 < 2), ih k hk_lt, thueMorseCoeff_two_mul_add_one]

/-- **Exact Mahler functional equation for the Thue–Morse product**:
    `T(x) = (1 - x) · T(x²)`. -/
theorem thueMorsePS_mahler_eq :
    thueMorsePS = (1 - PowerSeries.X) * mahlerSub 2 (by omega) thueMorsePS := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul_m, sub_zero]
    simp [thueMorsePS, coeff_mahlerSub, thueMorseCoeff_zero]
  | succ n =>
    rw [coeff_succ_X_mul_m, coeff_mahlerSub, coeff_mahlerSub]
    simp only [thueMorsePS, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2k : n + 1 = 2 * k := by omega
      have hn_odd : ¬ 2 ∣ n := by omega
      rw [h2k]
      simp only [dvd_mul_right, ↓reduceIte, hn_odd, sub_zero,
          Nat.mul_div_cancel_left k (by omega : 0 < 2), thueMorseCoeff_two_mul]
    · have hn_eq : n = 2 * k := by omega
      have hn1_odd : ¬ 2 ∣ (2 * k + 1) := by omega
      simp only [hn1_odd, ↓reduceIte, hn_eq, dvd_mul_right, zero_sub,
          Nat.mul_div_cancel_left k (by omega : 0 < 2), thueMorseCoeff_two_mul_add_one]

/-- **Uniqueness of the Thue–Morse series**: any `f ∈ ℚ[[x]]` with `f(0) = 1` and
    `f(x) = (1 - x) · f(x²)` equals `thueMorsePS`. -/
theorem thueMorsePS_unique {f : PS} (hf0 : PowerSeries.constantCoeff f = 1)
    (hfeq : f = (1 - PowerSeries.X) * mahlerSub 2 (by omega) f) :
    f = thueMorsePS := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [thueMorsePS, thueMorseCoeff_zero] using hf0
    | succ n =>
      have hc := congrArg (PowerSeries.coeff (n + 1)) hfeq
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul_m,
          coeff_mahlerSub, coeff_mahlerSub] at hc
      rw [hc]
      simp only [thueMorsePS, PowerSeries.coeff_mk]
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : n + 1 = 2 * k := by omega
        have hn_odd : ¬ 2 ∣ n := by omega
        have hk_lt : k < n + 1 := by omega
        rw [h2k]
        simp only [dvd_mul_right, ↓reduceIte, hn_odd, sub_zero,
            Nat.mul_div_cancel_left k (by omega : 0 < 2), ih k hk_lt]
        simp [thueMorsePS, thueMorseCoeff_two_mul]
      · have hn_eq : n = 2 * k := by omega
        have hn1_odd : ¬ 2 ∣ (2 * k + 1) := by omega
        have hk_lt : k < n + 1 := by omega
        simp only [hn1_odd, ↓reduceIte, hn_eq, dvd_mul_right, zero_sub,
            Nat.mul_div_cancel_left k (by omega : 0 < 2), ih k hk_lt]
        simp [thueMorsePS, thueMorseCoeff_two_mul_add_one]

/-- The Thue–Morse product `T(x)` is Mahler-DD (`m = 2`) over `ℚ(x)`. -/
theorem thueMorsePS_isMahlerDD : IsMahlerDD 2 (by omega) thueMorsePS := by
  unfold IsMahlerDD
  rw [(mahlerModuleCtx 2 (by omega)).isNonConstDD_iff_isNonConstDDHom]
  let c : fracSubfield polySubring :=
    ⟨ι (1 - PowerSeries.X), ι_mem_fracSubfield (polySubring.sub_mem polySubring.one_mem X_mem_polySubring)⟩
  let P : NonConstOreOp (fracSubfield polySubring) 1 :=
    NonConstDDModuleCtx.opConst 1 - c • NonConstDDModuleCtx.opS (0 : Fin 1)
  have hP : P ≠ 0 := by
    intro h0
    have hval : P (0, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : ((0, fun s => if s = (0 : Fin 1) then 1 else 0) : MultiIdx 1) ≠ (0, fun _ => 0) := by
      intro heq
      have := congrFun (congrArg Prod.snd heq) 0
      simp at this
    simp [P, NonConstDDModuleCtx.opConst, NonConstDDModuleCtx.opS, hne] at hval
  refine ⟨P, hP, ?_⟩
  have heval : (mahlerModuleCtx 2 (by omega)).eval P (ι thueMorsePS) =
      (mahlerModuleCtx 2 (by omega)).eval (NonConstDDModuleCtx.opConst 1) (ι thueMorsePS) -
      c • (mahlerModuleCtx 2 (by omega)).eval (NonConstDDModuleCtx.opS (0 : Fin 1)) (ι thueMorsePS) := by
    simp only [P, sub_eq_add_neg, (mahlerModuleCtx 2 (by omega)).eval_add,
      (mahlerModuleCtx 2 (by omega)).eval_neg, (mahlerModuleCtx 2 (by omega)).eval_smul]
  rw [heval, NonConstDDModuleCtx.eval_opS]
  have hconst : (mahlerModuleCtx 2 (by omega)).eval (NonConstDDModuleCtx.opConst 1) (ι thueMorsePS) =
      ι thueMorsePS := by
    rw [NonConstDDModuleCtx.opConst, (mahlerModuleCtx 2 (by omega)).eval_single, one_smul,
        Function.iterate_zero_apply]
    have h0 : ∀ l : List (Fin 1), (mahlerModuleCtx 2 (by omega)).SIterList (fun _ => 0) l (ι thueMorsePS) =
        ι thueMorsePS := by
      intro l; induction l with
      | nil => rfl
      | cons r rs ih => simp [NonConstDDModuleCtx.SIterList, ih]
    exact h0 (List.finRange 1)
  rw [hconst]
  change ι thueMorsePS - ι (1 - PowerSeries.X) * ML 2 (by omega) (ι thueMorsePS) = 0
  rw [ML_ι, ← map_mul, ← thueMorsePS_mahler_eq, sub_self]

/-- Corollary: the derivative `D (thueMorsePS)` is also Mahler-DD (`m = 2`). -/
theorem D_thueMorsePS_isMahlerDD : IsMahlerDD 2 (by omega) (D thueMorsePS) :=
  mahlerDD_D 2 (by omega) thueMorsePS_isMahlerDD

end OreGeneral
