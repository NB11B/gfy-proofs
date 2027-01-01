import Mathlib
import MultiBaseOre

/-!
# Target 2 (Part A): Non-Constant Twist Multi-Base Skew Ore Algebra `K⟨D, S₁, …, S_k⟩`

Generalizes `MultiBaseOre.MultiDDFieldCtx K k` from constant twists `q_r` (`δ(q_r) = 0`,
`σ_s(q_r) = q_r`) to arbitrary nonzero **non-constant twists** `u_r ∈ Kˣ` satisfying

    `δ(σ_r(a)) = u_r · σ_r(δ(a))`

(such as Mahler substitutions `σ(x) = x^m` with non-constant twist `u = m · x^{m-1}`).

Proves:
1. Recursive normal-form commutation coefficients `commCoeff` for `S^e · D^i = ∑_{j=0}^i c_{e,i,j} D^j S^e`.
2. Normal-form skew multiplication `ncOreMul` on `NonConstOreOp K k := MultiIdx k →₀ K`.
3. **Domain property (`ncOreMul_ne_zero`)**: no zero divisors.
4. **Left Ore property (`nc_left_ore`)**: via the multi-index degree ball `multiSubDeg k N`.
5. **Module action (`NonConstDDModuleCtx`) & abstract closure**:
   `eval_ncOreMul`, `isNonConstDD_iff_isNonConstDDHom`, `isNonConstDD_add`,
   `isNonConstDD_smul`, `isNonConstDD_sub`, `isNonConstDD_D`, `isNonConstDD_S`,
   and the master pullback theorem `isNonConstDD_of_eval_op`.

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators
open MultiBaseOre

namespace NonConstOre

-- ============================================================================
-- Section 1: Non-Constant Twist Differential-Substitution Field Context
-- ============================================================================

/-- A field `K` equipped with a derivation `δ` and `k` pairwise-commuting injective
    endomorphisms `σ_r` satisfying `δ (σ_r a) = u_r * σ_r (δ a)` with arbitrary
    nonzero (not necessarily constant) twists `u_r ∈ Kˣ`. -/
structure NonConstDDFieldCtx (K : Type*) [Field K] (k : ℕ) where
  u : Fin k → K
  hu_ne : ∀ r : Fin k, u r ≠ 0
  δ : K → K
  δ_add : ∀ a b : K, δ (a + b) = δ a + δ b
  δ_mul : ∀ a b : K, δ (a * b) = δ a * b + a * δ b
  σ : Fin k → (K →+* K)
  σ_injective : ∀ r : Fin k, Function.Injective (σ r)
  σ_comm : ∀ (r s : Fin k) (a : K), σ r (σ s a) = σ s (σ r a)
  δ_σ : ∀ (r : Fin k) (a : K), δ (σ r a) = u r * σ r (δ a)

/-- Every constant-twist `MultiDDFieldCtx` embeds canonically into `NonConstDDFieldCtx`. -/
def ofConstCtx {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k) :
    NonConstDDFieldCtx K k where
  u := ctx.q
  hu_ne := ctx.hq_ne
  δ := ctx.δ
  δ_add := ctx.δ_add
  δ_mul := ctx.δ_mul
  σ := ctx.σ
  σ_injective := ctx.σ_injective
  σ_comm := ctx.σ_comm
  δ_σ := ctx.δ_σ

namespace NonConstDDFieldCtx

variable {K : Type*} [Field K] {k : ℕ} (ctx : NonConstDDFieldCtx K k)

lemma δ_zero : ctx.δ 0 = 0 := by
  have h := ctx.δ_add 0 0
  rw [add_zero] at h
  have : ctx.δ 0 + 0 = ctx.δ 0 + ctx.δ 0 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

lemma δ_one : ctx.δ 1 = 0 := by
  have h := ctx.δ_mul 1 1
  simp only [mul_one, one_mul] at h
  have : ctx.δ 1 + 0 = ctx.δ 1 + ctx.δ 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

lemma δ_neg (a : K) : ctx.δ (-a) = -ctx.δ a := by
  have h := ctx.δ_add a (-a)
  rw [add_neg_cancel, ctx.δ_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma δ_iter_zero (m : ℕ) : ctx.δ^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, ctx.δ_zero]

lemma δ_iter_add (m : ℕ) (a b : K) : ctx.δ^[m] (a + b) = ctx.δ^[m] a + ctx.δ^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, ctx.δ_add]

lemma σ_iter_zero (r : Fin k) (n : ℕ) : ((ctx.σ r)^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma σ_iter_one (r : Fin k) (n : ℕ) : ((ctx.σ r)^[n]) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]

lemma σ_iter_mul (r : Fin k) (n : ℕ) (a b : K) :
    ((ctx.σ r)^[n]) (a * b) = ((ctx.σ r)^[n]) a * ((ctx.σ r)^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]

lemma σ_iter_injective (r : Fin k) (n : ℕ) : Function.Injective ((ctx.σ r)^[n]) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab
    exact ih (ctx.σ_injective r hab)

/-- Iterated application of `σ_r^{e r}` along a list of indices. -/
def σIterList (e : Fin k → ℕ) : List (Fin k) → K → K
  | [], a => a
  | r :: rs, a => ((ctx.σ r)^[e r]) (σIterList e rs a)

/-- Canonical multi-index endomorphism `σ^e := σ_0^{e 0} ∘ ⋯ ∘ σ_{k-1}^{e (k-1)}`. -/
def σIter (e : Fin k → ℕ) (a : K) : K :=
  ctx.σIterList e (List.finRange k) a

lemma σIterList_zero (e : Fin k → ℕ) (l : List (Fin k)) : ctx.σIterList e l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [σIterList, ih, ctx.σ_iter_zero]

lemma σIter_zero (e : Fin k → ℕ) : ctx.σIter e 0 = 0 :=
  ctx.σIterList_zero e (List.finRange k)

lemma σIterList_injective (e : Fin k → ℕ) (l : List (Fin k)) :
    Function.Injective (ctx.σIterList e l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons r rs ih =>
    intro a b hab
    exact ih (ctx.σ_iter_injective r (e r) hab)

lemma σIter_injective (e : Fin k → ℕ) : Function.Injective (ctx.σIter e) :=
  ctx.σIterList_injective e (List.finRange k)

lemma σIter_ne_zero (e : Fin k → ℕ) {a : K} (ha : a ≠ 0) : ctx.σIter e a ≠ 0 := by
  intro h
  exact ha (ctx.σIter_injective e (h.trans (ctx.σIter_zero e).symm))

/-- Cocycle twist for `σ_r^[n]`: `D (S_r^[n] m) = uPow r n • S_r^[n] (D m)`. -/
def uPow (r : Fin k) : ℕ → K
  | 0 => 1
  | n + 1 => ctx.u r * ctx.σ r (uPow r n)

lemma uPow_ne_zero (r : Fin k) (n : ℕ) : ctx.uPow r n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    apply mul_ne_zero (ctx.hu_ne r)
    intro h0
    exact ih (ctx.σ_injective r (h0.trans (map_zero (ctx.σ r)).symm))

/-- Multi-index cocycle twist along a list of indices. -/
def uIterList (e : Fin k → ℕ) : List (Fin k) → K
  | [] => 1
  | r :: rs => ctx.uPow r (e r) * ((ctx.σ r)^[e r]) (uIterList e rs)

lemma uIterList_ne_zero (e : Fin k → ℕ) (l : List (Fin k)) : ctx.uIterList e l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons r rs ih =>
    apply mul_ne_zero (ctx.uPow_ne_zero r (e r))
    intro h0
    exact ih (ctx.σ_iter_injective r (e r) (h0.trans (ctx.σ_iter_zero r (e r)).symm))

/-- Canonical multi-index twist `u_e` satisfying `D (S^e m) = u_e • S^e (D m)`. -/
def uIter (e : Fin k → ℕ) : K := ctx.uIterList e (List.finRange k)

lemma uIter_ne_zero (e : Fin k → ℕ) : ctx.uIter e ≠ 0 :=
  ctx.uIterList_ne_zero e (List.finRange k)

/-- Inverse multi-index twist `u_e⁻¹` satisfying `S^e (D m) = u_e⁻¹ • D (S^e m)`. -/
noncomputable def uIterInv (e : Fin k → ℕ) : K := (ctx.uIter e)⁻¹

lemma uIterInv_ne_zero (e : Fin k → ℕ) : ctx.uIterInv e ≠ 0 :=
  inv_ne_zero (ctx.uIter_ne_zero e)

/-- Recursive commutation coefficients `c_{e, i, j}` for
    `S^e · D^i = ∑_{j = 0}^i c_{e, i, j} D^j S^e`. -/
noncomputable def commCoeff (e : Fin k → ℕ) : ℕ → ℕ → K
  | 0, j => if j = 0 then 1 else 0
  | i + 1, j =>
      ctx.uIterInv e * (ctx.δ (commCoeff e i j) + if j = 0 then 0 else commCoeff e i (j - 1))

lemma commCoeff_eq_zero_of_gt (e : Fin k → ℕ) : ∀ {i j : ℕ}, i < j → ctx.commCoeff e i j = 0
  | 0, j, h => by
    have hj : j ≠ 0 := by omega
    simp [commCoeff, hj]
  | i + 1, j, h => by
    have hj0 : j ≠ 0 := by omega
    have h1 : i < j := by omega
    have h2 : i < j - 1 := by omega
    simp only [commCoeff, hj0, ↓reduceIte]
    rw [commCoeff_eq_zero_of_gt e h1, commCoeff_eq_zero_of_gt e h2, ctx.δ_zero, add_zero, mul_zero]

lemma commCoeff_diag (e : Fin k → ℕ) : ∀ i : ℕ, ctx.commCoeff e i i = (ctx.uIterInv e) ^ i
  | 0 => by simp [commCoeff]
  | i + 1 => by
    simp only [commCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ctx.commCoeff_eq_zero_of_gt e (Nat.lt_succ_self i), ctx.δ_zero, zero_add,
        commCoeff_diag e i, ← pow_succ']

lemma commCoeff_diag_ne_zero (e : Fin k → ℕ) (i : ℕ) : ctx.commCoeff e i i ≠ 0 := by
  rw [ctx.commCoeff_diag]
  exact pow_ne_zero i (ctx.uIterInv_ne_zero e)

end NonConstDDFieldCtx

-- ============================================================================
-- Section 2: Non-Constant Twist Skew Multiplication & Domain Property
-- ============================================================================

/-- An element of the non-constant-twist multi-base skew Ore algebra `K⟨D, S₁, …, S_k⟩`
    in normal form `∑_{(a, e)} c_{a, e} D^a S^e`. -/
abbrev NonConstOreOp (K : Type*) [Field K] (k : ℕ) := MultiIdx k →₀ K

/-- Monomial multiplication `(u D^a S^e) * (v D^i S^f)` in normal form:
    `∑_{j=0}^i ∑_{m=0}^a C(a, m) · u · δ^m(σ^e(v) · c_{e,i,j}) D^{a - m + j} S^{e + f}`. -/
noncomputable def ncMonMul {K : Type*} [Field K] {k : ℕ} (ctx : NonConstDDFieldCtx K k)
    (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) : NonConstOreOp K k :=
  ∑ j ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (a + 1),
    Finsupp.single (a - m + j, fun r => e r + f r)
      ((a.choose m : K) * u * ctx.δ^[m] (ctx.σIter e v * ctx.commCoeff e i j))

/-- Bilinear skew multiplication on `NonConstOreOp K k`. -/
noncomputable def ncOreMul {K : Type*} [Field K] {k : ℕ} (ctx : NonConstDDFieldCtx K k)
    (P Q : NonConstOreOp K k) : NonConstOreOp K k :=
  P.sum fun p u => Q.sum fun r v => ncMonMul ctx p.1 p.2 u r.1 r.2 v

section NonConstOreProps

variable {K : Type*} [Field K] {k : ℕ} (ctx : NonConstDDFieldCtx K k)

lemma ncMonMul_zero_left (a : ℕ) (e : Fin k → ℕ) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    ncMonMul ctx a e 0 i f v = 0 := by
  simp [ncMonMul]

lemma ncMonMul_zero_right (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) :
    ncMonMul ctx a e u i f 0 = 0 := by
  simp [ncMonMul, ctx.σIter_zero, ctx.δ_iter_zero]

lemma ncMonMul_add_left (a : ℕ) (e : Fin k → ℕ) (u₁ u₂ : K) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    ncMonMul ctx a e (u₁ + u₂) i f v =
      ncMonMul ctx a e u₁ i f v + ncMonMul ctx a e u₂ i f v := by
  simp only [ncMonMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finsupp.single_add]; congr 1; ring

lemma ncMonMul_smul_left (c : K) (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    ncMonMul ctx a e (c * u) i f v = c • ncMonMul ctx a e u i f v := by
  simp only [ncMonMul, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1; ring

lemma ncOreMul_zero_left (Q : NonConstOreOp K k) : ncOreMul ctx 0 Q = 0 := by
  simp [ncOreMul]

lemma ncOreMul_zero_right (P : NonConstOreOp K k) : ncOreMul ctx P 0 = 0 := by
  simp [ncOreMul]

lemma ncOreMul_add_left (P₁ P₂ Q : NonConstOreOp K k) :
    ncOreMul ctx (P₁ + P₂) Q = ncOreMul ctx P₁ Q + ncOreMul ctx P₂ Q := by
  unfold ncOreMul
  rw [Finsupp.sum_add_index']
  · intro p; simp [ncMonMul_zero_left]
  · intro p u₁ u₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ncMonMul_add_left ctx p.1 p.2 u₁ u₂ r.1 r.2 (Q r)

lemma ncOreMul_smul_left (c : K) (P Q : NonConstOreOp K k) :
    ncOreMul ctx (c • P) Q = c • ncOreMul ctx P Q := by
  unfold ncOreMul
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ncMonMul_smul_left ctx c p.1 p.2 (P p) r.1 r.2 (Q r)

/-- **Target 2a (Domain property of `NonConstOreOp K k`)**:
    the skew product of two nonzero non-constant-twist Ore operators is nonzero. -/
theorem ncOreMul_ne_zero {P Q : NonConstOreOp K k} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ncOreMul ctx P Q ≠ 0 := by
  classical
  have hPs : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  have hQs : Q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hQ
  obtain ⟨p₀, hp₀, hp₀_max⟩ := exists_max_idx hPs
  obtain ⟨r₀, hr₀, hr₀_max⟩ := exists_max_idx hQs
  let target : MultiIdx k := (p₀.1 + r₀.1, fun s => p₀.2 s + r₀.2 s)
  intro hzero
  have hcoeff : (ncOreMul ctx P Q) target = 0 := by rw [hzero]; rfl
  unfold ncOreMul at hcoeff
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ P.support,
      ((Q.sum fun r v => ncMonMul ctx p.1 p.2 (P p) r.1 r.2 v) target) =
      if p = p₀ then
        P p₀ * (ctx.σIter p₀.2 (Q r₀) * ctx.commCoeff p₀.2 r₀.1 r₀.1)
      else 0 := by
    intro p hp
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    have hterm : ∀ r ∈ Q.support,
        (ncMonMul ctx p.1 p.2 (P p) r.1 r.2 (Q r)) target =
        if p = p₀ ∧ r = r₀ then
          P p₀ * (ctx.σIter p₀.2 (Q r₀) * ctx.commCoeff p₀.2 r₀.1 r₀.1)
        else 0 := by
      intro r hr
      unfold ncMonMul
      rw [Finsupp.finsetSum_apply]
      by_cases hpr : p = p₀ ∧ r = r₀
      · rcases hpr with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single r.1]
        · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
          · simp [target]
          · intro m hm hm0
            have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
            intro heq; exfalso
            have h1 : p.1 - m + r.1 = p.1 + r.1 := congr_arg Prod.fst heq
            omega
          · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
        · intro j hj hjne
          have hj_le : j ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
          intro heq; exfalso
          have h1 : p.1 - m + j = p.1 + r.1 := congr_arg Prod.fst heq
          omega
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      · simp only [hpr, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_le : j ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq; exfalso
        have hne : p ≠ p₀ ∨ r ≠ r₀ := by
          by_contra hboth; push Not at hboth; exact hpr hboth
        have hlt_sum : idxLt (p.1 + r.1, fun s => p.2 s + r.2 s) target :=
          idxLt_add_of_le (hp₀_max p hp) (hr₀_max r hr) hne
        have hle_mj : (p.1 - m + j, fun s => p.2 s + r.2 s) = (p.1 + r.1, fun s => p.2 s + r.2 s) ∨
            idxLt (p.1 - m + j, fun s => p.2 s + r.2 s) (p.1 + r.1, fun s => p.2 s + r.2 s) := by
          by_cases hmj : p.1 - m + j = p.1 + r.1
          · left; exact Prod.ext hmj rfl
          · right; left; dsimp [totalDeg]; omega
        rcases hle_mj with heqm | hltm
        · rw [heqm] at heq; rw [heq] at hlt_sum; exact idxLt_irrefl target hlt_sum
        · rw [heq] at hltm; exact idxLt_irrefl target (idxLt_trans hltm hlt_sum)
    rw [Finset.sum_congr rfl hterm]
    by_cases hp0 : p = p₀
    · subst hp0
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hne; simp [hne]
      · intro hr0; exact (hr0 hr₀).elim
    · simp only [hp0, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq'] at hcoeff
  simp only [hp₀, ↓reduceIte] at hcoeff
  have h1 : P p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
  have h2 : ctx.σIter p₀.2 (Q r₀) ≠ 0 :=
    ctx.σIter_ne_zero p₀.2 (Finsupp.mem_support_iff.mp hr₀)
  have h3 : ctx.commCoeff p₀.2 r₀.1 r₀.1 ≠ 0 := ctx.commCoeff_diag_ne_zero p₀.2 r₀.1
  exact mul_ne_zero h1 (mul_ne_zero h2 h3) hcoeff

-- ============================================================================
-- Section 3: Degree Filtration & Left Ore Property for Non-Constant Twists
-- ============================================================================

lemma ncMonMul_support_subDeg {N d : ℕ} {p r : MultiIdx k}
    (hp : p ∈ multiSubDeg k N) (hr : r ∈ multiSubDeg k d) (u v : K) :
    (ncMonMul ctx p.1 p.2 u r.1 r.2 v).support ⊆ multiSubDeg k (N + d) := by
  rw [mem_multiSubDeg] at hp hr
  intro q hq
  rw [mem_multiSubDeg]
  have hne : (ncMonMul ctx p.1 p.2 u r.1 r.2 v) q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold ncMonMul at hne
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.finsetSum_apply] at hjne
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjne
  rw [Finsupp.single_apply] at hmne
  have hqeq : (p.1 - m + j, fun s => p.2 s + r.2 s) = q := by
    by_contra hneq; simp [hneq] at hmne
  have hj_le : j ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← hqeq]
  unfold totalDeg at hp hr ⊢
  rw [Finset.sum_add_distrib]
  omega

lemma ncOreMul_support_subDeg {N d : ℕ} {U P : NonConstOreOp K k}
    (hU : U.support ⊆ multiSubDeg k N) (hP : P.support ⊆ multiSubDeg k d) :
    (ncOreMul ctx U P).support ⊆ multiSubDeg k (N + d) := by
  intro q hq
  have hne : (ncOreMul ctx U P) q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold ncOreMul at hne
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hpne
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  exact ncMonMul_support_subDeg ctx (hU hp) (hP hr) (U p) (P r) (Finsupp.mem_support_iff.mpr hrne)

/-- **Target 2b (Left Ore property of `NonConstOreOp K k`)**:
    For any two nonzero non-constant-twist Ore operators `P, Q ∈ K⟨D, S₁, …, S_k⟩`,
    there exist nonzero `U, V ∈ K⟨D, S₁, …, S_k⟩` with `ncOreMul ctx U P = ncOreMul ctx V Q`. -/
theorem nc_left_ore {P Q : NonConstOreOp K k} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ U V : NonConstOreOp K k, U ≠ 0 ∧ V ≠ 0 ∧ ncOreMul ctx U P = ncOreMul ctx V Q := by
  obtain ⟨d₁, hd₁⟩ := exists_multiSubDeg_of_op P
  obtain ⟨d₂, hd₂⟩ := exists_multiSubDeg_of_op Q
  let d := max d₁ d₂
  have hPd : P.support ⊆ multiSubDeg k d := hd₁.trans fun p hp => by
    rw [mem_multiSubDeg] at hp ⊢; exact hp.trans (le_max_left d₁ d₂)
  have hQd : Q.support ⊆ multiSubDeg k d := hd₂.trans fun p hp => by
    rw [mem_multiSubDeg] at hp ⊢; exact hp.trans (le_max_right d₁ d₂)
  obtain ⟨N, hcard_lt⟩ := exists_card_multiSubDeg_lt k d
  let Φ : (multiSubDeg k N → K) × (multiSubDeg k N → K) →ₗ[K] (multiSubDeg k (N + d) → K) :=
    { toFun := fun uv p =>
        (ncOreMul ctx (toMultiOre K k N uv.1) P -
          ncOreMul ctx (toMultiOre K k N uv.2) Q) p.1
      map_add' := fun uv₁ uv₂ => by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, ncOreMul_add_left,
                   Finsupp.sub_apply, Finsupp.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c uv => by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ncOreMul_smul_left,
                   Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply,
                   RingHom.id_apply]
        ring }
  have hfin_lt :
      Module.finrank K (multiSubDeg k (N + d) → K) <
      Module.finrank K ((multiSubDeg k N → K) × (multiSubDeg k N → K)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_coe]
    omega
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨⟨f, g⟩, hΦ0, hfg_ne⟩
  let U := toMultiOre K k N f
  let V := toMultiOre K k N g
  have hdiff_sub : (ncOreMul ctx U P - ncOreMul ctx V Q).support ⊆ multiSubDeg k (N + d) := by
    intro q hq
    have hsub : (ncOreMul ctx U P - ncOreMul ctx V Q).support ⊆
        (ncOreMul ctx U P).support ∪ (ncOreMul ctx V Q).support := Finsupp.support_sub
    rcases Finset.mem_union.mp (hsub hq) with h1 | h2
    · exact ncOreMul_support_subDeg ctx (toMultiOre_support f) hPd h1
    · exact ncOreMul_support_subDeg ctx (toMultiOre_support g) hQd h2
  have hUV_eq : ncOreMul ctx U P = ncOreMul ctx V Q := by
    rw [← sub_eq_zero]
    ext q
    by_cases hq : q ∈ multiSubDeg k (N + d)
    · exact congrFun hΦ0 ⟨q, hq⟩
    · by_contra hne
      exact hq (hdiff_sub (Finsupp.mem_support_iff.mpr hne))
  have hU_or_V : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hfg_ne
    ext p
    · exact congrFun (toMultiOre_injective N (hboth.1.trans (map_zero _).symm)) p
    · exact congrFun (toMultiOre_injective N (hboth.2.trans (map_zero _).symm)) p
  have hU_ne : U ≠ 0 := by
    intro hU0
    rcases hU_or_V with hU | hV
    · exact hU hU0
    · rw [hU0, ncOreMul_zero_left] at hUV_eq
      exact ncOreMul_ne_zero ctx hV hQ hUV_eq.symm
  have hV_ne : V ≠ 0 := by
    intro hV0
    rw [hV0, ncOreMul_zero_left] at hUV_eq
    exact ncOreMul_ne_zero ctx hU_ne hP hUV_eq
  exact ⟨U, V, hU_ne, hV_ne, hUV_eq⟩

end NonConstOreProps

-- ============================================================================
-- Section 4: Non-Constant Twist Module Action & Abstract Closure
-- ============================================================================

/-- A `K`-vector space `M` carrying a derivation `D` and `k` commuting substitutions `S_r`
    compatible with `NonConstDDFieldCtx K k`. -/
structure NonConstDDModuleCtx {K : Type*} [Field K] {k : ℕ} (ctx : NonConstDDFieldCtx K k)
    (M : Type*) [AddCommGroup M] [Module K M] where
  D : M →+ M
  S : Fin k → (M →+ M)
  S_comm : ∀ (r s : Fin k) (m : M), S r (S s m) = S s (S r m)
  D_smul : ∀ (c : K) (m : M), D (c • m) = ctx.δ c • m + c • D m
  S_smul : ∀ (r : Fin k) (c : K) (m : M), S r (c • m) = ctx.σ r c • S r m
  D_S : ∀ (r : Fin k) (m : M), D (S r m) = ctx.u r • S r (D m)
  one : M
  D_one : D one = 0
  S_one : ∀ r : Fin k, S r one = one

namespace NonConstDDModuleCtx

variable {K : Type*} [Field K] {k : ℕ} {ctx : NonConstDDFieldCtx K k}
variable {M : Type*} [AddCommGroup M] [Module K M] (mctx : NonConstDDModuleCtx ctx M)

lemma D_iter_add (a : ℕ) (m₁ m₂ : M) :
    mctx.D^[a] (m₁ + m₂) = mctx.D^[a] m₁ + mctx.D^[a] m₂ := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_add]

lemma D_iter_zero (a : ℕ) : mctx.D^[a] 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma D_iter_finset_sum {ι : Type*} (a : ℕ) (s : Finset ι) (f : ι → M) :
    mctx.D^[a] (∑ i ∈ s, f i) = ∑ i ∈ s, mctx.D^[a] (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [mctx.D_iter_zero]
  | cons x s hx ih => simp [Finset.sum_cons, mctx.D_iter_add, ih]

lemma D_iter_smul (a : ℕ) (c : K) (m : M) :
    mctx.D^[a] (c • m) =
      ∑ m' ∈ Finset.range (a + 1), ((a.choose m' : K) * ctx.δ^[m'] c) • mctx.D^[a - m'] m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ k ∈ Finset.range (a + 1),
        mctx.D (((a.choose k : K) * ctx.δ^[k] c) • mctx.D^[a - k] m) =
          ((a.choose k : K) * ctx.δ^[k + 1] c) • mctx.D^[a - k] m +
          ((a.choose k : K) * ctx.δ^[k] c) • mctx.D^[a - k + 1] m := by
      intro k _
      rw [mctx.D_smul, ctx.δ_mul]
      have hδnat : ctx.δ (a.choose k : K) = 0 := by
        induction (a.choose k) with
        | zero => simp [ctx.δ_zero]
        | succ n ihn => rw [Nat.cast_succ, ctx.δ_add, ihn, ctx.δ_one, add_zero]
      rw [hδnat, zero_mul, zero_add, ← Function.iterate_succ_apply' ctx.δ k c,
          ← Function.iterate_succ_apply' mctx.D (a - k) m]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k + 1] c) • mctx.D^[a - k] m =
        ∑ k ∈ Finset.range (a + 1),
          (((a.choose k : K) * ctx.δ^[k + 1] c) • mctx.D^[a + 1 - (k + 1)] m) := by
      refine Finset.sum_congr rfl fun k _ => by simp [Nat.succ_sub_succ_eq_sub]
    rw [h1]
    have hshift : ∑ j ∈ Finset.range (a + 2),
        (((a + 1).choose j : K) * ctx.δ^[j] c) • mctx.D^[a + 1 - j] m =
        ((1 : K) * ctx.δ^[0] c) • mctx.D^[a + 1] m +
        ∑ k ∈ Finset.range (a + 1),
          (((a + 1).choose (k + 1) : K) * ctx.δ^[k + 1] c) • mctx.D^[a + 1 - (k + 1)] m := by
      rw [Finset.sum_range_succ', add_comm]; simp
    rw [hshift]
    have hpascal : ∑ k ∈ Finset.range (a + 1),
        (((a + 1).choose (k + 1) : K) * ctx.δ^[k + 1] c) • mctx.D^[a + 1 - (k + 1)] m =
        ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k + 1] c) • mctx.D^[a + 1 - (k + 1)] m +
        ∑ k ∈ Finset.range (a + 1), ((a.choose (k + 1) : K) * ctx.δ^[k + 1] c) • mctx.D^[a - k] m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul, Nat.succ_sub_succ_eq_sub]
    rw [hpascal]
    have htail : ((1 : K) * ctx.δ^[0] c) • mctx.D^[a + 1] m +
        ∑ k ∈ Finset.range (a + 1), ((a.choose (k + 1) : K) * ctx.δ^[k + 1] c) • mctx.D^[a - k] m =
        ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k] c) • mctx.D^[a - k + 1] m := by
      rw [Finset.sum_range_succ' (f := fun k => ((a.choose k : K) * ctx.δ^[k] c) • mctx.D^[a - k + 1] m)]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_range_succ]
        have hzero : a.choose (a + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)
        rw [hzero, Nat.cast_zero, zero_mul, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < a := Finset.mem_range.mp hk
        have hsub : a - (k + 1) + 1 = a - k := by omega
        rw [hsub]
      · simp
    rw [← htail]; abel

lemma S_iter_add (r : Fin k) (b : ℕ) (m₁ m₂ : M) :
    ((mctx.S r)^[b]) (m₁ + m₂) = ((mctx.S r)^[b]) m₁ + ((mctx.S r)^[b]) m₂ := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_add]

lemma S_iter_zero (r : Fin k) (b : ℕ) : ((mctx.S r)^[b]) 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma S_iter_smul (r : Fin k) (b : ℕ) (c : K) (m : M) :
    ((mctx.S r)^[b]) (c • m) = ((ctx.σ r)^[b]) c • ((mctx.S r)^[b]) m := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, mctx.S_smul]

lemma D_S_iter (r : Fin k) (b : ℕ) (m : M) :
    mctx.D (((mctx.S r)^[b]) m) = ctx.uPow r b • ((mctx.S r)^[b]) (mctx.D m) := by
  induction b with
  | zero => simp [NonConstDDFieldCtx.uPow]
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mctx.D_S, ih, mctx.S_smul,
        smul_smul, NonConstDDFieldCtx.uPow]

lemma S_iter_comm_single (r s : Fin k) (b : ℕ) (m : M) :
    mctx.S r (((mctx.S s)^[b]) m) = ((mctx.S s)^[b]) (mctx.S r m) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mctx.S_comm, ih]

lemma S_iter_comm (r s : Fin k) (a b : ℕ) (m : M) :
    ((mctx.S r)^[a]) (((mctx.S s)^[b]) m) = ((mctx.S s)^[b]) (((mctx.S r)^[a]) m) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mctx.S_iter_comm_single]

/-- Iterated application of `S_r^{e r}` along a list of indices. -/
def SIterList (e : Fin k → ℕ) : List (Fin k) → M → M
  | [], m => m
  | r :: rs, m => ((mctx.S r)^[e r]) (SIterList e rs m)

/-- Canonical multi-index substitution `S^e := S_0^{e 0} ∘ ⋯ ∘ S_{k-1}^{e (k-1)}`. -/
def SIter (e : Fin k → ℕ) (m : M) : M :=
  mctx.SIterList e (List.finRange k) m

lemma SIterList_zero (e : Fin k → ℕ) (l : List (Fin k)) : mctx.SIterList e l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [SIterList, ih, mctx.S_iter_zero]

lemma SIter_zero (e : Fin k → ℕ) : mctx.SIter e 0 = 0 :=
  mctx.SIterList_zero e (List.finRange k)

lemma SIterList_add (e : Fin k → ℕ) (l : List (Fin k)) (m₁ m₂ : M) :
    mctx.SIterList e l (m₁ + m₂) = mctx.SIterList e l m₁ + mctx.SIterList e l m₂ := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [SIterList, ih, mctx.S_iter_add]

lemma SIter_add (e : Fin k → ℕ) (m₁ m₂ : M) :
    mctx.SIter e (m₁ + m₂) = mctx.SIter e m₁ + mctx.SIter e m₂ :=
  mctx.SIterList_add e (List.finRange k) m₁ m₂

lemma SIterList_smul (e : Fin k → ℕ) (l : List (Fin k)) (c : K) (m : M) :
    mctx.SIterList e l (c • m) = ctx.σIterList e l c • mctx.SIterList e l m := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [SIterList, NonConstDDFieldCtx.σIterList, ih, mctx.S_iter_smul]

lemma SIter_smul (e : Fin k → ℕ) (c : K) (m : M) :
    mctx.SIter e (c • m) = ctx.σIter e c • mctx.SIter e m :=
  mctx.SIterList_smul e (List.finRange k) c m

lemma SIterList_comm_S (e : Fin k → ℕ) (l : List (Fin k)) (r : Fin k) (a : ℕ) (m : M) :
    mctx.SIterList e l (((mctx.S r)^[a]) m) = ((mctx.S r)^[a]) (mctx.SIterList e l m) := by
  induction l with
  | nil => rfl
  | cons s rs ih =>
    simp only [SIterList, ih]
    exact mctx.S_iter_comm s r (e s) a _

lemma SIterList_comp (e f : Fin k → ℕ) (l : List (Fin k)) (m : M) :
    mctx.SIterList e l (mctx.SIterList f l m) = mctx.SIterList (fun r => e r + f r) l m := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [SIterList]
    rw [mctx.SIterList_comm_S e rs r (f r), ← Function.iterate_add_apply, ih]

lemma SIter_comp (e f : Fin k → ℕ) (m : M) :
    mctx.SIter e (mctx.SIter f m) = mctx.SIter (fun r => e r + f r) m :=
  mctx.SIterList_comp e f (List.finRange k) m

lemma D_SIterList (e : Fin k → ℕ) (l : List (Fin k)) (m : M) :
    mctx.D (mctx.SIterList e l m) = ctx.uIterList e l • mctx.SIterList e l (mctx.D m) := by
  induction l with
  | nil => simp [SIterList, NonConstDDFieldCtx.uIterList]
  | cons r rs ih =>
    simp only [SIterList, NonConstDDFieldCtx.uIterList]
    rw [mctx.D_S_iter, ih, mctx.S_iter_smul, smul_smul]

lemma D_SIter (e : Fin k → ℕ) (m : M) :
    mctx.D (mctx.SIter e m) = ctx.uIter e • mctx.SIter e (mctx.D m) :=
  mctx.D_SIterList e (List.finRange k) m

lemma SIter_D (e : Fin k → ℕ) (m : M) :
    mctx.SIter e (mctx.D m) = ctx.uIterInv e • mctx.D (mctx.SIter e m) := by
  rw [mctx.D_SIter, smul_smul, NonConstDDFieldCtx.uIterInv,
      inv_mul_cancel₀ (ctx.uIter_ne_zero e), one_smul]

/-- Key commutation identity on `M`: `S^e (D^i m) = ∑_{j = 0}^i c_{e, i, j} • D^j (S^e m)`. -/
lemma SIter_D_iter (e : Fin k → ℕ) (i : ℕ) (m : M) :
    mctx.SIter e (mctx.D^[i] m) =
      ∑ j ∈ Finset.range (i + 1), ctx.commCoeff e i j • mctx.D^[j] (mctx.SIter e m) := by
  induction i with
  | zero => simp [NonConstDDFieldCtx.commCoeff]
  | succ i ih =>
    rw [Function.iterate_succ_apply', mctx.SIter_D, ih, map_sum, Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        ctx.uIterInv e • mctx.D (ctx.commCoeff e i j • mctx.D^[j] (mctx.SIter e m)) =
          (ctx.uIterInv e * ctx.δ (ctx.commCoeff e i j)) • mctx.D^[j] (mctx.SIter e m) +
          (ctx.uIterInv e * ctx.commCoeff e i j) • mctx.D^[j + 1] (mctx.SIter e m) := by
      intro j _
      rw [mctx.D_smul, smul_add, smul_smul, smul_smul, ← Function.iterate_succ_apply' mctx.D j]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hrhs : ∑ j ∈ Finset.range (i + 2),
        ctx.commCoeff e (i + 1) j • mctx.D^[j] (mctx.SIter e m) =
        ∑ j ∈ Finset.range (i + 2),
          (ctx.uIterInv e * ctx.δ (ctx.commCoeff e i j)) • mctx.D^[j] (mctx.SIter e m) +
        ∑ j ∈ Finset.range (i + 2),
          (ctx.uIterInv e * if j = 0 then 0 else ctx.commCoeff e i (j - 1)) •
            mctx.D^[j] (mctx.SIter e m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [NonConstDDFieldCtx.commCoeff, mul_add, add_smul]
    rw [hrhs]
    congr 1
    · symm
      rw [Finset.sum_range_succ, ctx.commCoeff_eq_zero_of_gt e (Nat.lt_succ_self i),
          ctx.δ_zero, mul_zero, zero_smul, add_zero]
    · rw [Finset.sum_range_succ' (f := fun j =>
          (ctx.uIterInv e * if j = 0 then 0 else ctx.commCoeff e i (j - 1)) •
            mctx.D^[j] (mctx.SIter e m))]
      simp

/-- Evaluation of a non-constant-twist Ore operator `P = ∑ c_{a, e} D^a S^e` on `f ∈ M`. -/
noncomputable def eval (P : NonConstOreOp K k) (f : M) : M :=
  P.sum fun p c => c • mctx.D^[p.1] (mctx.SIter p.2 f)

lemma eval_zero_op (f : M) : mctx.eval 0 f = 0 := by simp [eval]

lemma eval_zero_vec (P : NonConstOreOp K k) : mctx.eval P 0 = 0 := by
  unfold eval; rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun p _ => by rw [mctx.SIter_zero, mctx.D_iter_zero, smul_zero]

lemma eval_single (a : ℕ) (e : Fin k → ℕ) (c : K) (f : M) :
    mctx.eval (Finsupp.single (a, e) c) f = c • mctx.D^[a] (mctx.SIter e f) := by
  unfold eval
  rw [Finsupp.sum_single_index (by simp)]

lemma eval_add (P Q : NonConstOreOp K k) (f : M) :
    mctx.eval (P + Q) f = mctx.eval P f + mctx.eval Q f := by
  unfold eval
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]

lemma eval_neg (P : NonConstOreOp K k) (f : M) :
    mctx.eval (-P) f = -mctx.eval P f := by
  have h := mctx.eval_add P (-P) f
  rw [add_neg_cancel, mctx.eval_zero_op] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma eval_smul (c : K) (P : NonConstOreOp K k) (f : M) :
    mctx.eval (c • P) f = c • mctx.eval P f := by
  by_cases hc : c = 0
  · subst hc; simp [mctx.eval_zero_op]
  · unfold eval
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => by simp [smul_smul]

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → NonConstOreOp K k) (f : M) :
    mctx.eval (∑ i ∈ s, F i) f = ∑ i ∈ s, mctx.eval (F i) f := by
  induction s using Finset.cons_induction with
  | empty => simp [mctx.eval_zero_op]
  | cons x s hx ih => simp [Finset.sum_cons, mctx.eval_add, ih]

lemma eval_vec_add (P : NonConstOreOp K k) (f g : M) :
    mctx.eval P (f + g) = mctx.eval P f + mctx.eval P g := by
  unfold eval; rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by rw [mctx.SIter_add, mctx.D_iter_add, smul_add]

lemma eval_ncMonMul (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) (m : M) :
    mctx.eval (ncMonMul ctx a e u i f v) m =
      u • mctx.D^[a] (mctx.SIter e (v • mctx.D^[i] (mctx.SIter f m))) := by
  unfold ncMonMul
  rw [mctx.eval_finset_sum]
  have hinner : ∀ j ∈ Finset.range (i + 1),
      mctx.eval (∑ x ∈ Finset.range (a + 1),
        Finsupp.single (a - x + j, fun r => e r + f r)
          ((a.choose x : K) * u * ctx.δ^[x] (ctx.σIter e v * ctx.commCoeff e i j))) m =
      u • mctx.D^[a] ((ctx.σIter e v * ctx.commCoeff e i j) •
        mctx.D^[j] (mctx.SIter (fun r => e r + f r) m)) := by
    intro j _
    rw [mctx.eval_finset_sum, mctx.D_iter_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mctx.eval_single, smul_smul, ← Function.iterate_add_apply]
    congr 1; ring
  rw [Finset.sum_congr rfl hinner]
  rw [mctx.SIter_smul, mctx.SIter_D_iter, Finset.smul_sum, mctx.D_iter_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mctx.SIter_comp]

/-- **Target 2c (Action compatibility)**: `eval (P * Q) f = eval P (eval Q f)`. -/
theorem eval_ncOreMul (P Q : NonConstOreOp K k) (f : M) :
    mctx.eval (ncOreMul ctx P Q) f = mctx.eval P (mctx.eval Q f) := by
  unfold ncOreMul
  rw [Finsupp.sum, mctx.eval_finset_sum]
  conv_rhs => unfold eval; rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum, mctx.eval_finset_sum]
  conv_rhs => rw [Finsupp.sum]
  have hSI : ∀ (s : Finset (MultiIdx k)),
      mctx.SIter p.2 (∑ x ∈ s, Q x • mctx.D^[x.1] (mctx.SIter x.2 f)) =
      ∑ x ∈ s, mctx.SIter p.2 (Q x • mctx.D^[x.1] (mctx.SIter x.2 f)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [mctx.SIter_zero]
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, mctx.SIter_add, ih]
  rw [hSI Q.support, mctx.D_iter_finset_sum, Finset.smul_sum]

  refine Finset.sum_congr rfl fun r _ => ?_
  exact mctx.eval_ncMonMul p.1 p.2 (P p) r.1 r.2 (Q r) f

/-- Homogeneous non-constant-twist DD predicate: `∃ P ≠ 0, eval P f = 0`. -/
def IsNonConstDDHom (f : M) : Prop :=
  ∃ P : NonConstOreOp K k, P ≠ 0 ∧ mctx.eval P f = 0

/-- Inhomogeneous non-constant-twist DD predicate: `∃ P ≠ 0, ∃ r ∈ K, eval P f = r • one`. -/
def IsNonConstDD (f : M) : Prop :=
  ∃ (P : NonConstOreOp K k) (r : K), P ≠ 0 ∧ mctx.eval P f = r • mctx.one

noncomputable def opConst (c : K) : NonConstOreOp K k := Finsupp.single (0, fun _ => 0) c
noncomputable def opD : NonConstOreOp K k := Finsupp.single (1, fun _ => 0) 1
noncomputable def opS (r : Fin k) : NonConstOreOp K k :=
  Finsupp.single (0, fun s => if s = r then 1 else 0) 1

lemma opD_ne_zero : (opD : NonConstOreOp K k) ≠ 0 := by
  intro h
  have := congrArg (fun P : NonConstOreOp K k => P (1, fun _ => 0)) h
  simp [opD] at this

lemma opS_ne_zero (r : Fin k) : (opS r : NonConstOreOp K k) ≠ 0 := by
  intro h
  have := congrArg (fun P : NonConstOreOp K k => P (0, fun s => if s = r then 1 else 0)) h
  simp [opS] at this

lemma eval_opD (f : M) : mctx.eval opD f = mctx.D f := by
  rw [opD, mctx.eval_single, one_smul, Function.iterate_one]
  unfold SIter
  have h0 : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l f = f := by
    intro l; induction l with
    | nil => rfl
    | cons r rs ih => simp [SIterList, ih]
  rw [h0]

lemma eval_opS (i : Fin k) (f : M) : mctx.eval (opS i) f = mctx.S i f := by
  rw [opS, mctx.eval_single, one_smul, Function.iterate_zero_apply]
  unfold SIter
  have hlist : ∀ (l : List (Fin k)), l.Nodup →
      mctx.SIterList (fun s => if s = i then 1 else 0) l f =
        if i ∈ l then mctx.S i f else f := by
    intro l hl
    induction l with
    | nil => simp [SIterList]
    | cons r rs ih =>
      rw [List.nodup_cons] at hl
      simp only [SIterList, ih hl.2, List.mem_cons]
      by_cases hri : r = i
      · subst hri; simp [hl.1]
      · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
  have hmem : i ∈ List.finRange k := List.mem_finRange i
  rw [hlist (List.finRange k) (List.nodup_finRange k)]; simp only [hmem, ↓reduceIte]

/-- Inhomogeneous and homogeneous non-constant-twist DD are equivalent. -/
theorem isNonConstDD_iff_isNonConstDDHom (f : M) :
    mctx.IsNonConstDD f ↔ mctx.IsNonConstDDHom f := by
  constructor
  · rintro ⟨P, r, hP, hPf⟩
    by_cases hr : r = 0
    · subst hr; exact ⟨P, hP, by rw [hPf, zero_smul]⟩
    · let Q : NonConstOreOp K k := ncOreMul ctx (ncOreMul ctx opD (opConst r⁻¹)) P
      have hConst_ne : (opConst r⁻¹ : NonConstOreOp K k) ≠ 0 := by
        intro h
        have := congrArg (fun T : NonConstOreOp K k => T (0, fun _ => 0)) h
        simp [opConst, inv_ne_zero hr] at this
      have hQ : Q ≠ 0 :=
        ncOreMul_ne_zero ctx (ncOreMul_ne_zero ctx opD_ne_zero hConst_ne) hP
      refine ⟨Q, hQ, ?_⟩
      dsimp only [Q]
      rw [mctx.eval_ncOreMul, hPf, mctx.eval_ncOreMul, mctx.eval_opD]
      have hC : mctx.eval (opConst r⁻¹) (r • mctx.one) = mctx.one := by
        rw [opConst, mctx.eval_single, Function.iterate_zero_apply]
        have h0 : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (r • mctx.one) = r • mctx.one := by
          intro l; induction l with
          | nil => rfl
          | cons s rs ih => simp [SIterList, ih]
        change r⁻¹ • mctx.SIterList (fun _ => 0) (List.finRange k) (r • mctx.one) = mctx.one
        rw [h0, smul_smul, inv_mul_cancel₀ hr, one_smul]
      rw [hC, mctx.D_one]
  · rintro ⟨P, hP, hPf⟩
    exact ⟨P, 0, hP, by rw [hPf, zero_smul]⟩

/-- Closure under addition. -/
theorem isNonConstDD_add {f g : M} (hf : mctx.IsNonConstDD f) (hg : mctx.IsNonConstDD g) :
    mctx.IsNonConstDD (f + g) := by
  rw [mctx.isNonConstDD_iff_isNonConstDDHom] at hf hg ⊢
  rcases hf with ⟨P, hP, hPf⟩
  rcases hg with ⟨Q, hQ, hQg⟩
  obtain ⟨U, V, hU, _, hUV⟩ := nc_left_ore ctx hP hQ
  refine ⟨ncOreMul ctx U P, ncOreMul_ne_zero ctx hU hP, ?_⟩
  rw [mctx.eval_vec_add, mctx.eval_ncOreMul, hPf, mctx.eval_zero_vec, zero_add,
      hUV, mctx.eval_ncOreMul, hQg, mctx.eval_zero_vec]

/-- Closure under `K`-scalar multiplication. -/
theorem isNonConstDD_smul (c : K) {f : M} (hf : mctx.IsNonConstDD f) :
    mctx.IsNonConstDD (c • f) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]
    exact ⟨opD, 0, opD_ne_zero, by rw [mctx.eval_zero_vec, zero_smul]⟩
  · rw [mctx.isNonConstDD_iff_isNonConstDDHom] at hf ⊢
    rcases hf with ⟨P, hP, hPf⟩
    have hConst_ne : (opConst c⁻¹ : NonConstOreOp K k) ≠ 0 := by
      intro h
      have := congrArg (fun T : NonConstOreOp K k => T (0, fun _ => 0)) h
      simp [opConst, inv_ne_zero hc] at this
    refine ⟨ncOreMul ctx P (opConst c⁻¹), ncOreMul_ne_zero ctx hP hConst_ne, ?_⟩
    rw [mctx.eval_ncOreMul]
    have hC : mctx.eval (opConst c⁻¹) (c • f) = f := by
      rw [opConst, mctx.eval_single, Function.iterate_zero_apply]
      have h0 : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (c • f) = c • f := by
        intro l; induction l with
        | nil => rfl
        | cons s rs ih => simp [SIterList, ih]
      change c⁻¹ • mctx.SIterList (fun _ => 0) (List.finRange k) (c • f) = f
      rw [h0, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hC, hPf]

/-- Closure under subtraction. -/
theorem isNonConstDD_sub {f g : M} (hf : mctx.IsNonConstDD f) (hg : mctx.IsNonConstDD g) :
    mctx.IsNonConstDD (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul K g]
  exact mctx.isNonConstDD_add hf (mctx.isNonConstDD_smul (-1) hg)

/-- Closure under differentiation `D`. -/
theorem isNonConstDD_D {f : M} (hf : mctx.IsNonConstDD f) : mctx.IsNonConstDD (mctx.D f) := by
  rw [mctx.isNonConstDD_iff_isNonConstDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := nc_left_ore ctx hP opD_ne_zero
  refine ⟨V, hV, ?_⟩
  rw [← mctx.eval_opD f, ← mctx.eval_ncOreMul, ← hUV, mctx.eval_ncOreMul, hPf, mctx.eval_zero_vec]

/-- Closure under each substitution generator `S i`. -/
theorem isNonConstDD_S (i : Fin k) {f : M} (hf : mctx.IsNonConstDD f) :
    mctx.IsNonConstDD (mctx.S i f) := by
  rw [mctx.isNonConstDD_iff_isNonConstDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := nc_left_ore ctx hP (opS_ne_zero i)
  refine ⟨V, hV, ?_⟩
  rw [← mctx.eval_opS i f, ← mctx.eval_ncOreMul, ← hUV, mctx.eval_ncOreMul, hPf, mctx.eval_zero_vec]

/-- Master pullback theorem: if `P ≠ 0` and `eval P g` is non-constant-twist DD,
    then `g` is non-constant-twist DD. -/
theorem isNonConstDD_of_eval_op {P : NonConstOreOp K k} (hP : P ≠ 0) {g : M}
    (hg : mctx.IsNonConstDD (mctx.eval P g)) : mctx.IsNonConstDD g := by
  rw [mctx.isNonConstDD_iff_isNonConstDDHom] at hg ⊢
  rcases hg with ⟨Q, hQ, hQg⟩
  exact ⟨ncOreMul ctx Q P, ncOreMul_ne_zero ctx hQ hP, by rw [mctx.eval_ncOreMul, hQg]⟩

end NonConstDDModuleCtx

end NonConstOre
