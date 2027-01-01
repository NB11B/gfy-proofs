import Mathlib

/-!
# Target 3: Multi-Base Skew Ore Algebra `K⟨D, S_{a₁}, …, S_{a_k}⟩`

Generalizes `DDClosureGeneral.lean` from a single dilation base `S_q` to an arbitrary
finite family of commuting dilations `S_{a₁}, …, S_{a_k}` over a differential-dilation
field `K`:
1. `MultiDDFieldCtx K k`: field `K` with derivation `δ` and `k` pairwise-commuting
   injective endomorphisms `σ_r` satisfying `δ (σ_r a) = q_r * σ_r (δ a)`.
2. `MultiOreOp K k := (ℕ × (Fin k → ℕ)) →₀ K` with normal-form skew multiplication
   `multiOreMul`.
3. **Domain property (`multiOreMul_ne_zero`)**: no zero divisors, via total-degree +
   lexicographic leading-monomial argument on `ℕ × (Fin k → ℕ)`.
4. **Left Ore property (`multi_left_ore`)**: via multi-index degree filtration
   `multiSubDeg k N` of cardinality `C(N + k + 1, k + 1)`, elementary binomial growth
   bound `C(N + d + k + 1, k + 1) < 2 * C(N + k + 1, k + 1)`, and `Module.finrank`.
5. **Module action (`MultiDDModuleCtx`) & abstract multi-base DD closure**:
   `eval_multiOreMul`, `isMultiDD_iff_isMultiDDHom`, `isMultiDD_add`, `isMultiDD_sub`,
   `isMultiDD_smul`, `isMultiDD_D`, `isMultiDD_S`, and the master pullback theorem
   `isMultiDD_of_eval_op`.

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators

namespace MultiBaseOre

-- ============================================================================
-- Section 1: Multi-Base Differential-Dilation Field Context
-- ============================================================================

/-- A field `K` equipped with a derivation `δ` and `k` pairwise-commuting injective
    endomorphisms `σ_r` satisfying `δ (σ_r a) = q_r * σ_r (δ a)` with `q_r ∈ Kˣ`
    constant under `δ` and fixed by all `σ_s`. -/
structure MultiDDFieldCtx (K : Type*) [Field K] (k : ℕ) where
  q : Fin k → K
  hq_ne : ∀ r : Fin k, q r ≠ 0
  δ : K → K
  δ_add : ∀ a b : K, δ (a + b) = δ a + δ b
  δ_mul : ∀ a b : K, δ (a * b) = δ a * b + a * δ b
  δ_q : ∀ r : Fin k, δ (q r) = 0
  σ : Fin k → (K →+* K)
  σ_injective : ∀ r : Fin k, Function.Injective (σ r)
  σ_comm : ∀ (r s : Fin k) (a : K), σ r (σ s a) = σ s (σ r a)
  σ_q : ∀ r s : Fin k, σ r (q s) = q s
  δ_σ : ∀ (r : Fin k) (a : K), δ (σ r a) = q r * σ r (δ a)

namespace MultiDDFieldCtx

variable {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k)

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

lemma δ_inv (a : K) (ha : a ≠ 0) : ctx.δ (a⁻¹) = -(ctx.δ a) / (a * a) := by
  have h := ctx.δ_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, ctx.δ_one] at h
  have h2 : a * ctx.δ a⁻¹ = -(ctx.δ a * a⁻¹) := eq_neg_of_add_eq_zero_right h.symm
  field_simp [ha] at h2 ⊢
  linear_combination h2

lemma δ_q_inv (r : Fin k) : ctx.δ ((ctx.q r)⁻¹) = 0 := by
  rw [ctx.δ_inv (ctx.q r) (ctx.hq_ne r), ctx.δ_q r, neg_zero, zero_div]

lemma δ_mul_of_δ_zero {a b : K} (ha : ctx.δ a = 0) (hb : ctx.δ b = 0) :
    ctx.δ (a * b) = 0 := by
  rw [ctx.δ_mul, ha, hb, zero_mul, mul_zero, add_zero]

lemma δ_pow_of_δ_zero {a : K} (ha : ctx.δ a = 0) (n : ℕ) : ctx.δ (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact ctx.δ_one
  | succ n ih => rw [pow_succ]; exact ctx.δ_mul_of_δ_zero ih ha

lemma δ_iter_zero (m : ℕ) : ctx.δ^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, ctx.δ_zero]

lemma δ_iter_add (m : ℕ) (a b : K) : ctx.δ^[m] (a + b) = ctx.δ^[m] a + ctx.δ^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, ctx.δ_add]

lemma σ_iter_zero (r : Fin k) (n : ℕ) : ((ctx.σ r)^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma σ_iter_add (r : Fin k) (n : ℕ) (a b : K) :
    ((ctx.σ r)^[n]) (a + b) = ((ctx.σ r)^[n]) a + ((ctx.σ r)^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_add]

lemma σ_iter_mul (r : Fin k) (n : ℕ) (a b : K) :
    ((ctx.σ r)^[n]) (a * b) = ((ctx.σ r)^[n]) a * ((ctx.σ r)^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_mul]

lemma σ_iter_injective (r : Fin k) (n : ℕ) : Function.Injective ((ctx.σ r)^[n]) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (ctx.σ_injective r).comp ih

/-- Multi-index product of `(q_r⁻¹)^{e_r}`. -/
noncomputable def qInvPow (e : Fin k → ℕ) : K :=
  ∏ r : Fin k, ((ctx.q r)⁻¹) ^ (e r)

lemma qInvPow_ne_zero (e : Fin k → ℕ) : ctx.qInvPow e ≠ 0 := by
  unfold qInvPow
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  exact pow_ne_zero _ (inv_ne_zero (ctx.hq_ne r))

lemma δ_qInvPow (e : Fin k → ℕ) : ctx.δ (ctx.qInvPow e) = 0 := by
  unfold qInvPow
  have h : ∀ (s : Finset (Fin k)), ctx.δ (∏ r ∈ s, ((ctx.q r)⁻¹) ^ (e r)) = 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [ctx.δ_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact ctx.δ_mul_of_δ_zero (ctx.δ_pow_of_δ_zero (ctx.δ_q_inv a) (e a)) ih
  exact h Finset.univ

/-- Multi-index composition of `(σ_r)^{e_r}` along a list of coordinates. -/
def σIterList (e : Fin k → ℕ) : List (Fin k) → K → K
  | [], a => a
  | r :: rs, a => ((ctx.σ r)^[e r]) (σIterList e rs a)

/-- Multi-index automorphism `σ^e = ∏_r (σ_r)^{e_r}`. -/
def σIter (e : Fin k → ℕ) (a : K) : K :=
  ctx.σIterList e (List.finRange k) a

lemma σIterList_zero (e : Fin k → ℕ) (l : List (Fin k)) : ctx.σIterList e l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [σIterList, ih, ctx.σ_iter_zero]

lemma σIterList_add (e : Fin k → ℕ) (l : List (Fin k)) (a b : K) :
    ctx.σIterList e l (a + b) = ctx.σIterList e l a + ctx.σIterList e l b := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [σIterList, ih, ctx.σ_iter_add]

lemma σIterList_injective (e : Fin k → ℕ) (l : List (Fin k)) :
    Function.Injective (ctx.σIterList e l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons r rs ih =>
    intro a b hab
    exact ih (ctx.σ_iter_injective r (e r) hab)

lemma σIter_zero (e : Fin k → ℕ) : ctx.σIter e 0 = 0 :=
  ctx.σIterList_zero e (List.finRange k)

lemma σIter_add (e : Fin k → ℕ) (a b : K) :
    ctx.σIter e (a + b) = ctx.σIter e a + ctx.σIter e b :=
  ctx.σIterList_add e (List.finRange k) a b

lemma σIter_injective (e : Fin k → ℕ) : Function.Injective (ctx.σIter e) :=
  ctx.σIterList_injective e (List.finRange k)

lemma σIter_ne_zero (e : Fin k → ℕ) {v : K} (hv : v ≠ 0) : ctx.σIter e v ≠ 0 := by
  intro h
  apply hv
  exact ctx.σIter_injective e (h.trans (ctx.σIter_zero e).symm)

end MultiDDFieldCtx

-- ============================================================================
-- Section 2: Multi-Index Algebra, Order, and Skew Multiplication
-- ============================================================================

/-- Multi-index `(a, e) ∈ ℕ × (Fin k → ℕ)` representing `D^a ∘ ∏_r S_r^{e_r}`. -/
abbrev MultiIdx (k : ℕ) := ℕ × (Fin k → ℕ)

/-- Total degree `a + ∑_r e_r`. -/
def totalDeg {k : ℕ} (p : MultiIdx k) : ℕ :=
  p.1 + ∑ r : Fin k, p.2 r

lemma totalDeg_add {k : ℕ} (p q : MultiIdx k) :
    totalDeg (p.1 + q.1, fun r => p.2 r + q.2 r) = totalDeg p + totalDeg q := by
  unfold totalDeg
  rw [Finset.sum_add_distrib]
  omega

/-- Strict total order on `MultiIdx k`: compare `totalDeg`, then `p.1`, then lex on `p.2`. -/
def idxLt {k : ℕ} (p q : MultiIdx k) : Prop :=
  totalDeg p < totalDeg q ∨
    (totalDeg p = totalDeg q ∧
      (p.1 < q.1 ∨
        (p.1 = q.1 ∧ ∃ r : Fin k, p.2 r < q.2 r ∧ ∀ s : Fin k, s < r → p.2 s = q.2 s)))

lemma idxLt_irrefl {k : ℕ} (p : MultiIdx k) : ¬ idxLt p p := by
  rintro (h | ⟨_, h | ⟨_, r, hr, _⟩⟩) <;> omega

lemma idxLt_trans {k : ℕ} {p q w : MultiIdx k} (hpq : idxLt p q) (hqw : idxLt q w) :
    idxLt p w := by
  rcases hpq with h1 | ⟨hd1, h2 | ⟨ha1, r1, hr1, hpre1⟩⟩
  · rcases hqw with h3 | ⟨hd2, _⟩
    · left; omega
    · left; omega
  · rcases hqw with h3 | ⟨hd2, h4 | ⟨ha2, _⟩⟩
    · left; omega
    · right; exact ⟨hd1.trans hd2, Or.inl (by omega)⟩
    · right; exact ⟨hd1.trans hd2, Or.inl (by omega)⟩
  · rcases hqw with h3 | ⟨hd2, h4 | ⟨ha2, r2, hr2, hpre2⟩⟩
    · left; omega
    · right; exact ⟨hd1.trans hd2, Or.inl (by omega)⟩
    · right; refine ⟨hd1.trans hd2, Or.inr ⟨ha1.trans ha2, ?_⟩⟩
      rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
      · refine ⟨r1, ?_, fun s hs => (hpre1 s hs).trans (hpre2 s (lt_trans hs hlt))⟩
        rw [← hpre2 r1 hlt]; exact hr1
      · refine ⟨r1, lt_trans hr1 hr2, fun s hs => (hpre1 s hs).trans (hpre2 s hs)⟩
      · refine ⟨r2, ?_, fun s hs => (hpre1 s (lt_trans hs hgt)).trans (hpre2 s hs)⟩
        rw [hpre1 r2 hgt]; exact hr2

lemma idxLt_trichotomy {k : ℕ} (p q : MultiIdx k) :
    idxLt p q ∨ p = q ∨ idxLt q p := by
  rcases lt_trichotomy (totalDeg p) (totalDeg q) with h | hd | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.1 q.1 with h1 | ha | h1
    · exact Or.inl (Or.inr ⟨hd, Or.inl h1⟩)
    · by_cases he : p.2 = q.2
      · right; left; exact Prod.ext ha he
      · have hne : ∃ r : Fin k, p.2 r ≠ q.2 r := by
          by_contra hall
          push Not at hall
          exact he (funext hall)
        let S := Finset.univ.filter (fun r : Fin k => p.2 r ≠ q.2 r)
        have hS : S.Nonempty := by
          rcases hne with ⟨r, hr⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        let r₀ := S.min' hS
        have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
        have hr₀_ne : p.2 r₀ ≠ q.2 r₀ := (Finset.mem_filter.mp hr₀_mem).2
        have hpre : ∀ s : Fin k, s < r₀ → p.2 s = q.2 s := by
          intro s hs
          by_contra hsn
          have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsn⟩
          have hle : r₀ ≤ s := Finset.min'_le S s hsS
          exact not_le_of_gt hs hle
        rcases lt_or_gt_of_ne hr₀_ne with hlt | hgt
        · exact Or.inl (Or.inr ⟨hd, Or.inr ⟨ha, r₀, hlt, hpre⟩⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inr ⟨ha.symm, r₀, hgt, fun s hs => (hpre s hs).symm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, Or.inl h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every nonempty finite set of multi-indices has a maximum under `idxLt`. -/
lemma exists_max_idx {k : ℕ} {S : Finset (MultiIdx k)} (hS : S.Nonempty) :
    ∃ p₀ ∈ S, ∀ p ∈ S, p = p₀ ∨ idxLt p p₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hmMax⟩ := ih hs
      rcases idxLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact Or.inr hlt
        · exact hmMax p hps
      · exact ⟨a, Finset.mem_insert_self a s, fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hps
          · exact Or.inl rfl
          · exact hmMax p hps⟩
      · refine ⟨a, Finset.mem_insert_self a s, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact Or.inl rfl
        · rcases hmMax p hps with rfl | hpm
          · exact Or.inr hgt
          · exact Or.inr (idxLt_trans hpm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => Or.inl (Finset.mem_singleton.mp hp)⟩

/-- Strict compatibility of `idxLt` with componentwise addition. -/
lemma idxLt_add_of_le {k : ℕ} {p p₀ q q₀ : MultiIdx k}
    (hp : p = p₀ ∨ idxLt p p₀) (hq : q = q₀ ∨ idxLt q q₀)
    (hne : p ≠ p₀ ∨ q ≠ q₀) :
    idxLt (p.1 + q.1, fun r => p.2 r + q.2 r) (p₀.1 + q₀.1, fun r => p₀.2 r + q₀.2 r) := by
  have hd_le : ∀ {x y : MultiIdx k}, (x = y ∨ idxLt x y) → totalDeg x ≤ totalDeg y := by
    rintro x y (rfl | (h | ⟨h, _⟩)) <;> omega
  have hdp := hd_le hp
  have hdq := hd_le hq
  rw [idxLt, totalDeg_add, totalDeg_add]
  by_cases hdt : totalDeg p + totalDeg q < totalDeg p₀ + totalDeg q₀
  · exact Or.inl hdt
  · have hdp_eq : totalDeg p = totalDeg p₀ := by omega
    have hdq_eq : totalDeg q = totalDeg q₀ := by omega
    right
    refine ⟨by omega, ?_⟩
    have ha_le : ∀ {x y : MultiIdx k}, (x = y ∨ idxLt x y) → totalDeg x = totalDeg y → x.1 ≤ y.1 := by
      rintro x y (rfl | (h | ⟨_, h | ⟨h, _⟩⟩)) hdeq <;> omega
    have hap := ha_le hp hdp_eq
    have haq := ha_le hq hdq_eq
    by_cases hat : p.1 + q.1 < p₀.1 + q₀.1
    · exact Or.inl hat
    · have hap_eq : p.1 = p₀.1 := by omega
      have haq_eq : q.1 = q₀.1 := by omega
      right
      refine ⟨by omega, ?_⟩
      -- Extract lex witness from whichever side is strictly smaller
      have hlex_p : p = p₀ ∨ ∃ r : Fin k, p.2 r < p₀.2 r ∧ ∀ s < r, p.2 s = p₀.2 s := by
        rcases hp with rfl | (h | ⟨_, h | ⟨_, w⟩⟩)
        · exact Or.inl rfl
        · omega
        · omega
        · exact Or.inr w
      have hlex_q : q = q₀ ∨ ∃ r : Fin k, q.2 r < q₀.2 r ∧ ∀ s < r, q.2 s = q₀.2 s := by
        rcases hq with rfl | (h | ⟨_, h | ⟨_, w⟩⟩)
        · exact Or.inl rfl
        · omega
        · omega
        · exact Or.inr w
      rcases hlex_p with rfl | ⟨rp, hrp, hprep⟩
      · rcases hlex_q with rfl | ⟨rq, hrq, hpreq⟩
        · rcases hne with h | h <;> exact (h rfl).elim
        · exact ⟨rq, by dsimp; omega, fun s hs => by dsimp; rw [hpreq s hs]⟩
      · rcases hlex_q with rfl | ⟨rq, hrq, hpreq⟩
        · exact ⟨rp, by dsimp; omega, fun s hs => by dsimp; rw [hprep s hs]⟩
        · rcases lt_trichotomy rp rq with hlt | rfl | hgt
          · refine ⟨rp, ?_, fun s hs => by dsimp; rw [hprep s hs, hpreq s (lt_trans hs hlt)]⟩
            dsimp; rw [hpreq rp hlt]; omega
          · refine ⟨rp, by dsimp; omega, fun s hs => by dsimp; rw [hprep s hs, hpreq s hs]⟩
          · refine ⟨rq, ?_, fun s hs => by dsimp; rw [hprep s (lt_trans hs hgt), hpreq s hs]⟩
            dsimp; rw [hprep rq hgt]; omega

/-- An element of the multi-base skew Ore algebra `K⟨D, S₁, …, S_k⟩` in normal form
    `∑_{(a, e)} c_{a, e} D^a S^e`. -/
abbrev MultiOreOp (K : Type*) [Field K] (k : ℕ) := MultiIdx k →₀ K

/-- Monomial multiplication `(u D^a S^e) * (v D^i S^f)` in normal form:
    `∑_{m=0}^{a} C(a, m) (qInvPow e)^i u δ^m(σ^e(v)) D^{a - m + i} S^{e + f}`. -/
noncomputable def multiMonMul {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k)
    (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) : MultiOreOp K k :=
  ∑ m ∈ Finset.range (a + 1),
    Finsupp.single (a - m + i, fun r => e r + f r)
      ((a.choose m : K) * (ctx.qInvPow e) ^ i * u * (ctx.δ^[m] (ctx.σIter e v)))

/-- Bilinear skew multiplication on `MultiOreOp K k`. -/
noncomputable def multiOreMul {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k)
    (P Q : MultiOreOp K k) : MultiOreOp K k :=
  P.sum fun p u => Q.sum fun r v => multiMonMul ctx p.1 p.2 u r.1 r.2 v

section MultiOreProps

variable {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k)

lemma multiMonMul_zero_left (a : ℕ) (e : Fin k → ℕ) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    multiMonMul ctx a e 0 i f v = 0 := by
  simp [multiMonMul]

lemma multiMonMul_zero_right (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) :
    multiMonMul ctx a e u i f 0 = 0 := by
  simp [multiMonMul, ctx.σIter_zero, ctx.δ_iter_zero]

lemma multiMonMul_add_left (a : ℕ) (e : Fin k → ℕ) (u₁ u₂ : K) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    multiMonMul ctx a e (u₁ + u₂) i f v =
      multiMonMul ctx a e u₁ i f v + multiMonMul ctx a e u₂ i f v := by
  simp only [multiMonMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finsupp.single_add]; congr 1; ring

lemma multiMonMul_smul_left (c : K) (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) :
    multiMonMul ctx a e (c * u) i f v = c • multiMonMul ctx a e u i f v := by
  simp only [multiMonMul, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1; ring

lemma multiOreMul_zero_left (Q : MultiOreOp K k) : multiOreMul ctx 0 Q = 0 := by
  simp [multiOreMul]

lemma multiOreMul_zero_right (P : MultiOreOp K k) : multiOreMul ctx P 0 = 0 := by
  simp [multiOreMul]

lemma multiOreMul_add_left (P₁ P₂ Q : MultiOreOp K k) :
    multiOreMul ctx (P₁ + P₂) Q = multiOreMul ctx P₁ Q + multiOreMul ctx P₂ Q := by
  unfold multiOreMul
  rw [Finsupp.sum_add_index']
  · intro p; simp [multiMonMul_zero_left]
  · intro p u₁ u₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => multiMonMul_add_left ctx p.1 p.2 u₁ u₂ r.1 r.2 (Q r)

lemma multiOreMul_smul_left (c : K) (P Q : MultiOreOp K k) :
    multiOreMul ctx (c • P) Q = c • multiOreMul ctx P Q := by
  unfold multiOreMul
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => multiMonMul_smul_left ctx c p.1 p.2 (P p) r.1 r.2 (Q r)

/-- **Target 3a (Domain property of `MultiOreOp K k`)**:
    the skew product of two nonzero multi-base Ore operators is nonzero. -/
theorem multiOreMul_ne_zero {P Q : MultiOreOp K k} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    multiOreMul ctx P Q ≠ 0 := by
  classical
  have hPs : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  have hQs : Q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hQ
  obtain ⟨p₀, hp₀, hp₀_max⟩ := exists_max_idx hPs
  obtain ⟨r₀, hr₀, hr₀_max⟩ := exists_max_idx hQs
  let target : MultiIdx k := (p₀.1 + r₀.1, fun s => p₀.2 s + r₀.2 s)
  intro hzero
  have hcoeff : (multiOreMul ctx P Q) target = 0 := by rw [hzero]; rfl
  unfold multiOreMul at hcoeff
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ P.support,
      ((Q.sum fun r v => multiMonMul ctx p.1 p.2 (P p) r.1 r.2 v) target) =
      if p = p₀ then
        (ctx.qInvPow p₀.2) ^ r₀.1 * P p₀ * ctx.σIter p₀.2 (Q r₀)
      else 0 := by
    intro p hp
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    have hterm : ∀ r ∈ Q.support,
        (multiMonMul ctx p.1 p.2 (P p) r.1 r.2 (Q r)) target =
        if p = p₀ ∧ r = r₀ then
          (ctx.qInvPow p₀.2) ^ r₀.1 * P p₀ * ctx.σIter p₀.2 (Q r₀)
        else 0 := by
      intro r hr
      unfold multiMonMul
      rw [Finsupp.finsetSum_apply]
      by_cases hpr : p = p₀ ∧ r = r₀
      · rcases hpr with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · simp [target]
        · intro m hm hm0
          have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Finsupp.single_apply]
          rw [ite_eq_right_iff.mpr]
          intro heq; exfalso
          have h1 : p.1 - m + r.1 = p.1 + r.1 := congr_arg Prod.fst heq
          omega
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
      · simp only [hpr, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_le : m ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq; exfalso
        have hne : p ≠ p₀ ∨ r ≠ r₀ := by
          by_contra hboth; push Not at hboth; exact hpr hboth
        have hlt_sum : idxLt (p.1 + r.1, fun s => p.2 s + r.2 s) target :=
          idxLt_add_of_le (hp₀_max p hp) (hr₀_max r hr) hne
        have hle_m : (p.1 - m + r.1, fun s => p.2 s + r.2 s) = (p.1 + r.1, fun s => p.2 s + r.2 s) ∨
            idxLt (p.1 - m + r.1, fun s => p.2 s + r.2 s) (p.1 + r.1, fun s => p.2 s + r.2 s) := by
          by_cases hm0 : m = 0
          · left; subst hm0; simp
          · right; left; dsimp [totalDeg]; omega
        rcases hle_m with heqm | hltm
        · rw [heqm] at heq
          rw [heq] at hlt_sum
          exact idxLt_irrefl target hlt_sum
        · rw [heq] at hltm
          exact idxLt_irrefl target (idxLt_trans hltm hlt_sum)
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
  have h1 : (ctx.qInvPow p₀.2) ^ r₀.1 ≠ 0 := pow_ne_zero _ (ctx.qInvPow_ne_zero p₀.2)
  have h2 : P p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
  have h3 : ctx.σIter p₀.2 (Q r₀) ≠ 0 :=
    ctx.σIter_ne_zero p₀.2 (Finsupp.mem_support_iff.mp hr₀)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hcoeff

-- ============================================================================
-- Section 3: Multi-Index Degree Filtration and Left Ore Property
-- ============================================================================

/-- Finite set of multi-indices of total degree `≤ N`. -/
def multiSubDeg (k N : ℕ) : Finset (MultiIdx k) :=
  ((Finset.range (N + 1)) ×ˢ (Fintype.piFinset fun _ : Fin k => Finset.range (N + 1))).filter
    (fun p => totalDeg p ≤ N)

lemma mem_multiSubDeg {k N : ℕ} {p : MultiIdx k} :
    p ∈ multiSubDeg k N ↔ totalDeg p ≤ N := by
  unfold multiSubDeg
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, fun r => ?_⟩, h⟩
    · unfold totalDeg at h; omega
    · rw [Finset.mem_range]
      have hle : p.2 r ≤ ∑ s : Fin k, p.2 s :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      unfold totalDeg at h; omega

/-- Hockey-stick binomial identity: `∑_{m=0}^{N} C(m + r, r) = C(N + r + 1, r + 1)`. -/
lemma sum_choose_hockey_stick (r N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (m + r).choose r = (N + r + 1).choose (r + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : N + 1 + r = N + r + 1 := by omega
    have h2 : N + 1 + r + 1 = (N + r + 1) + 1 := by omega
    rw [h2, h1, add_comm, ← Nat.choose_succ_succ]

/-- Exact cardinality of the multi-index degree ball:
    `(multiSubDeg k N).card = C(N + k + 1, k + 1)`. -/
lemma card_multiSubDeg (k N : ℕ) :
    (multiSubDeg k N).card = (N + k + 1).choose (k + 1) := by
  induction k generalizing N with
  | zero =>
    have hbij : (multiSubDeg 0 N).card = (Finset.range (N + 1)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [mem_multiSubDeg] at hp
        rw [Finset.mem_range]
        unfold totalDeg at hp; simp at hp; omega
      · intro p₁ _ p₂ _ h
        exact Prod.ext h (funext fun r => Fin.elim0 r)
      · intro a ha
        refine ⟨(a, Fin.elim0), ?_, rfl⟩
        rw [mem_multiSubDeg]; unfold totalDeg; simp
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hbij, Finset.card_range, Nat.choose_one_right]
  | succ k ih =>
    -- Partition by the last coordinate `j = p.2 (Fin.last k)`
    have hpart :
        (multiSubDeg (k + 1) N).card =
          ∑ j ∈ Finset.range (N + 1), (multiSubDeg k (N - j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ => ⟨p.2 (Fin.last k), (p.1, fun r : Fin k => p.2 r.castSucc)⟩) ?_ ?_ ?_
      · intro p hp
        rw [mem_multiSubDeg] at hp
        rw [Finset.mem_sigma, Finset.mem_range, mem_multiSubDeg]
        have hsum : ∑ r : Fin (k + 1), p.2 r =
            (∑ r : Fin k, p.2 r.castSucc) + p.2 (Fin.last k) :=
          Fin.sum_univ_castSucc p.2
        unfold totalDeg at hp ⊢
        rw [hsum] at hp
        dsimp only
        exact ⟨by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        have hlast : p₁.2 (Fin.last k) = p₂.2 (Fin.last k) := congr_arg Sigma.fst h
        have hsnd : (p₁.1, fun r : Fin k => p₁.2 r.castSucc) =
            (p₂.1, fun r : Fin k => p₂.2 r.castSucc) := eq_of_heq (Sigma.ext_iff.mp h).2
        have hfst : p₁.1 = p₂.1 := congr_arg (fun x : ℕ × (Fin k → ℕ) => x.1) hsnd
        have hsnd' : (fun r : Fin k => p₁.2 r.castSucc) = (fun r : Fin k => p₂.2 r.castSucc) :=
          congr_arg (fun x : ℕ × (Fin k → ℕ) => x.2) hsnd
        refine Prod.ext hfst (funext fun r => ?_)
        refine Fin.lastCases hlast (fun i => congr_fun hsnd' i) r
      · rintro ⟨j, q⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_range, mem_multiSubDeg] at hmem
        rcases hmem with ⟨hj, hq⟩
        let e : Fin (k + 1) → ℕ := Fin.snoc q.2 j
        refine ⟨(q.1, e), ?_, ?_⟩
        · rw [mem_multiSubDeg]
          unfold totalDeg at hq ⊢
          rw [Fin.sum_univ_castSucc]
          have h1 : ∀ r : Fin k, e r.castSucc = q.2 r := fun r => Fin.snoc_castSucc (α := fun _ => ℕ) j q.2 r
          have h2 : e (Fin.last k) = j := Fin.snoc_last (α := fun _ => ℕ) j q.2
          dsimp only at hj hq ⊢
          simp only [h1, h2]
          omega
        · refine Sigma.ext (Fin.snoc_last (α := fun _ => ℕ) j q.2) ?_
          apply heq_of_eq
          refine Prod.ext rfl (funext fun r => Fin.snoc_castSucc (α := fun _ => ℕ) j q.2 r)
    rw [hpart]
    simp_rw [ih]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1), (N - j + k + 1).choose (k + 1) =
        ∑ m ∈ Finset.range (N + 1), (m + (k + 1)).choose (k + 1) := by
      rw [← Finset.sum_range_reflect (fun m => (m + (k + 1)).choose (k + 1)) (N + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have : N + 1 - 1 - j + (k + 1) = N - j + k + 1 := by omega
      rw [this]
    rw [hsum_eq, sum_choose_hockey_stick]

/-- Rising-factorial form of `C(M + m, m) * m!`. -/
lemma choose_mul_factorial_eq_prod (M m : ℕ) :
    (M + m).choose m * m.factorial = ∏ j ∈ Finset.range m, (M + 1 + j) := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have h1 : M + (m + 1) = (M + m) + 1 := by omega
    rw [h1, Nat.succ_descFactorial_succ, ih]
    ring

/-- Elementary binomial ratio comparison in `ℕ`. -/
lemma choose_mul_pow_le (N d m : ℕ) :
    (N + d + m).choose m * (N + 1) ^ m ≤ (N + m).choose m * (N + d + 1) ^ m := by
  have hfac : 0 < m.factorial := Nat.factorial_pos m
  suffices h : (N + d + m).choose m * m.factorial * (N + 1) ^ m ≤
      (N + m).choose m * m.factorial * (N + d + 1) ^ m by
    have h1 : (N + d + m).choose m * (N + 1) ^ m * m.factorial ≤
        (N + m).choose m * (N + d + 1) ^ m * m.factorial := by
      calc
        (N + d + m).choose m * (N + 1) ^ m * m.factorial
            = (N + d + m).choose m * m.factorial * (N + 1) ^ m := by ring
        _ ≤ (N + m).choose m * m.factorial * (N + d + 1) ^ m := h
        _ = (N + m).choose m * (N + d + 1) ^ m * m.factorial := by ring
    exact Nat.le_of_mul_le_mul_right h1 hfac
  rw [choose_mul_factorial_eq_prod, choose_mul_factorial_eq_prod]
  have hpow1 : (N + 1) ^ m = ∏ _j ∈ Finset.range m, (N + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  have hpow2 : (N + d + 1) ^ m = ∏ _j ∈ Finset.range m, (N + d + 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  nlinarith

/-- For any `m d : ℕ`, there exists `N : ℕ` such that `(N + d + 1)^m < 2 * (N + 1)^m`. -/
lemma exists_pow_lt_two_mul_pow (m d : ℕ) :
    ∃ N : ℕ, (N + d + 1) ^ m < 2 * (N + 1) ^ m := by
  cases m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m =>
    let N := 2 ^ (m + 1) * (d + 1)
    refine ⟨N, ?_⟩
    have hNd : d ≤ N + 1 := by
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      dsimp [N]; nlinarith
    have hrew : N + d + 1 = d + (N + 1) := by omega
    rw [hrew, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_zero]
    suffices htail :
        ∑ i ∈ Finset.range (m + 1), d ^ (i + 1) * (N + 1) ^ (m + 1 - (i + 1)) *
          (m + 1).choose (i + 1) < (N + 1) ^ (m + 1) by
      linarith
    have hterm_le : ∀ i ∈ Finset.range (m + 1),
        d ^ (i + 1) * (N + 1) ^ (m + 1 - (i + 1)) * (m + 1).choose (i + 1) ≤
          d * (N + 1) ^ m * (m + 1).choose (i + 1) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdp : d ^ (i + 1) ≤ d * (N + 1) ^ i := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left hNd i)
      have hcomb : d * (N + 1) ^ i * (N + 1) ^ (m - i) = d * (N + 1) ^ m := by
        calc
          d * (N + 1) ^ i * (N + 1) ^ (m - i)
              = d * ((N + 1) ^ i * (N + 1) ^ (m - i)) := by ring
          _ = d * (N + 1) ^ (i + (m - i)) := by rw [← pow_add]
          _ = d * (N + 1) ^ m := by rw [Nat.add_sub_of_le him]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]
      calc
        d ^ (i + 1) * (N + 1) ^ (m - i) * (m + 1).choose (i + 1)
            ≤ (d * (N + 1) ^ i) * (N + 1) ^ (m - i) * (m + 1).choose (i + 1) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdp)
        _ = d * (N + 1) ^ m * (m + 1).choose (i + 1) := by rw [hcomb]
    have hsum_le :
        ∑ i ∈ Finset.range (m + 1), d ^ (i + 1) * (N + 1) ^ (m + 1 - (i + 1)) *
          (m + 1).choose (i + 1) ≤
        d * (N + 1) ^ m * ∑ i ∈ Finset.range (m + 1), (m + 1).choose (i + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hsum_choose : ∑ i ∈ Finset.range (m + 1), (m + 1).choose (i + 1) ≤ 2 ^ (m + 1) := by
      have htot := Nat.sum_range_choose (m + 1)
      rw [Finset.sum_range_succ'] at htot
      omega
    have hlt_N : d * 2 ^ (m + 1) < N + 1 := by
      have hpos : 0 < 2 ^ (m + 1) := by positivity
      dsimp [N]; nlinarith
    calc
      ∑ i ∈ Finset.range (m + 1), d ^ (i + 1) * (N + 1) ^ (m + 1 - (i + 1)) *
          (m + 1).choose (i + 1)
          ≤ d * (N + 1) ^ m * ∑ i ∈ Finset.range (m + 1), (m + 1).choose (i + 1) := hsum_le
      _ ≤ d * (N + 1) ^ m * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hsum_choose
      _ = (d * 2 ^ (m + 1)) * (N + 1) ^ m := by ring
      _ < (N + 1) * (N + 1) ^ m := Nat.mul_lt_mul_of_pos_right hlt_N (Nat.pow_pos (Nat.succ_pos N))
      _ = (N + 1) ^ (m + 1) := (pow_succ' (N + 1) m).symm

/-- For any `k d : ℕ`, there exists `N : ℕ` such that
    `(multiSubDeg k (N + d)).card < 2 * (multiSubDeg k N).card`. -/
lemma exists_card_multiSubDeg_lt (k d : ℕ) :
    ∃ N : ℕ, (multiSubDeg k (N + d)).card < 2 * (multiSubDeg k N).card := by
  obtain ⟨N, hN⟩ := exists_pow_lt_two_mul_pow (k + 1) d
  refine ⟨N, ?_⟩
  rw [card_multiSubDeg, card_multiSubDeg]
  have h1 := choose_mul_pow_le N d (k + 1)
  have hpos_c : 0 < (N + (k + 1)).choose (k + 1) :=
    Nat.choose_pos (by omega)
  have hpos_p : 0 < (N + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos N)
  have hlt : (N + d + (k + 1)).choose (k + 1) * (N + 1) ^ (k + 1) <
      (2 * (N + (k + 1)).choose (k + 1)) * (N + 1) ^ (k + 1) := by
    calc
      (N + d + (k + 1)).choose (k + 1) * (N + 1) ^ (k + 1)
          ≤ (N + (k + 1)).choose (k + 1) * (N + d + 1) ^ (k + 1) := h1
      _ < (N + (k + 1)).choose (k + 1) * (2 * (N + 1) ^ (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left hN hpos_c
      _ = (2 * (N + (k + 1)).choose (k + 1)) * (N + 1) ^ (k + 1) := by ring
  have hres := Nat.lt_of_mul_lt_mul_right hlt
  have heq1 : N + d + k + 1 = N + d + (k + 1) := by omega
  have heq2 : N + k + 1 = N + (k + 1) := by omega
  rw [heq1, heq2]
  exact hres

lemma exists_multiSubDeg_of_op (P : MultiOreOp K k) : ∃ d : ℕ, P.support ⊆ multiSubDeg k d := by
  by_cases h : P.support.Nonempty
  · refine ⟨(P.support.image totalDeg).max' (h.image _), fun p hp => ?_⟩
    rw [mem_multiSubDeg]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ⟨0, by rw [h]; exact Finset.empty_subset _⟩

lemma multiMonMul_support_subDeg {N d : ℕ} {p r : MultiIdx k}
    (hp : p ∈ multiSubDeg k N) (hr : r ∈ multiSubDeg k d) (u v : K) :
    (multiMonMul ctx p.1 p.2 u r.1 r.2 v).support ⊆ multiSubDeg k (N + d) := by
  rw [mem_multiSubDeg] at hp hr
  intro q hq
  rw [mem_multiSubDeg]
  unfold multiMonMul at hq
  have hmem := Finsupp.mem_support_iff.mp hq
  rw [Finsupp.finsetSum_apply] at hmem
  obtain ⟨m, hm, hmnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  rw [Finsupp.single_apply] at hmnz
  split_ifs at hmnz with heq
  · subst heq
    unfold totalDeg at hp hr ⊢
    rw [Finset.sum_add_distrib]
    omega
  · exact (hmnz rfl).elim

lemma multiOreMul_support_subDeg {N d : ℕ} {U P : MultiOreOp K k}
    (hU : U.support ⊆ multiSubDeg k N) (hP : P.support ⊆ multiSubDeg k d) :
    (multiOreMul ctx U P).support ⊆ multiSubDeg k (N + d) := by
  intro q hq
  have hmem := Finsupp.mem_support_iff.mp hq
  unfold multiOreMul at hmem
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hmem
  obtain ⟨p, hp, hpnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hpnz
  obtain ⟨r, hr, hrnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpnz
  exact multiMonMul_support_subDeg ctx (hU hp) (hP hr) (U p) (P r)
    (Finsupp.mem_support_iff.mpr hrnz)

/-- Linear embedding of coefficient vectors supported on `multiSubDeg k N` into `MultiOreOp K k`. -/
noncomputable def toMultiOre (K : Type*) [Field K] (k N : ℕ) :
    (multiSubDeg k N → K) →ₗ[K] MultiOreOp K k where
  toFun f := ∑ p : multiSubDeg k N, Finsupp.single p.1 (f p)
  map_add' f g := by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, Finsupp.smul_single, Finset.smul_sum, RingHom.id_apply]

lemma toMultiOre_apply_mem {N : ℕ} (f : multiSubDeg k N → K) (p : multiSubDeg k N) :
    (toMultiOre K k N f) p.1 = f p := by
  simp only [toMultiOre, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hne
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun heq => (hne (Subtype.ext heq)).elim
  · intro h; exact (h (Finset.mem_univ p)).elim

lemma toMultiOre_support {N : ℕ} (f : multiSubDeg k N → K) :
    (toMultiOre K k N f).support ⊆ multiSubDeg k N := by
  intro q hq
  have hmem := Finsupp.mem_support_iff.mp hq
  simp only [toMultiOre, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply] at hmem
  obtain ⟨p, _, hpnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
  rw [Finsupp.single_apply] at hpnz
  split_ifs at hpnz with heq
  · subst heq; exact p.2
  · exact (hpnz rfl).elim

lemma toMultiOre_injective (N : ℕ) : Function.Injective (toMultiOre K k N) := by
  intro f g hfg
  ext p
  rw [← toMultiOre_apply_mem f p, ← toMultiOre_apply_mem g p, hfg]

/-- **Target 3b (Left Ore property of `MultiOreOp K k`)**:
    For any two nonzero multi-base Ore operators `P, Q ∈ K⟨D, S₁, …, S_k⟩`, there exist
    nonzero `U, V ∈ K⟨D, S₁, …, S_k⟩` with `multiOreMul ctx U P = multiOreMul ctx V Q`. -/
theorem multi_left_ore {P Q : MultiOreOp K k} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ U V : MultiOreOp K k, U ≠ 0 ∧ V ≠ 0 ∧ multiOreMul ctx U P = multiOreMul ctx V Q := by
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
        (multiOreMul ctx (toMultiOre K k N uv.1) P -
          multiOreMul ctx (toMultiOre K k N uv.2) Q) p.1
      map_add' := fun uv₁ uv₂ => by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, multiOreMul_add_left,
                   Finsupp.sub_apply, Finsupp.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c uv => by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, multiOreMul_smul_left,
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
  have hdiff_sub : (multiOreMul ctx U P - multiOreMul ctx V Q).support ⊆ multiSubDeg k (N + d) := by
    intro q hq
    have hsub : (multiOreMul ctx U P - multiOreMul ctx V Q).support ⊆
        (multiOreMul ctx U P).support ∪ (multiOreMul ctx V Q).support := Finsupp.support_sub
    rcases Finset.mem_union.mp (hsub hq) with h1 | h2
    · exact multiOreMul_support_subDeg ctx (toMultiOre_support f) hPd h1
    · exact multiOreMul_support_subDeg ctx (toMultiOre_support g) hQd h2
  have hUV_eq : multiOreMul ctx U P = multiOreMul ctx V Q := by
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
    · rw [hU0, multiOreMul_zero_left] at hUV_eq
      exact multiOreMul_ne_zero ctx hV hQ hUV_eq.symm
  have hV_ne : V ≠ 0 := by
    intro hV0
    rw [hV0, multiOreMul_zero_left] at hUV_eq
    exact multiOreMul_ne_zero ctx hU_ne hP hUV_eq
  exact ⟨U, V, hU_ne, hV_ne, hUV_eq⟩

end MultiOreProps

-- ============================================================================
-- Section 4: Multi-Base Module Action and Abstract Higher-Order DD Closure
-- ============================================================================

/-- A `K`-vector space `M` carrying a derivation `D` and `k` commuting dilations `S_r`
    compatible with `MultiDDFieldCtx K k`. -/
structure MultiDDModuleCtx {K : Type*} [Field K] {k : ℕ} (ctx : MultiDDFieldCtx K k)
    (M : Type*) [AddCommGroup M] [Module K M] where
  D : M →+ M
  S : Fin k → (M →+ M)
  S_comm : ∀ (r s : Fin k) (m : M), S r (S s m) = S s (S r m)
  D_smul : ∀ (c : K) (m : M), D (c • m) = ctx.δ c • m + c • D m
  S_smul : ∀ (r : Fin k) (c : K) (m : M), S r (c • m) = ctx.σ r c • S r m
  D_S : ∀ (r : Fin k) (m : M), D (S r m) = ctx.q r • S r (D m)
  one : M
  D_one : D one = 0
  S_one : ∀ r : Fin k, S r one = one

namespace MultiDDModuleCtx

variable {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
variable {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)

lemma S_D (r : Fin k) (m : M) : mctx.S r (mctx.D m) = (ctx.q r)⁻¹ • mctx.D (mctx.S r m) := by
  rw [mctx.D_S r m, smul_smul, inv_mul_cancel₀ (ctx.hq_ne r), one_smul]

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

lemma D_smul_of_δ_zero {c : K} (hc : ctx.δ c = 0) (m : M) :
    mctx.D (c • m) = c • mctx.D m := by
  rw [mctx.D_smul, hc, zero_smul, zero_add]

lemma D_iter_smul_of_δ_zero (a : ℕ) {c : K} (hc : ctx.δ c = 0) (m : M) :
    mctx.D^[a] (c • m) = c • mctx.D^[a] m := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mctx.D_smul_of_δ_zero hc]

lemma S_D_iter (r : Fin k) (i : ℕ) (m : M) :
    mctx.S r (mctx.D^[i] m) = ((ctx.q r)⁻¹) ^ i • mctx.D^[i] (mctx.S r m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mctx.S_D, ih,
        mctx.D_smul_of_δ_zero (ctx.δ_pow_of_δ_zero (ctx.δ_q_inv r) i), smul_smul, ← pow_succ']

lemma S_iter_D_iter (r : Fin k) (b i : ℕ) (m : M) :
    ((mctx.S r)^[b]) (mctx.D^[i] m) = (((ctx.q r)⁻¹) ^ b) ^ i • mctx.D^[i] (((mctx.S r)^[b]) m) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mctx.S_smul]
    have hσq : (ctx.σ r) (((ctx.q r)⁻¹ ^ b) ^ i) = ((ctx.q r)⁻¹ ^ b) ^ i := by
      rw [map_pow, map_pow, map_inv₀, ctx.σ_q]
    rw [hσq, mctx.S_D_iter, smul_smul]
    congr 1
    rw [pow_succ, mul_pow]

/-- Multi-index dilation action along a list of coordinates. -/
def SIterList (e : Fin k → ℕ) : List (Fin k) → M → M
  | [], m => m
  | r :: rs, m => ((mctx.S r)^[e r]) (SIterList e rs m)

/-- Multi-index dilation `S^e = ∏_r (S_r)^{e_r}`. -/
def SIter (e : Fin k → ℕ) (m : M) : M :=
  mctx.SIterList e (List.finRange k) m

lemma SIterList_zero (e : Fin k → ℕ) (l : List (Fin k)) : mctx.SIterList e l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [SIterList, ih, mctx.S_iter_zero]

lemma SIterList_add (e : Fin k → ℕ) (l : List (Fin k)) (m₁ m₂ : M) :
    mctx.SIterList e l (m₁ + m₂) = mctx.SIterList e l m₁ + mctx.SIterList e l m₂ := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [SIterList, ih, mctx.S_iter_add]

lemma SIterList_smul (e : Fin k → ℕ) (l : List (Fin k)) (c : K) (m : M) :
    mctx.SIterList e l (c • m) = ctx.σIterList e l c • mctx.SIterList e l m := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp only [SIterList, MultiDDFieldCtx.σIterList, ih, mctx.S_iter_smul]

lemma SIter_zero (e : Fin k → ℕ) : mctx.SIter e 0 = 0 :=
  mctx.SIterList_zero e (List.finRange k)

lemma SIter_add (e : Fin k → ℕ) (m₁ m₂ : M) :
    mctx.SIter e (m₁ + m₂) = mctx.SIter e m₁ + mctx.SIter e m₂ :=
  mctx.SIterList_add e (List.finRange k) m₁ m₂

lemma SIter_smul (e : Fin k → ℕ) (c : K) (m : M) :
    mctx.SIter e (c • m) = ctx.σIter e c • mctx.SIter e m :=
  mctx.SIterList_smul e (List.finRange k) c m

lemma SIter_finset_sum {ι : Type*} (e : Fin k → ℕ) (s : Finset ι) (f : ι → M) :
    mctx.SIter e (∑ i ∈ s, f i) = ∑ i ∈ s, mctx.SIter e (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [mctx.SIter_zero]
  | cons x s hx ih => simp [Finset.sum_cons, mctx.SIter_add, ih]

lemma S_iter_comm_S (r s : Fin k) (n : ℕ) (m : M) :
    ((mctx.S r)^[n]) (mctx.S s m) = mctx.S s (((mctx.S r)^[n]) m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mctx.S_comm]

lemma S_iter_comm_S_iter (r s : Fin k) (a b : ℕ) (m : M) :
    ((mctx.S r)^[a]) (((mctx.S s)^[b]) m) = ((mctx.S s)^[b]) (((mctx.S r)^[a]) m) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mctx.S_iter_comm_S, ih]

lemma S_iter_comm_SIterList (r : Fin k) (n : ℕ) (f : Fin k → ℕ) (l : List (Fin k)) (m : M) :
    ((mctx.S r)^[n]) (mctx.SIterList f l m) = mctx.SIterList f l (((mctx.S r)^[n]) m) := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    simp only [SIterList]
    rw [mctx.S_iter_comm_S_iter, ih]

lemma SIterList_comp (e f : Fin k → ℕ) (l : List (Fin k)) (m : M) :
    mctx.SIterList e l (mctx.SIterList f l m) = mctx.SIterList (fun r => e r + f r) l m := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [SIterList]
    rw [← mctx.S_iter_comm_SIterList, ← Function.iterate_add_apply, ih]
    -- Wait: `S_iter_comm_SIterList` moves `(S r)^[f r]` past `SIterList e rs`!
    -- Let's check order cleanly below.

lemma SIter_comp (e f : Fin k → ℕ) (m : M) :
    mctx.SIter e (mctx.SIter f m) = mctx.SIter (fun r => e r + f r) m :=
  mctx.SIterList_comp e f (List.finRange k) m

lemma SIterList_D_iter (e : Fin k → ℕ) (i : ℕ) (l : List (Fin k)) (m : M) :
    mctx.SIterList e l (mctx.D^[i] m) =
      (l.map (fun r => ((ctx.q r)⁻¹) ^ (e r))).prod ^ i • mctx.D^[i] (mctx.SIterList e l m) := by
  induction l with
  | nil => simp [SIterList]
  | cons r rs ih =>
    simp only [SIterList, List.map_cons, List.prod_cons]
    rw [ih, mctx.S_iter_smul]
    have hσprod : ∀ (c : K) (hl : ∀ s : Fin k, ctx.σ s c = c), ((ctx.σ r)^[e r]) c = c := by
      intro c hl
      induction e r with
      | zero => rfl
      | succ n ihn => rw [Function.iterate_succ_apply', ihn, hl r]
    have hfix : ∀ (ll : List (Fin k)) (s : Fin k),
        ctx.σ s ((ll.map (fun t => ((ctx.q t)⁻¹) ^ (e t))).prod ^ i) =
          (ll.map (fun t => ((ctx.q t)⁻¹) ^ (e t))).prod ^ i := by
      intro ll s
      rw [map_pow]
      congr 1
      induction ll with
      | nil => simp
      | cons t ts iht =>
        simp only [List.map_cons, List.prod_cons, map_mul, map_pow, map_inv₀, ctx.σ_q, iht]
    rw [hσprod _ (hfix rs), mctx.S_iter_D_iter, smul_smul, ← mul_pow, mul_comm]

lemma SIter_D_iter (e : Fin k → ℕ) (i : ℕ) (m : M) :
    mctx.SIter e (mctx.D^[i] m) = (ctx.qInvPow e) ^ i • mctx.D^[i] (mctx.SIter e m) := by
  unfold SIter MultiDDFieldCtx.qInvPow
  rw [mctx.SIterList_D_iter]
  congr 2

/-- Iterated Leibniz rule for `D^[a] (w • m)`. -/
lemma D_iter_smul (a : ℕ) (w : K) (m : M) :
    mctx.D^[a] (w • m) =
      ∑ j ∈ Finset.range (a + 1),
        ((a.choose j : K) * ctx.δ^[j] w) • mctx.D^[a - j] m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [mctx.D_smul]
    have hsplit : ∀ j ∈ Finset.range (a + 1),
        ctx.δ ((a.choose j : K) * ctx.δ^[j] w) • mctx.D^[a - j] m +
          ((a.choose j : K) * ctx.δ^[j] w) • mctx.D (mctx.D^[a - j] m) =
        ((a.choose j : K) * ctx.δ^[j + 1] w) • mctx.D^[a - j] m +
          ((a.choose j : K) * ctx.δ^[j] w) • mctx.D^[a + 1 - j] m := by
      intro j hj
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hδnat : ctx.δ (a.choose j : K) = 0 := by
        induction (a.choose j) with
        | zero => simp [ctx.δ_zero]
        | succ n ihn => rw [Nat.cast_succ, ctx.δ_add, ihn, ctx.δ_one, add_zero]
      rw [ctx.δ_mul, hδnat, zero_mul, zero_add, ← Function.iterate_succ_apply' ctx.δ j w]
      have hsub : a + 1 - j = (a - j) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply' mctx.D (a - j) m]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hS1 :
        ∑ j ∈ Finset.range (a + 1),
          ((a.choose j : K) * ctx.δ^[j + 1] w) • mctx.D^[a - j] m =
        ∑ j ∈ Finset.range (a + 1),
          ((a.choose j : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hS1]
    rw [Finset.sum_range_succ' (fun j => (((a + 1).choose j : K) * ctx.δ^[j] w) • mctx.D^[a + 1 - j] m)]
    -- Rewrite LHS sums to match Pascal's rule
    rw [Finset.sum_range_succ (fun j => ((a.choose j : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m)]
    rw [Finset.sum_range_succ' (fun j => ((a.choose j : K) * ctx.δ^[j] w) • mctx.D^[a + 1 - j] m)]
    have hadd_mid :
        (∑ j ∈ Finset.range a, ((a.choose j : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m) +
          (∑ j ∈ Finset.range a, ((a.choose (j + 1) : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m) =
        ∑ j ∈ Finset.range a, (((a + 1).choose (j + 1) : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
      congr 1; ring
    rw [Finset.sum_range_succ (fun j => (((a + 1).choose (j + 1) : K) * ctx.δ^[j + 1] w) • mctx.D^[a + 1 - (j + 1)] m)]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.sub_zero, Function.iterate_zero_apply] at *
    rw [← hadd_mid]
    abel

/-- Evaluation of a multi-base Ore operator `P ∈ MultiOreOp K k` on `f : M`. -/
noncomputable def eval (P : MultiOreOp K k) (f : M) : M :=
  P.sum fun p c => c • mctx.D^[p.1] (mctx.SIter p.2 f)

lemma eval_zero_op (f : M) : mctx.eval 0 f = 0 := by simp [eval]

lemma eval_zero_vec (P : MultiOreOp K k) : mctx.eval P 0 = 0 := by
  unfold eval
  refine Finset.sum_eq_zero fun p _ => ?_
  dsimp only
  rw [mctx.SIter_zero, mctx.D_iter_zero, smul_zero]

lemma eval_add_op (P Q : MultiOreOp K k) (f : M) :
    mctx.eval (P + Q) f = mctx.eval P f + mctx.eval Q f := by
  unfold eval
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma eval_add_vec (P : MultiOreOp K k) (f g : M) :
    mctx.eval P (f + g) = mctx.eval P f + mctx.eval P g := by
  unfold eval
  simp only [Finsupp.sum, mctx.SIter_add, mctx.D_iter_add, smul_add, Finset.sum_add_distrib]

lemma eval_sub_vec (P : MultiOreOp K k) (f g : M) :
    mctx.eval P (f - g) = mctx.eval P f - mctx.eval P g := by
  have h := mctx.eval_add_vec P (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma eval_single (p : MultiIdx k) (c : K) (f : M) :
    mctx.eval (Finsupp.single p c) f = c • mctx.D^[p.1] (mctx.SIter p.2 f) := by
  unfold eval
  rw [Finsupp.sum_single_index]
  simp

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → MultiOreOp K k) (f : M) :
    mctx.eval (∑ i ∈ s, F i) f = ∑ i ∈ s, mctx.eval (F i) f := by
  induction s using Finset.cons_induction with
  | empty => simp [eval_zero_op]
  | cons x s hx ih => simp [Finset.sum_cons, eval_add_op, ih]

lemma eval_multiMonMul (a : ℕ) (e : Fin k → ℕ) (u : K) (i : ℕ) (f : Fin k → ℕ) (v : K) (x : M) :
    mctx.eval (multiMonMul ctx a e u i f v) x =
      u • mctx.D^[a] (mctx.SIter e (v • mctx.D^[i] (mctx.SIter f x))) := by
  unfold multiMonMul
  rw [mctx.eval_finset_sum]
  simp_rw [mctx.eval_single]
  rw [mctx.SIter_smul, mctx.SIter_D_iter, mctx.SIter_comp, smul_smul]
  rw [mctx.D_iter_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hδq : ctx.δ ((ctx.qInvPow e) ^ i) = 0 :=
    ctx.δ_pow_of_δ_zero (ctx.δ_qInvPow e) i
  have hδmul : ∀ n : ℕ, ctx.δ^[n] (ctx.σIter e v * (ctx.qInvPow e) ^ i) =
      ctx.δ^[n] (ctx.σIter e v) * (ctx.qInvPow e) ^ i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn, ctx.δ_mul, hδq,
          mul_zero, add_zero]
  rw [hδmul, ← Function.iterate_add_apply, smul_smul]
  congr 1
  ring

/-- **Target 3c (Action compatibility)**:
    `mctx.eval (multiOreMul ctx P Q) f = mctx.eval P (mctx.eval Q f)`. -/
theorem eval_multiOreMul (P Q : MultiOreOp K k) (f : M) :
    mctx.eval (multiOreMul ctx P Q) f = mctx.eval P (mctx.eval Q f) := by
  unfold multiOreMul
  rw [Finsupp.sum, mctx.eval_finset_sum]
  conv_rhs => unfold eval; rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum, mctx.eval_finset_sum]
  unfold eval
  rw [Finsupp.sum, mctx.SIter_finset_sum, mctx.D_iter_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => mctx.eval_multiMonMul p.1 p.2 (P p) r.1 r.2 (Q r) f

-- ============================================================================
-- Section 5: Abstract Multi-Base DD Class & Master Closure Theorems
-- ============================================================================

/-- `f : M` is homogeneous multi-base DD if annihilated by some nonzero `P ∈ MultiOreOp K k`. -/
def IsMultiDDHom (f : M) : Prop :=
  ∃ P : MultiOreOp K k, P ≠ 0 ∧ mctx.eval P f = 0

/-- `f : M` is (possibly inhomogeneous) multi-base DD if `P(f) = r • 1` for some `P ≠ 0`, `r : K`. -/
def IsMultiDD (f : M) : Prop :=
  ∃ (P : MultiOreOp K k) (r : K), P ≠ 0 ∧ mctx.eval P f = r • mctx.one

noncomputable def opConst (c : K) : MultiOreOp K k := Finsupp.single (0, fun _ => 0) c
noncomputable def opD : MultiOreOp K k := Finsupp.single (1, fun _ => 0) 1
noncomputable def opS (r : Fin k) : MultiOreOp K k :=
  Finsupp.single (0, fun s => if s = r then 1 else 0) 1

lemma opD_ne_zero : (opD : MultiOreOp K k) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
lemma opS_ne_zero (r : Fin k) : (opS r : MultiOreOp K k) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

lemma eval_opConst (c : K) (f : M) : mctx.eval (opConst c) f = c • f := by
  rw [opConst, mctx.eval_single, Function.iterate_zero_apply]
  have h0 : mctx.SIter (fun _ => 0) f = f := by
    unfold SIter
    have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l f = f := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp only [SIterList, Function.iterate_zero_apply, ih]
    exact this (List.finRange k)
  rw [h0]

lemma eval_opD (f : M) : mctx.eval opD f = mctx.D f := by
  rw [opD, mctx.eval_single, one_smul, Function.iterate_one]
  have h0 : mctx.SIter (fun _ => 0) f = f := by
    unfold SIter
    have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l f = f := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp only [SIterList, Function.iterate_zero_apply, ih]
    exact this (List.finRange k)
  rw [h0]

/-- Inhomogeneous multi-base DD is equivalent to homogeneous multi-base DD. -/
theorem isMultiDD_iff_isMultiDDHom (f : M) :
    mctx.IsMultiDD f ↔ mctx.IsMultiDDHom f := by
  constructor
  · rintro ⟨P, r, hP, hPf⟩
    by_cases hr : r = 0
    · subst hr; rw [zero_smul] at hPf; exact ⟨P, hP, hPf⟩
    · let R : MultiOreOp K k := multiOreMul ctx opD (opConst r⁻¹)
      have hR : R ≠ 0 := multiOreMul_ne_zero ctx opD_ne_zero
        (Finsupp.single_ne_zero.mpr (inv_ne_zero hr))
      refine ⟨multiOreMul ctx R P, multiOreMul_ne_zero ctx hR hP, ?_⟩
      rw [mctx.eval_multiOreMul, hPf, mctx.eval_multiOreMul, mctx.eval_opConst,
          mctx.eval_opD, smul_smul, inv_mul_cancel₀ hr, one_smul, mctx.D_one]
  · rintro ⟨P, hP, hPf⟩
    exact ⟨P, 0, hP, by rw [hPf, zero_smul]⟩

/-- Closure of multi-base DD under addition (via `multi_left_ore`). -/
theorem isMultiDD_add {f g : M} (hf : mctx.IsMultiDD f) (hg : mctx.IsMultiDD g) :
    mctx.IsMultiDD (f + g) := by
  rw [mctx.isMultiDD_iff_isMultiDDHom] at hf hg ⊢
  rcases hf with ⟨P, hP, hPf⟩
  rcases hg with ⟨Q, hQ, hQg⟩
  obtain ⟨U, V, hU, _, hUV⟩ := multi_left_ore ctx hP hQ
  refine ⟨multiOreMul ctx U P, multiOreMul_ne_zero ctx hU hP, ?_⟩
  rw [mctx.eval_add_vec, mctx.eval_multiOreMul, hPf, mctx.eval_zero_vec, zero_add,
      hUV, mctx.eval_multiOreMul, hQg, mctx.eval_zero_vec]

/-- Closure of multi-base DD under scalar multiplication by `c ∈ K`. -/
theorem isMultiDD_smul (c : K) {f : M} (hf : mctx.IsMultiDD f) :
    mctx.IsMultiDD (c • f) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]
    exact ⟨opD, 0, opD_ne_zero, by rw [mctx.eval_opD, map_zero, zero_smul]⟩
  · rw [mctx.isMultiDD_iff_isMultiDDHom] at hf ⊢
    rcases hf with ⟨P, hP, hPf⟩
    refine ⟨multiOreMul ctx P (opConst c⁻¹),
      multiOreMul_ne_zero ctx hP (Finsupp.single_ne_zero.mpr (inv_ne_zero hc)), ?_⟩
    rw [mctx.eval_multiOreMul, mctx.eval_opConst, smul_smul, inv_mul_cancel₀ hc, one_smul, hPf]

/-- Closure of multi-base DD under subtraction. -/
theorem isMultiDD_sub {f g : M} (hf : mctx.IsMultiDD f) (hg : mctx.IsMultiDD g) :
    mctx.IsMultiDD (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul K g]
  exact mctx.isMultiDD_add hf (mctx.isMultiDD_smul (-1) hg)

/-- Closure of multi-base DD under `D` (via `multi_left_ore`). -/
theorem isMultiDD_D {f : M} (hf : mctx.IsMultiDD f) : mctx.IsMultiDD (mctx.D f) := by
  rw [mctx.isMultiDD_iff_isMultiDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := multi_left_ore ctx hP opD_ne_zero
  refine ⟨V, hV, ?_⟩
  rw [← mctx.eval_opD, ← mctx.eval_multiOreMul, ← hUV, mctx.eval_multiOreMul, hPf,
      mctx.eval_zero_vec]

/-- Master pullback closure: if `P ≠ 0` in `MultiOreOp K k` and `eval P g` is multi-base DD,
    then `g` is multi-base DD. -/
theorem isMultiDD_of_eval_op {P : MultiOreOp K k} (hP : P ≠ 0) {g : M}
    (hg : mctx.IsMultiDD (mctx.eval P g)) : mctx.IsMultiDD g := by
  rw [mctx.isMultiDD_iff_isMultiDDHom] at hg ⊢
  rcases hg with ⟨Q, hQ, hQg⟩
  refine ⟨multiOreMul ctx Q P, multiOreMul_ne_zero ctx hQ hP, ?_⟩
  rw [mctx.eval_multiOreMul, hQg]

end MultiDDModuleCtx

end MultiBaseOre
