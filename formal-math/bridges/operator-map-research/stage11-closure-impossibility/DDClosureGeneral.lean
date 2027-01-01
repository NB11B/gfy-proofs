import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Stage 11, Part 1: General Higher-Order Differential-Dilation (DD) Closure

We formalize general higher-order closure for the differential-dilation class `DD_q(K)`
consisting of series `f` annihilated by a nontrivial operator `P ∈ K⟨D, S_q⟩` (equivalently
satisfying a nontrivial inhomogeneous equation `P(f) = B` with `B ∈ K`).

## Architecture
1. **Abstract Ore Algebra `OreOp K`** over a differential-dilation field `(K, δ, σ, q)`:
   - Normal-form representation `(ℕ × ℕ) →₀ K` (`∑ c_{i,j} D^i S_q^j`).
   - Explicit skew multiplication `oreMul`, proved to have no zero divisors (`oreMul_ne_zero`)
     and to respect total degree (`oreMul_support_subDeg`).
   - **Left Ore Property (`left_ore`):** For any nonzero `P, Q : OreOp K`, there exist nonzero
     `U, V : OreOp K` with `oreMul U P = oreMul V Q`, proved by finite-dimensional `finrank`
     counting on the total-degree filtration.
2. **Action on a `(D, S_q)`-Module `M` and Higher-Order Closure:**
   - `eval_oreMul : eval (oreMul P Q) f = eval P (eval Q f)`.
   - Equivalence of inhomogeneous and homogeneous `DD_q(K)` (`isDD_iff_isDDHom`).
   - Closure of `DD_q(K)` under addition (`isDD_add`), scalar multiplication by `K` (`isDD_smul`),
     derivative `D` (`isDD_D`), integration `J` (`isDD_of_D`), shift `S_q` (`isDD_S_q`),
     general scaling `S_c` (`isDD_of_comm_scaling`), Hadamard integral `H`,
     Jackson `q`-integral `J_q` (`isDD_of_sub_S`), and fixed points under `M_x, J, J^2`.
-/

namespace Stage11DDClosure

open scoped BigOperators Classical

-- ============================================================================
-- Section 1: Abstract Differential-Dilation Field & Ore Algebra
-- ============================================================================

/-- A differential-dilation field context `(K, δ, σ, q)`:
    `δ` is a derivation on `K`, `σ` is a ring endomorphism of `K` (automatically injective
    since `K` is a field), and `q ∈ K` is a nonzero `(δ, σ)`-constant. -/
structure DDFieldCtx (K : Type*) [Field K] where
  δ : K → K
  δ_add : ∀ a b, δ (a + b) = δ a + δ b
  δ_mul : ∀ a b, δ (a * b) = δ a * b + a * δ b
  σ : K →+* K
  q : K
  q_ne_zero : q ≠ 0
  δ_q : δ q = 0
  σ_q : σ q = q

namespace DDFieldCtx

variable {K : Type*} [Field K] (ctx : DDFieldCtx K)

lemma δ_zero : ctx.δ 0 = 0 := by
  have h := ctx.δ_add 0 0
  simp at h
  exact h

lemma δ_one : ctx.δ 1 = 0 := by
  have h := ctx.δ_mul 1 1
  simp at h
  exact h

lemma δ_neg (a : K) : ctx.δ (-a) = -ctx.δ a := by
  have h := ctx.δ_add a (-a)
  rw [add_neg_cancel, ctx.δ_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma δ_sub (a b : K) : ctx.δ (a - b) = ctx.δ a - ctx.δ b := by
  rw [sub_eq_add_neg, ctx.δ_add, ctx.δ_neg, sub_eq_add_neg]

lemma δ_natCast (n : ℕ) : ctx.δ (n : K) = 0 := by
  induction n with
  | zero => simp [ctx.δ_zero]
  | succ n ih => simp [Nat.cast_succ, ctx.δ_add, ih, ctx.δ_one]

lemma δ_inv (a : K) (ha : a ≠ 0) : ctx.δ (a⁻¹) = -(ctx.δ a) / (a * a) := by
  have h := ctx.δ_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, ctx.δ_one] at h
  have h2 : a * ctx.δ a⁻¹ = -(ctx.δ a * a⁻¹) := eq_neg_of_add_eq_zero_right h.symm
  field_simp [ha] at h2 ⊢
  linear_combination h2

lemma δ_q_inv : ctx.δ (ctx.q⁻¹) = 0 := by
  rw [ctx.δ_inv ctx.q ctx.q_ne_zero, ctx.δ_q]
  simp

lemma σ_q_inv : ctx.σ (ctx.q⁻¹) = ctx.q⁻¹ := by
  rw [map_inv₀, ctx.σ_q]

lemma δ_pow_of_δ_zero {a : K} (ha : ctx.δ a = 0) (n : ℕ) : ctx.δ (a ^ n) = 0 := by
  induction n with
  | zero => simp [ctx.δ_one]
  | succ n ih => simp [pow_succ, ctx.δ_mul, ih, ha]

lemma δ_q_inv_pow (n : ℕ) : ctx.δ (ctx.q⁻¹ ^ n) = 0 :=
  ctx.δ_pow_of_δ_zero ctx.δ_q_inv n

lemma δ_iter_zero (k : ℕ) : ctx.δ^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ctx.δ_zero]

lemma δ_iter_add (k : ℕ) (a b : K) : ctx.δ^[k] (a + b) = ctx.δ^[k] a + ctx.δ^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, ctx.δ_add]

lemma σ_iter_zero (b : ℕ) : (ctx.σ^[b]) 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma σ_iter_add (b : ℕ) (a c : K) : (ctx.σ^[b]) (a + c) = (ctx.σ^[b]) a + (ctx.σ^[b]) c := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_add]

lemma σ_iter_injective (b : ℕ) : Function.Injective (ctx.σ^[b]) := by
  induction b with
  | zero => exact Function.injective_id
  | succ b ih =>
    rw [Function.iterate_succ']
    exact ctx.σ.injective.comp ih

lemma σ_iter_ne_zero (b : ℕ) {v : K} (hv : v ≠ 0) : (ctx.σ^[b]) v ≠ 0 := by
  intro h
  apply hv
  apply ctx.σ_iter_injective b
  rw [h, ctx.σ_iter_zero b]

end DDFieldCtx

/-- An element of the skew operator algebra `K⟨D, S_q⟩` in normal form
    `∑_{(i,j)} c_{i,j} D^i S_q^j`. -/
abbrev OreOp (K : Type*) [Field K] := (ℕ × ℕ) →₀ K

/-- Monomial multiplication `(u D^a S_q^b) * (v D^i S_q^j)` in normal form:
    `∑_{k=0}^{a} C(a, k) q^{-bi} u δ^k(σ^b(v)) D^{a - k + i} S_q^{b + j}`. -/
noncomputable def monMul {K : Type*} [Field K] (ctx : DDFieldCtx K)
    (a b : ℕ) (u : K) (i j : ℕ) (v : K) : OreOp K :=
  ∑ k ∈ Finset.range (a + 1),
    Finsupp.single (a - k + i, b + j)
      ((a.choose k : K) * (ctx.q⁻¹) ^ (b * i) * u * (ctx.δ^[k] ((ctx.σ^[b]) v)))

/-- Bilinear skew multiplication on `OreOp K`. -/
noncomputable def oreMul {K : Type*} [Field K] (ctx : DDFieldCtx K)
    (P Q : OreOp K) : OreOp K :=
  P.sum fun p u => Q.sum fun r v => monMul ctx p.1 p.2 u r.1 r.2 v

section OreMulProps

variable {K : Type*} [Field K] (ctx : DDFieldCtx K)

lemma monMul_zero_left (a b i j : ℕ) (v : K) : monMul ctx a b 0 i j v = 0 := by
  simp [monMul]

lemma monMul_zero_right (a b i j : ℕ) (u : K) : monMul ctx a b u i j 0 = 0 := by
  simp [monMul, ctx.σ_iter_zero, ctx.δ_iter_zero]

lemma monMul_add_left (a b : ℕ) (u₁ u₂ : K) (i j : ℕ) (v : K) :
    monMul ctx a b (u₁ + u₂) i j v = monMul ctx a b u₁ i j v + monMul ctx a b u₂ i j v := by
  simp only [monMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.single_add]
  congr 1
  ring

lemma monMul_smul_left (c : K) (a b : ℕ) (u : K) (i j : ℕ) (v : K) :
    monMul ctx a b (c * u) i j v = c • monMul ctx a b u i j v := by
  simp only [monMul, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

lemma monMul_add_right (a b : ℕ) (u : K) (i j : ℕ) (v₁ v₂ : K) :
    monMul ctx a b u i j (v₁ + v₂) = monMul ctx a b u i j v₁ + monMul ctx a b u i j v₂ := by
  simp only [monMul, ctx.σ_iter_add, ctx.δ_iter_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.single_add]
  congr 1
  ring

lemma oreMul_zero_left (Q : OreOp K) : oreMul ctx 0 Q = 0 := by
  simp [oreMul]

lemma oreMul_zero_right (P : OreOp K) : oreMul ctx P 0 = 0 := by
  simp [oreMul]

lemma oreMul_add_left (P₁ P₂ Q : OreOp K) :
    oreMul ctx (P₁ + P₂) Q = oreMul ctx P₁ Q + oreMul ctx P₂ Q := by
  unfold oreMul
  rw [Finsupp.sum_add_index']
  · intro p; simp [monMul_zero_left]
  · intro p u₁ u₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => monMul_add_left ctx p.1 p.2 u₁ u₂ r.1 r.2 (Q r)

lemma oreMul_smul_left (c : K) (P Q : OreOp K) :
    oreMul ctx (c • P) Q = c • oreMul ctx P Q := by
  unfold oreMul
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => monMul_smul_left ctx c p.1 p.2 (P p) r.1 r.2 (Q r)

lemma oreMul_sub_left (P₁ P₂ Q : OreOp K) :
    oreMul ctx (P₁ - P₂) Q = oreMul ctx P₁ Q - oreMul ctx P₂ Q := by
  rw [sub_eq_add_neg, oreMul_add_left, ← neg_one_smul K P₂, oreMul_smul_left,
      neg_one_smul, ← sub_eq_add_neg]

lemma oreMul_single_left (p : ℕ × ℕ) (u : K) (Q : OreOp K) :
    oreMul ctx (Finsupp.single p u) Q = Q.sum fun r v => monMul ctx p.1 p.2 u r.1 r.2 v := by
  unfold oreMul
  rw [Finsupp.sum_single_index]
  simp [monMul_zero_left]

lemma oreMul_single_right (P : OreOp K) (r : ℕ × ℕ) (v : K) :
    oreMul ctx P (Finsupp.single r v) = P.sum fun p u => monMul ctx p.1 p.2 u r.1 r.2 v := by
  unfold oreMul
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_single_index]
  exact monMul_zero_right ctx p.1 p.2 r.1 r.2 (P p)

/-- Every nonempty finite subset of `ℕ × ℕ` has a unique maximum under total-degree + first-coord. -/
lemma exists_max_degKey {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) :
    ∃ p₀ ∈ S, ∀ p ∈ S,
      p.1 + p.2 ≤ p₀.1 + p₀.2 ∧ (p.1 + p.2 = p₀.1 + p₀.2 → p.1 ≤ p₀.1) := by
  let S' := S.image (fun p => p.1 + p.2)
  have hS' : S'.Nonempty := hS.image _
  let M := S'.max' hS'
  let T := S.filter (fun p => p.1 + p.2 = M)
  have hT : T.Nonempty := by
    have hM : M ∈ S' := Finset.max'_mem S' hS'
    rw [Finset.mem_image] at hM
    rcases hM with ⟨p, hp, hMp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hMp⟩⟩
  let A := (T.image Prod.fst).max' (hT.image _)
  have hA : A ∈ T.image Prod.fst := Finset.max'_mem _ _
  rw [Finset.mem_image] at hA
  rcases hA with ⟨p₀, hp₀T, hp₀A⟩
  have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀T).1
  have hp₀M : p₀.1 + p₀.2 = M := (Finset.mem_filter.mp hp₀T).2
  refine ⟨p₀, hp₀S, fun p hp => ⟨?_, ?_⟩⟩
  · rw [hp₀M]
    exact Finset.le_max' S' (p.1 + p.2) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · intro heq
    have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp, heq.trans hp₀M⟩
    rw [hp₀A]
    exact Finset.le_max' (T.image Prod.fst) p.1 (Finset.mem_image.mpr ⟨p, hpT, rfl⟩)

/-- **Domain property of `OreOp K`**: the skew product of two nonzero operators is nonzero. -/
theorem oreMul_ne_zero {P Q : OreOp K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    oreMul ctx P Q ≠ 0 := by
  have hPs : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  have hQs : Q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hQ
  obtain ⟨p₀, hp₀, hp₀_max⟩ := exists_max_degKey hPs
  obtain ⟨r₀, hr₀, hr₀_max⟩ := exists_max_degKey hQs
  let target : ℕ × ℕ := (p₀.1 + r₀.1, p₀.2 + r₀.2)
  intro hzero
  have hcoeff : (oreMul ctx P Q) target = 0 := by rw [hzero]; rfl
  unfold oreMul at hcoeff
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ P.support,
      ((Q.sum fun r v => monMul ctx p.1 p.2 (P p) r.1 r.2 v) target) =
      if p = p₀ then
        (ctx.q⁻¹) ^ (p₀.2 * r₀.1) * P p₀ * (ctx.σ^[p₀.2]) (Q r₀)
      else 0 := by
    intro p hp
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    have hterm : ∀ r ∈ Q.support,
        (monMul ctx p.1 p.2 (P p) r.1 r.2 (Q r)) target =
        if p = p₀ ∧ r = r₀ then
          (ctx.q⁻¹) ^ (p₀.2 * r₀.1) * P p₀ * (ctx.σ^[p₀.2]) (Q r₀)
        else 0 := by
      intro r hr
      unfold monMul
      rw [Finsupp.finsetSum_apply]
      have hdeg_p := hp₀_max p hp
      have hdeg_r := hr₀_max r hr
      by_cases hpr : p = p₀ ∧ r = r₀
      · rcases hpr with ⟨hp_eq, hr_eq⟩
        simp only [hp_eq, hr_eq, and_self, ite_true]
        subst hp_eq hr_eq
        rw [Finset.sum_eq_single 0]
        · simp [target]
        · intro k hk hk0
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
          intro heq
          have h1 : p.1 - k + r.1 = p.1 + r.1 := congrArg Prod.fst heq
          have hkle : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          omega
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
      · simp only [hpr, ite_false]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq
        have h1 : p.1 - k + r.1 = p₀.1 + r₀.1 := congrArg Prod.fst heq
        have h2 : p.2 + r.2 = p₀.2 + r₀.2 := congrArg Prod.snd heq
        have hkle : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk0 : k = 0 := by omega
        have hp_eq : p.1 + p.2 = p₀.1 + p₀.2 := by omega
        have hr_eq : r.1 + r.2 = r₀.1 + r₀.2 := by omega
        have hp1 : p.1 ≤ p₀.1 := hdeg_p.2 hp_eq
        have hr1 : r.1 ≤ r₀.1 := hdeg_r.2 hr_eq
        have hp1_eq : p.1 = p₀.1 := by omega
        have hr1_eq : r.1 = r₀.1 := by omega
        have hp2_eq : p.2 = p₀.2 := by omega
        have hr2_eq : r.2 = r₀.2 := by omega
        exact absurd ⟨Prod.ext hp1_eq hp2_eq, Prod.ext hr1_eq hr2_eq⟩ hpr
    rw [Finset.sum_congr rfl hterm]
    by_cases hp0 : p = p₀
    · subst hp0
      simp only [ite_true]; rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hrne; simp [hrne]
      · intro h; exact absurd hr₀ h
    · simp only [hp0, ite_false]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' P.support p₀,
      ite_eq_left_iff.mpr (fun h => absurd hp₀ h)] at hcoeff
  have h1 : (ctx.q⁻¹) ^ (p₀.2 * r₀.1) ≠ 0 := pow_ne_zero _ (inv_ne_zero ctx.q_ne_zero)
  have h2 : P p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
  have h3 : (ctx.σ^[p₀.2]) (Q r₀) ≠ 0 := ctx.σ_iter_ne_zero p₀.2 (Finsupp.mem_support_iff.mp hr₀)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hcoeff

-- ============================================================================
-- Total-degree filtration & Left Ore Property
-- ============================================================================

/-- The finite set of monomial indices `(i, j)` of total degree `i + j ≤ N`. -/
def subDeg (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 + p.2 ≤ N)

lemma mem_subDeg {N : ℕ} {p : ℕ × ℕ} : p ∈ subDeg N ↔ p.1 + p.2 ≤ N := by
  simp only [subDeg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

lemma card_subDeg (N : ℕ) : 2 * (subDeg N).card = (N + 1) * (N + 2) := by
  induction N with
  | zero =>
    have : subDeg 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp [mem_subDeg]
    rw [this]; simp
  | succ N ih =>
    have hsplit : subDeg (N + 1) =
        subDeg N ∪ (Finset.range (N + 2)).image (fun i => (i, N + 1 - i)) := by
      ext ⟨a, b⟩
      simp only [mem_subDeg, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hle : a + b ≤ N
        · exact Or.inl hle
        · right
          refine ⟨a, by omega, ?_⟩
          ext
          · simp
          · simp; omega
      · rintro (h | ⟨i, hi, heq⟩)
        · omega
        · cases heq; omega
    have hdisj : Disjoint (subDeg N)
        ((Finset.range (N + 2)).image (fun i => (i, N + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rw [mem_subDeg] at h1
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨i, hi, heq⟩
      rw [Finset.mem_range] at hi
      cases heq
      omega
    have hinj : Set.InjOn (fun i : ℕ => (i, N + 1 - i)) (Finset.range (N + 2)) := by
      intro i _ j _ h; exact congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
        Finset.card_range]
    linarith

lemma exists_subDeg_of_oreOp (P : OreOp K) : ∃ d : ℕ, P.support ⊆ subDeg d := by
  by_cases h : P.support.Nonempty
  · let d := (P.support.image (fun p => p.1 + p.2)).max' (h.image _)
    refine ⟨d, fun p hp => ?_⟩
    rw [mem_subDeg]
    exact Finset.le_max' _ (p.1 + p.2) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ⟨0, by rw [h]; exact Finset.empty_subset _⟩

lemma monMul_support_subDeg {N d : ℕ} {p r : ℕ × ℕ} (hp : p ∈ subDeg N) (hr : r ∈ subDeg d)
    (u v : K) : (monMul ctx p.1 p.2 u r.1 r.2 v).support ⊆ subDeg (N + d) := by
  intro q hq
  rw [mem_subDeg] at hp hr ⊢
  rw [Finsupp.mem_support_iff] at hq
  unfold monMul at hq
  rw [Finsupp.finsetSum_apply] at hq
  have hex : ∃ k ∈ Finset.range (p.1 + 1),
      (Finsupp.single (p.1 - k + r.1, p.2 + r.2)
        ((p.1.choose k : K) * (ctx.q⁻¹) ^ (p.2 * r.1) * u * (ctx.δ^[k] ((ctx.σ^[p.2]) v)))) q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (Finset.sum_eq_zero hall)
  rcases hex with ⟨k, hk, hne⟩
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with heq
  · subst heq
    have hkle : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp
    omega
  · exact absurd rfl hne

lemma oreMul_support_subDeg {N d : ℕ} {U P : OreOp K}
    (hU : U.support ⊆ subDeg N) (hP : P.support ⊆ subDeg d) :
    (oreMul ctx U P).support ⊆ subDeg (N + d) := by
  intro q hq
  rw [Finsupp.mem_support_iff] at hq
  unfold oreMul at hq
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hq
  have hex1 : ∃ p ∈ U.support, (P.sum fun r v => monMul ctx p.1 p.2 (U p) r.1 r.2 v) q ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (Finset.sum_eq_zero hall)
  rcases hex1 with ⟨p, hp, hq1⟩
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hq1
  have hex2 : ∃ r ∈ P.support, (monMul ctx p.1 p.2 (U p) r.1 r.2 (P r)) q ≠ 0 := by
    by_contra hall; push Not at hall; exact hq1 (Finset.sum_eq_zero hall)
  rcases hex2 with ⟨r, hr, hq2⟩
  exact monMul_support_subDeg ctx (hU hp) (hP hr) (U p) (P r) (Finsupp.mem_support_iff.mpr hq2)

/-- Linear embedding of functions on `subDeg N` into `OreOp K`. -/
noncomputable def toOre (K : Type*) [Field K] (N : ℕ) : (subDeg N → K) →ₗ[K] OreOp K where
  toFun f := ∑ p : subDeg N, Finsupp.single p.1 (f p)
  map_add' f g := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finsupp.single_add p.1 (f p) (g p)
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => (Finsupp.smul_single c p.1 (f p)).symm

lemma toOre_apply_mem {N : ℕ} (f : subDeg N → K) (p : subDeg N) :
    (toOre K N f) p.1 = f p := by
  simp only [toOre, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
    exact fun h => absurd (Subtype.ext h) hqp
  · intro h; exact absurd (Finset.mem_univ p) h

lemma toOre_support {N : ℕ} (f : subDeg N → K) : (toOre K N f).support ⊆ subDeg N := by
  intro q hq
  rw [Finsupp.mem_support_iff] at hq
  simp only [toOre, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply] at hq
  have hex : ∃ p : subDeg N, (Finsupp.single p.1 (f p)) q ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (Finset.sum_eq_zero (fun p _ => hall p))
  rcases hex with ⟨p, hp⟩
  rw [Finsupp.single_apply] at hp
  split_ifs at hp with heq
  · subst heq; exact p.2
  · exact absurd rfl hp

lemma toOre_injective (N : ℕ) : Function.Injective (toOre K N) := by
  intro f g h
  ext p
  have := congrArg (fun (O : OreOp K) => O p.1) h
  simpa [toOre_apply_mem] using this

/-- **Left Ore Property of `OreOp K`**:
    For any nonzero `P, Q : OreOp K`, there exist nonzero `U, V : OreOp K`
    such that `oreMul ctx U P = oreMul ctx V Q`. -/
theorem left_ore {P Q : OreOp K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ U V : OreOp K, U ≠ 0 ∧ V ≠ 0 ∧ oreMul ctx U P = oreMul ctx V Q := by
  obtain ⟨d₁, hd₁⟩ := exists_subDeg_of_oreOp P
  obtain ⟨d₂, hd₂⟩ := exists_subDeg_of_oreOp Q
  let d := max d₁ d₂
  have hPd : P.support ⊆ subDeg d := hd₁.trans fun p hp => by
    rw [mem_subDeg] at hp ⊢; exact hp.trans (le_max_left d₁ d₂)
  have hQd : Q.support ⊆ subDeg d := hd₂.trans fun p hp => by
    rw [mem_subDeg] at hp ⊢; exact hp.trans (le_max_right d₁ d₂)
  let N := 3 * d + 2
  let Φ : (subDeg N → K) × (subDeg N → K) →ₗ[K] (subDeg (N + d) → K) :=
    { toFun := fun uv p => (oreMul ctx (toOre K N uv.1) P - oreMul ctx (toOre K N uv.2) Q) p.1
      map_add' := fun uv₁ uv₂ => by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, oreMul_add_left,
                   Finsupp.sub_apply, Finsupp.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c uv => by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, oreMul_smul_left,
                   Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply,
                   RingHom.id_apply]
        ring }
  have hcard_lt : (subDeg (N + d)).card < 2 * (subDeg N).card := by
    have h1 := card_subDeg N
    have h2 := card_subDeg (N + d)
    have h3 : (N + d + 1) * (N + d + 2) < 2 * ((N + 1) * (N + 2)) := by
      dsimp [N]
      nlinarith
    omega
  have hfin_lt :
      Module.finrank K (subDeg (N + d) → K) <
      Module.finrank K ((subDeg N → K) × (subDeg N → K)) := by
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
  let U := toOre K N f
  let V := toOre K N g
  have hdiff_sub : (oreMul ctx U P - oreMul ctx V Q).support ⊆ subDeg (N + d) := by
    intro q hq
    have hsub : (oreMul ctx U P - oreMul ctx V Q).support ⊆
        (oreMul ctx U P).support ∪ (oreMul ctx V Q).support := Finsupp.support_sub
    rcases Finset.mem_union.mp (hsub hq) with h1 | h2
    · exact oreMul_support_subDeg ctx (toOre_support f) hPd h1
    · exact oreMul_support_subDeg ctx (toOre_support g) hQd h2
  have hUV_eq : oreMul ctx U P = oreMul ctx V Q := by
    rw [← sub_eq_zero]
    ext q
    by_cases hq : q ∈ subDeg (N + d)
    · exact congrFun hΦ0 ⟨q, hq⟩
    · by_contra hne
      exact hq (hdiff_sub (Finsupp.mem_support_iff.mpr hne))
  have hU_or_V : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hfg_ne
    ext p
    · exact congrFun (toOre_injective N (hboth.1.trans (map_zero _).symm)) p
    · exact congrFun (toOre_injective N (hboth.2.trans (map_zero _).symm)) p
  have hU_ne : U ≠ 0 := by
    intro hU0
    rcases hU_or_V with hU | hV
    · exact hU hU0
    · rw [hU0, oreMul_zero_left] at hUV_eq
      exact oreMul_ne_zero ctx hV hQ hUV_eq.symm
  have hV_ne : V ≠ 0 := by
    intro hV0
    rw [hV0, oreMul_zero_left] at hUV_eq
    exact oreMul_ne_zero ctx hU_ne hP hUV_eq
  exact ⟨U, V, hU_ne, hV_ne, hUV_eq⟩

end OreMulProps

-- ============================================================================
-- Section 2: Action on a (D, S_q)-Module and Abstract Higher-Order DD Closure
-- ============================================================================

/-- A `(D, S_q)`-module `M` over a differential-dilation field `(K, δ, σ, q)`,
    with a distinguished `D`-constant unit `one : M` representing `1 ∈ K`. -/
structure DDModuleCtx {K : Type*} [Field K] (ctx : DDFieldCtx K)
    (M : Type*) [AddCommGroup M] [Module K M] where
  D : M →+ M
  S : M →+ M
  D_smul : ∀ (c : K) (m : M), D (c • m) = ctx.δ c • m + c • D m
  S_smul : ∀ (c : K) (m : M), S (c • m) = ctx.σ c • S m
  D_S : ∀ m : M, D (S m) = ctx.q • S (D m)
  one : M
  D_one : D one = 0

namespace DDModuleCtx

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable {ctx : DDFieldCtx K} (mctx : DDModuleCtx ctx M)

lemma S_D (m : M) : mctx.S (mctx.D m) = ctx.q⁻¹ • mctx.D (mctx.S m) := by
  rw [mctx.D_S, inv_smul_smul₀ ctx.q_ne_zero]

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
    mctx.D^[a] (∑ x ∈ s, f x) = ∑ x ∈ s, mctx.D^[a] (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp [mctx.D_iter_zero]
  | cons x s hx ih => simp [Finset.sum_insert hx, mctx.D_iter_add, ih]

lemma S_iter_add (b : ℕ) (m₁ m₂ : M) :
    mctx.S^[b] (m₁ + m₂) = mctx.S^[b] m₁ + mctx.S^[b] m₂ := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     Function.iterate_succ_apply', ih, map_add]

lemma S_iter_zero (b : ℕ) : mctx.S^[b] 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma S_iter_finset_sum {ι : Type*} (b : ℕ) (s : Finset ι) (f : ι → M) :
    mctx.S^[b] (∑ x ∈ s, f x) = ∑ x ∈ s, mctx.S^[b] (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp [mctx.S_iter_zero]
  | cons x s hx ih => simp [Finset.sum_insert hx, mctx.S_iter_add, ih]

lemma S_iter_smul (b : ℕ) (c : K) (m : M) :
    mctx.S^[b] (c • m) = (ctx.σ^[b]) c • mctx.S^[b] m := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, mctx.S_smul]

lemma D_smul_of_δ_zero {c : K} (hc : ctx.δ c = 0) (m : M) :
    mctx.D (c • m) = c • mctx.D m := by
  rw [mctx.D_smul, hc, zero_smul, zero_add]

lemma D_iter_smul_of_δ_zero (a : ℕ) {c : K} (hc : ctx.δ c = 0) (m : M) :
    mctx.D^[a] (c • m) = c • mctx.D^[a] m := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                     ih, mctx.D_smul_of_δ_zero hc]

lemma S_D_iter (i : ℕ) (m : M) :
    mctx.S (mctx.D^[i] m) = (ctx.q⁻¹ ^ i) • mctx.D^[i] (mctx.S m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', mctx.S_D, ih,
        mctx.D_smul_of_δ_zero (ctx.δ_q_inv_pow i), smul_smul,
        Function.iterate_succ_apply', pow_succ']

lemma S_iter_D_iter (b i : ℕ) (m : M) :
    mctx.S^[b] (mctx.D^[i] m) = (ctx.q⁻¹ ^ (b * i)) • mctx.D^[i] (mctx.S^[b] m) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, mctx.S_smul, mctx.S_D_iter, smul_smul,
        Function.iterate_succ_apply']
    have hσ : ctx.σ (ctx.q⁻¹ ^ (b * i)) = ctx.q⁻¹ ^ (b * i) := by
      rw [map_pow, ctx.σ_q_inv]
    rw [hσ, ← pow_add]
    congr 2
    ring

/-- Iterated Leibniz rule for `D^a (w • m)`. -/
lemma D_iter_smul (a : ℕ) (w : K) (m : M) :
    mctx.D^[a] (w • m) =
      ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k] w) • mctx.D^[a - k] m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (a + 1),
        mctx.D (((a.choose k : K) * ctx.δ^[k] w) • mctx.D^[a - k] m) =
        ((a.choose k : K) * ctx.δ^[k + 1] w) • mctx.D^[a - k] m +
        ((a.choose k : K) * ctx.δ^[k] w) • mctx.D^[a - k + 1] m := by
      intro k _
      rw [mctx.D_smul, ctx.δ_mul, ctx.δ_natCast, zero_mul, zero_add,
          ← Function.iterate_succ_apply' ctx.δ k w,
          ← Function.iterate_succ_apply' mctx.D (a - k) m]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    -- Reindex first sum by k' = k + 1
    have hsum1 :
        ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k + 1] w) • mctx.D^[a - k] m =
        ∑ k ∈ Finset.range (a + 2),
          if k = 0 then (0 : M)
          else ((a.choose (k - 1) : K) * ctx.δ^[k] w) • mctx.D^[a + 1 - k] m := by
      symm
      rw [Finset.sum_range_succ']
      simp only [ite_true, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
                 Nat.add_sub_cancel, Nat.add_sub_add_right]
    have hsum2 :
        ∑ k ∈ Finset.range (a + 1), ((a.choose k : K) * ctx.δ^[k] w) • mctx.D^[a - k + 1] m =
        ∑ k ∈ Finset.range (a + 2),
          if k = a + 1 then (0 : M)
          else ((a.choose k : K) * ctx.δ^[k] w) • mctx.D^[a + 1 - k] m := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < a + 1 := Finset.mem_range.mp hk
      have hne : k ≠ a + 1 := ne_of_lt hlt
      simp only [hne, ite_false]
      have hsub : a - k + 1 = a + 1 - k := by omega
      rw [hsub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hka : k = a + 1
      · subst hka; simp
      · simp only [hk0, hka, ite_false, ← add_smul]
        congr 1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
        ring

/-- Evaluation of an `OreOp K` operator on an element `f : M`. -/
noncomputable def eval (P : OreOp K) (f : M) : M :=
  P.sum fun p c => c • (mctx.D^[p.1] (mctx.S^[p.2] f))

lemma eval_zero_op (f : M) : mctx.eval 0 f = 0 := by simp [eval]

lemma eval_zero_vec (P : OreOp K) : mctx.eval P 0 = 0 := by
  unfold eval
  refine Finset.sum_eq_zero fun p _ => ?_
  dsimp only; rw [mctx.S_iter_zero, mctx.D_iter_zero, smul_zero]

lemma eval_add_op (P Q : OreOp K) (f : M) :
    mctx.eval (P + Q) f = mctx.eval P f + mctx.eval Q f := by
  unfold eval
  rw [Finsupp.sum_add_index']
  · intro p; exact zero_smul K _
  · intro p c₁ c₂; exact add_smul c₁ c₂ _

lemma eval_sub_op (P Q : OreOp K) (f : M) :
    mctx.eval (P - Q) f = mctx.eval P f - mctx.eval Q f := by
  have h := mctx.eval_add_op (P - Q) Q f
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma eval_add_vec (P : OreOp K) (f g : M) :
    mctx.eval P (f + g) = mctx.eval P f + mctx.eval P g := by
  unfold eval
  simp only [Finsupp.sum, mctx.S_iter_add, mctx.D_iter_add, smul_add, Finset.sum_add_distrib]

lemma eval_sub_vec (P : OreOp K) (f g : M) :
    mctx.eval P (f - g) = mctx.eval P f - mctx.eval P g := by
  have h := mctx.eval_add_vec P (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma eval_single (p : ℕ × ℕ) (c : K) (f : M) :
    mctx.eval (Finsupp.single p c) f = c • mctx.D^[p.1] (mctx.S^[p.2] f) := by
  unfold eval
  rw [Finsupp.sum_single_index]
  exact zero_smul K _

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → OreOp K) (f : M) :
    mctx.eval (∑ x ∈ s, F x) f = ∑ x ∈ s, mctx.eval (F x) f := by
  induction s using Finset.cons_induction with
  | empty => simp [eval_zero_op]
  | cons x s hx ih => simp [Finset.sum_insert hx, eval_add_op, ih]

lemma eval_monMul (a b : ℕ) (u : K) (i j : ℕ) (v : K) (f : M) :
    mctx.eval (monMul ctx a b u i j v) f =
      u • mctx.D^[a] (mctx.S^[b] (v • mctx.D^[i] (mctx.S^[j] f))) := by
  unfold monMul
  rw [mctx.eval_finset_sum]
  rw [mctx.S_iter_smul, mctx.S_iter_D_iter, smul_comm ((ctx.σ^[b]) v) (ctx.q⁻¹ ^ (b * i)),
      mctx.D_iter_smul_of_δ_zero a (ctx.δ_q_inv_pow (b * i)), mctx.D_iter_smul,
      Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mctx.eval_single, smul_smul, smul_smul, ← Function.iterate_add_apply mctx.D (a - k) i,
      ← Function.iterate_add_apply mctx.S b j]
  congr 1
  ring

/-- **Fundamental action compatibility**: `eval (oreMul P Q) f = eval P (eval Q f)`. -/
theorem eval_oreMul (P Q : OreOp K) (f : M) :
    mctx.eval (oreMul ctx P Q) f = mctx.eval P (mctx.eval Q f) := by
  unfold oreMul
  rw [Finsupp.sum, mctx.eval_finset_sum]
  conv_rhs => unfold eval; rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum, mctx.eval_finset_sum]
  conv_rhs => rw [Finsupp.sum]
  rw [mctx.S_iter_finset_sum, mctx.D_iter_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact mctx.eval_monMul p.1 p.2 (P p) r.1 r.2 (Q r) f

-- ============================================================================
-- Higher-Order DD_q(K) Class & Closure Theorems
-- ============================================================================

/-- Homogeneous `DD_q(K)`: annihilated by a nonzero operator `P ∈ K⟨D, S_q⟩`. -/
def IsDDHom (f : M) : Prop :=
  ∃ P : OreOp K, P ≠ 0 ∧ mctx.eval P f = 0

/-- Inhomogeneous `DD_q(K)`: satisfies `P(f) = B` for some nonzero `P ∈ K⟨D, S_q⟩` and `B ∈ K`. -/
def IsDD (f : M) : Prop :=
  ∃ P : OreOp K, ∃ B : K, P ≠ 0 ∧ mctx.eval P f = B • mctx.one

/-- Standard elementary operators in `OreOp K`. -/
noncomputable def opConst (c : K) : OreOp K := Finsupp.single (0, 0) c
noncomputable def opD : OreOp K := Finsupp.single (1, 0) 1
noncomputable def opS : OreOp K := Finsupp.single (0, 1) 1
noncomputable def opD2 : OreOp K := Finsupp.single (2, 0) 1

lemma opConst_ne_zero {c : K} (hc : c ≠ 0) : opConst c ≠ 0 :=
  Finsupp.single_ne_zero.mpr hc

lemma opD_ne_zero : (opD : OreOp K) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
lemma opS_ne_zero : (opS : OreOp K) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

lemma eval_opConst (c : K) (f : M) : mctx.eval (opConst c) f = c • f := by
  simp [opConst, mctx.eval_single]

lemma eval_opD (f : M) : mctx.eval opD f = mctx.D f := by
  simp [opD, mctx.eval_single]

lemma eval_opS (f : M) : mctx.eval opS f = mctx.S f := by
  simp [opS, mctx.eval_single]

lemma eval_opD2 (f : M) : mctx.eval opD2 f = mctx.D (mctx.D f) := by
  simp [opD2, mctx.eval_single]

/-- **Equivalence of inhomogeneous and homogeneous `DD_q(K)`**:
    `P(f) = B` with `B ∈ K` reduces to `Q(P(f)) = 0` via `Q = B·D - δ(B)·1`. -/
theorem isDD_iff_isDDHom (f : M) : mctx.IsDD f ↔ mctx.IsDDHom f := by
  constructor
  · rintro ⟨P, B, hP, hPf⟩
    by_cases hB : B = 0
    · exact ⟨P, hP, by rw [hPf, hB, zero_smul]⟩
    · let Q : OreOp K := Finsupp.single (1, 0) B - Finsupp.single (0, 0) (ctx.δ B)
      have hQ : Q ≠ 0 := by
        intro h0
        have := congrArg (fun (O : OreOp K) => O (1, 0)) h0
        simp [Q] at this
        exact hB this
      refine ⟨oreMul ctx Q P, oreMul_ne_zero ctx hQ hP, ?_⟩
      rw [mctx.eval_oreMul, hPf, mctx.eval_sub_op, mctx.eval_single, mctx.eval_single]
      simp only [Function.iterate_one, Function.iterate_zero, id_eq]
      rw [mctx.D_smul, mctx.D_one, smul_zero, add_zero, smul_smul, smul_smul, mul_comm, sub_self]
  · rintro ⟨P, hP, hPf⟩
    exact ⟨P, 0, hP, by rw [hPf, zero_smul]⟩

/-- `0 ∈ DD_q(K)`. -/
theorem isDD_zero : mctx.IsDD 0 :=
  ⟨opConst 1, 0, opConst_ne_zero one_ne_zero, by simp [eval_opConst]⟩

/-- Every scalar `c • 1` (`c ∈ K`) belongs to `DD_q(K)`. -/
theorem isDD_of_mem_K (c : K) : mctx.IsDD (c • mctx.one) :=
  ⟨opConst 1, c, opConst_ne_zero one_ne_zero, by simp [eval_opConst]⟩

/-- **Higher-order closure under addition** (via Left Ore / LCLM). -/
theorem isDD_add {f g : M} (hf : mctx.IsDD f) (hg : mctx.IsDD g) : mctx.IsDD (f + g) := by
  rw [mctx.isDD_iff_isDDHom] at hf hg ⊢
  rcases hf with ⟨P, hP, hPf⟩
  rcases hg with ⟨Q, hQ, hQg⟩
  obtain ⟨U, V, hU, _, hUV⟩ := left_ore ctx hP hQ
  refine ⟨oreMul ctx U P, oreMul_ne_zero ctx hU hP, ?_⟩
  rw [mctx.eval_add_vec, mctx.eval_oreMul, hPf, mctx.eval_zero_vec, zero_add,
      hUV, mctx.eval_oreMul, hQg, mctx.eval_zero_vec]

/-- **Higher-order closure under scalar multiplication by any `c ∈ K`**
    (covers `M_x` and `Fix(·; M_x)` when `x, (1 - x)⁻¹ ∈ K`). -/
theorem isDD_smul (c : K) {f : M} (hf : mctx.IsDD f) : mctx.IsDD (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact mctx.isDD_zero
  · rw [mctx.isDD_iff_isDDHom] at hf ⊢
    rcases hf with ⟨P, hP, hPf⟩
    refine ⟨oreMul ctx P (opConst c⁻¹), oreMul_ne_zero ctx hP (opConst_ne_zero (inv_ne_zero hc)), ?_⟩
    rw [mctx.eval_oreMul, mctx.eval_opConst, inv_smul_smul₀ hc, hPf]

/-- **Higher-order closure under subtraction**. -/
theorem isDD_sub {f g : M} (hf : mctx.IsDD f) (hg : mctx.IsDD g) : mctx.IsDD (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul K g]
  exact mctx.isDD_add hf (mctx.isDD_smul (-1) hg)

/-- **Higher-order closure under the derivative `D`** (via Left Ore on `P` and `D`). -/
theorem isDD_D {f : M} (hf : mctx.IsDD f) : mctx.IsDD (mctx.D f) := by
  rw [mctx.isDD_iff_isDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := left_ore ctx hP opD_ne_zero
  refine ⟨V, hV, ?_⟩
  rw [← mctx.eval_opD, ← mctx.eval_oreMul, ← hUV, mctx.eval_oreMul, hPf, mctx.eval_zero_vec]

/-- **Higher-order closure under integration `J`** (any antiderivative `D g = f`). -/
theorem isDD_of_D {g : M} (hg : mctx.IsDD (mctx.D g)) : mctx.IsDD g := by
  rw [mctx.isDD_iff_isDDHom] at hg ⊢
  rcases hg with ⟨P, hP, hPg⟩
  refine ⟨oreMul ctx P opD, oreMul_ne_zero ctx hP opD_ne_zero, ?_⟩
  rw [mctx.eval_oreMul, mctx.eval_opD, hPg]

/-- **Higher-order closure under the shift `S_q`** (via Left Ore on `P` and `S_q`). -/
theorem isDD_S_q {f : M} (hf : mctx.IsDD f) : mctx.IsDD (mctx.S f) := by
  rw [mctx.isDD_iff_isDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := left_ore ctx hP opS_ne_zero
  refine ⟨V, hV, ?_⟩
  rw [← mctx.eval_opS, ← mctx.eval_oreMul, ← hUV, mctx.eval_oreMul, hPf, mctx.eval_zero_vec]

/-- **Higher-order closure under Jackson `q`-integral `J_q`**:
    if `g - S_q g ∈ DD_q(K)`, then `g ∈ DD_q(K)`. -/
theorem isDD_of_sub_S {g : M} (hg : mctx.IsDD (g - mctx.S g)) : mctx.IsDD g := by
  rw [mctx.isDD_iff_isDDHom] at hg ⊢
  rcases hg with ⟨P, hP, hPg⟩
  let Q : OreOp K := opConst 1 - opS
  have hQ : Q ≠ 0 := by
    intro h0
    have := congrArg (fun (O : OreOp K) => O (0, 0)) h0
    simp [Q, opConst, opS] at this
  refine ⟨oreMul ctx P Q, oreMul_ne_zero ctx hP hQ, ?_⟩
  rw [mctx.eval_oreMul, mctx.eval_sub_op, mctx.eval_opConst, one_smul, mctx.eval_opS, hPg]

/-- **Higher-order closure under `Fix(·; J)`**:
    if `D g - g ∈ DD_q(K)`, then `g ∈ DD_q(K)`. -/
theorem isDD_of_D_sub_id {g : M} (hg : mctx.IsDD (mctx.D g - g)) : mctx.IsDD g := by
  rw [mctx.isDD_iff_isDDHom] at hg ⊢
  rcases hg with ⟨P, hP, hPg⟩
  let Q : OreOp K := opD - opConst 1
  have hQ : Q ≠ 0 := by
    intro h0
    have := congrArg (fun (O : OreOp K) => O (1, 0)) h0
    simp [Q, opD, opConst] at this
  refine ⟨oreMul ctx P Q, oreMul_ne_zero ctx hP hQ, ?_⟩
  rw [mctx.eval_oreMul, mctx.eval_sub_op, mctx.eval_opD, mctx.eval_opConst, one_smul, hPg]

/-- **Higher-order closure under `Fix(·; J^2)`**:
    if `D^2 g - g ∈ DD_q(K)`, then `g ∈ DD_q(K)`. -/
theorem isDD_of_D2_sub_id {g : M} (hg : mctx.IsDD (mctx.D (mctx.D g) - g)) : mctx.IsDD g := by
  rw [mctx.isDD_iff_isDDHom] at hg ⊢
  rcases hg with ⟨P, hP, hPg⟩
  let Q : OreOp K := opD2 - opConst 1
  have hQ : Q ≠ 0 := by
    intro h0
    have := congrArg (fun (O : OreOp K) => O (2, 0)) h0
    simp [Q, opD2, opConst] at this
  refine ⟨oreMul ctx P Q, oreMul_ne_zero ctx hP hQ, ?_⟩
  rw [mctx.eval_oreMul, mctx.eval_sub_op, mctx.eval_opD2, mctx.eval_opConst, one_smul, hPg]

/-- **Higher-order closure under any general scaling `S_c` (`c ≠ 0`)**
    that commutes with `S_q`, scales `D` by `c`, and preserves `K`. -/
theorem isDD_of_comm_scaling (T : M →+ M) (τ : K →+* K) (c : K) (hc : c ≠ 0)
    (hT_smul : ∀ (k : K) (m : M), T (k • m) = τ k • T m)
    (hD_T : ∀ m : M, mctx.D (T m) = c • T (mctx.D m))
    (hS_T : ∀ m : M, mctx.S (T m) = T (mctx.S m))
    (hδc : ctx.δ c = 0)
    {f : M} (hf : mctx.IsDD f) : mctx.IsDD (T f) := by
  rw [mctx.isDD_iff_isDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  have hT_D_iter : ∀ (i : ℕ) (m : M), T (mctx.D^[i] m) = (c⁻¹ ^ i) • mctx.D^[i] (T m) := by
    intro i
    induction i with
    | zero => intro m; simp
    | succ i ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : T (mctx.D (mctx.D^[i] m)) = c⁻¹ • mctx.D (T (mctx.D^[i] m)) := by
        rw [hD_T, inv_smul_smul₀ hc]
      rw [h1, ih, mctx.D_smul_of_δ_zero (ctx.δ_pow_of_δ_zero (by rw [ctx.δ_inv c hc, hδc]; simp) i),
          smul_smul, pow_succ']
  have hT_S_iter : ∀ (j : ℕ) (m : M), T (mctx.S^[j] m) = mctx.S^[j] (T m) := by
    intro j
    induction j with
    | zero => intro m; rfl
    | succ j ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hS_T, ih]
  let P' : OreOp K := P.sum fun p k => Finsupp.single p (τ k * c⁻¹ ^ p.1)
  have hP'_ne : P' ≠ 0 := by
    have hPs : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
    rcases hPs with ⟨p₀, hp₀⟩
    intro h0
    have hval : P' p₀ = 0 := by rw [h0]; rfl
    dsimp only [P'] at hval
    rw [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p₀] at hval
    · rw [Finsupp.single_eq_same] at hval
      have hk : τ (P p₀) ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr (Finsupp.mem_support_iff.mp hp₀)
      have hc' : c⁻¹ ^ p₀.1 ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
      exact mul_ne_zero hk hc' hval
    · intro p _ hpne; rw [Finsupp.single_eq_of_ne hpne.symm]
    · intro h; exact absurd hp₀ h
  refine ⟨P', hP'_ne, ?_⟩
  dsimp only [P']
  rw [Finsupp.sum, mctx.eval_finset_sum]
  have hTf : T (mctx.eval P f) = 0 := by rw [hPf, map_zero]
  rw [← hTf]
  unfold eval
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change mctx.eval (Finsupp.single p (τ (P p) * c⁻¹ ^ p.1)) (T f) = _; rw [mctx.eval_single, hT_smul, hT_D_iter, hT_S_iter, smul_smul]

end DDModuleCtx

end Stage11DDClosure
