import Mathlib
import MultiBaseOre
import NonConstOre
import ConstantTwistInstantiations

/-!
# Targets 3 & 4: Infinitely Many Commuting Substitutions & Non-Commuting Substitutions

## Target 3 — Infinitely Many Commuting Substitutions
1. **Obstruction (`inf_deg1_ball_infinite`)**: When `ι` is infinite (e.g. `ι = ℕ`),
   the degree-1 ball `{(a, e) : a + ∑ e_i ≤ 1}` is infinite, so the `Module.finrank`
   pigeonhole argument on a single degree ball over all generators fails.
2. **Directed-Union Resolution (`InfDDFieldCtx`, `InfDDModuleCtx`, `IsInfDD`)**:
   Every individual operator involves only finitely many generators. Defining `IsInfDD`
   as the directed union over all finite tuples `f : Fin k → ι`, we prove:
   - `inf_left_ore_directed`: any two nonzero finite-support operators have a nonzero
     common left multiple in the finite subalgebra spanned by their combined generators;
   - `isInfDD_add`, `isInfDD_smul`, `isInfDD_sub`, `isInfDD_D`, `isInfDD_S`: full closure
     of the directed-union DD class.

## Target 4 (Stretch) — Non-Commuting Substitutions (Modular Group & Free Algebra)
1. **Modular group generators on `ℚ(τ)`**: `modT(τ) = τ + 1` and `modS(τ) = -1/τ`.
   Proves `modT_modS_ne_comm : modT (modS (ιP X)) ≠ modS (modT (ιP X))`, so the
   commuting normal form `∑ c_{a,e} D^a S^e` with `e : Fin k → ℕ` breaks.
2. **Exponential growth breaks `finrank` pigeonhole (`freeMonoid_pigeonhole_fails`)**:
   For words of length `≤ N` in 2 generators, `∑_{k=0}^N 2^k = 2^{N+1} - 1`, and for
   all `d ≥ 1` and all `N`, `2 * (2^{N+1} - 1) ≤ 2^{N+d+1} - 1`.
3. **Failure of the Left Ore property (`free_algebra_not_left_ore`)**:
   In the free associative algebra `K⟨X, Y⟩`, `X` and `Y` have no nonzero common
   left multiple `U * X = V * Y`.

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators Classical
open MultiBaseOre NonConstOre

namespace OreGeneral

-- ============================================================================
-- Section 1 (Target 3a): Obstruction for Infinitely Many Generators
-- ============================================================================

/-- **Target 3 (Obstruction)**: For infinitely many commuting substitutions (`ι = ℕ`),
    the degree-1 ball `{(a, e) : ℕ × (ℕ →₀ ℕ) | a + ∑ e_i ≤ 1}` is infinite, so
    the finite-dimensional `Module.finrank` argument cannot run on a single ball
    over all generators simultaneously. -/
theorem inf_deg1_ball_infinite :
    Set.Infinite {p : ℕ × (ℕ →₀ ℕ) | p.1 + p.2.sum (fun _ n => n) ≤ 1} := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℕ), Finsupp.single n 1)) ?_ ?_
  · intro m n h
    have h1 : (Finsupp.single m (1 : ℕ)) m = (Finsupp.single n (1 : ℕ)) m :=
      congrFun (congrArg DFunLike.coe (congrArg Prod.snd h)) m
    simp only [Finsupp.single_eq_same] at h1
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at h1
    omega
  · intro n
    change (0 : ℕ) + (Finsupp.single n 1).sum (fun _ k => k) ≤ 1
    rw [Finsupp.sum_single_index rfl]

-- ============================================================================
-- Section 2 (Target 3b): Directed-Union Algebra for Arbitrary Index Type ι
-- ============================================================================

/-- Differential-substitution field context with an arbitrary (possibly infinite)
    index type `ι` of pairwise-commuting injective endomorphisms. -/
structure InfDDFieldCtx (K : Type*) [Field K] (ι : Type*) where
  u : ι → K
  hu_ne : ∀ i : ι, u i ≠ 0
  δ : K → K
  δ_add : ∀ a b : K, δ (a + b) = δ a + δ b
  δ_mul : ∀ a b : K, δ (a * b) = δ a * b + a * δ b
  σ : ι → (K →+* K)
  σ_injective : ∀ i : ι, Function.Injective (σ i)
  σ_comm : ∀ (i j : ι) (a : K), σ i (σ j a) = σ j (σ i a)
  δ_σ : ∀ (i : ι) (a : K), δ (σ i a) = u i * σ i (δ a)

/-- Restrict an `InfDDFieldCtx K ι` to any finite tuple `f : Fin k → ι`. -/
def InfDDFieldCtx.restrict {K : Type*} [Field K] {ι : Type*}
    (ctx : InfDDFieldCtx K ι) {k : ℕ} (f : Fin k → ι) : NonConstDDFieldCtx K k where
  u r := ctx.u (f r)
  hu_ne r := ctx.hu_ne (f r)
  δ := ctx.δ
  δ_add := ctx.δ_add
  δ_mul := ctx.δ_mul
  σ r := ctx.σ (f r)
  σ_injective r := ctx.σ_injective (f r)
  σ_comm r s a := ctx.σ_comm (f r) (f s) a
  δ_σ r a := ctx.δ_σ (f r) a

/-- Module context over an arbitrary (possibly infinite) commuting family `ι`. -/
structure InfDDModuleCtx {K : Type*} [Field K] {ι : Type*} (ctx : InfDDFieldCtx K ι)
    (M : Type*) [AddCommGroup M] [Module K M] where
  D : M →+ M
  S : ι → (M →+ M)
  S_comm : ∀ (i j : ι) (m : M), S i (S j m) = S j (S i m)
  D_smul : ∀ (c : K) (m : M), D (c • m) = ctx.δ c • m + c • D m
  S_smul : ∀ (i : ι) (c : K) (m : M), S i (c • m) = ctx.σ i c • S i m
  D_S : ∀ (i : ι) (m : M), D (S i m) = ctx.u i • S i (D m)
  one : M
  D_one : D one = 0
  S_one : ∀ i : ι, S i one = one

/-- Restrict an `InfDDModuleCtx` to any finite tuple `f : Fin k → ι`. -/
def InfDDModuleCtx.restrict {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k : ℕ} (f : Fin k → ι) : NonConstDDModuleCtx (ctx.restrict f) M where
  D := mctx.D
  S r := mctx.S (f r)
  S_comm r s m := mctx.S_comm (f r) (f s) m
  D_smul := mctx.D_smul
  S_smul r c m := mctx.S_smul (f r) c m
  D_S r m := mctx.D_S (f r) m
  one := mctx.one
  D_one := mctx.D_one
  S_one r := mctx.S_one (f r)

/-- Extend a multi-index on `Fin k₁` to `Fin (k₁ + k₂)` by zeros on the right. -/
def extendIdxLeft {k₁ k₂ : ℕ} (e : Fin k₁ → ℕ) : Fin (k₁ + k₂) → ℕ :=
  fun s => if h : s.val < k₁ then e ⟨s.val, h⟩ else 0

/-- Extend a multi-index on `Fin k₂` to `Fin (k₁ + k₂)` by zeros on the left. -/
def extendIdxRight {k₁ k₂ : ℕ} (e : Fin k₂ → ℕ) : Fin (k₁ + k₂) → ℕ :=
  fun s => if h : k₁ ≤ s.val then e ⟨s.val - k₁, by omega⟩ else 0

lemma extendIdxLeft_injective {k₁ k₂ : ℕ} :
    Function.Injective (fun p : MultiIdx k₁ => (p.1, extendIdxLeft (k₂ := k₂) p.2)) := by
  intro p q h
  rcases Prod.mk.inj h with ⟨h1, h2'⟩
  have h2 : p.2 = q.2 := by
    funext r
    have hr := congrFun h2' (Fin.castAdd k₂ r)
    simp [extendIdxLeft, Fin.castAdd] at hr
    exact hr
  exact Prod.ext h1 h2

lemma extendIdxRight_injective {k₁ k₂ : ℕ} :
    Function.Injective (fun p : MultiIdx k₂ => (p.1, extendIdxRight (k₁ := k₁) p.2)) := by
  intro p q h
  rcases Prod.mk.inj h with ⟨h1, h2'⟩
  have h2 : p.2 = q.2 := by
    funext r
    have hr := congrFun h2' (Fin.natAdd k₁ r)
    simp [extendIdxRight, Fin.natAdd] at hr
    exact hr
  exact Prod.ext h1 h2

/-- Embed an operator on `Fin k₁` into `Fin (k₁ + k₂)`. -/
noncomputable def embedOpLeft {K : Type*} [Field K] {k₁ k₂ : ℕ}
    (P : NonConstOreOp K k₁) : NonConstOreOp K (k₁ + k₂) :=
  P.mapDomain (fun p => (p.1, extendIdxLeft (k₂ := k₂) p.2))

/-- Embed an operator on `Fin k₂` into `Fin (k₁ + k₂)`. -/
noncomputable def embedOpRight {K : Type*} [Field K] {k₁ k₂ : ℕ}
    (P : NonConstOreOp K k₂) : NonConstOreOp K (k₁ + k₂) :=
  P.mapDomain (fun p => (p.1, extendIdxRight (k₁ := k₁) p.2))

lemma embedOpLeft_ne_zero {K : Type*} [Field K] {k₁ k₂ : ℕ}
    {P : NonConstOreOp K k₁} (hP : P ≠ 0) : embedOpLeft (k₂ := k₂) P ≠ 0 := by
  intro h
  exact hP (Finsupp.mapDomain_injective extendIdxLeft_injective (h.trans (Finsupp.mapDomain_zero).symm))

lemma embedOpRight_ne_zero {K : Type*} [Field K] {k₁ k₂ : ℕ}
    {P : NonConstOreOp K k₂} (hP : P ≠ 0) : embedOpRight (k₁ := k₁) P ≠ 0 := by
  intro h
  exact hP (Finsupp.mapDomain_injective extendIdxRight_injective (h.trans (Finsupp.mapDomain_zero).symm))

lemma finRange_add (k₁ k₂ : ℕ) :
    List.finRange (k₁ + k₂) =
      (List.finRange k₁).map (Fin.castAdd k₂) ++ (List.finRange k₂).map (Fin.natAdd k₁) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
      List.getElem_map]
    split_ifs with hlt
    · ext; simp [Fin.castAdd]
    · ext; simp [Fin.natAdd]; omega

lemma SIterList_append {K : Type*} [Field K] {k : ℕ} {ctx : NonConstDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : NonConstDDModuleCtx ctx M)
    (e : Fin k → ℕ) (l₁ l₂ : List (Fin k)) (m : M) :
    mctx.SIterList e (l₁ ++ l₂) m = mctx.SIterList e l₁ (mctx.SIterList e l₂ m) := by
  induction l₁ with
  | nil => rfl
  | cons r rs ih => simp [NonConstDDModuleCtx.SIterList, ih]

lemma SIter_extendLeft {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) (e : Fin k₁ → ℕ) (m : M) :
    (mctx.restrict (Fin.append f₁ f₂)).SIter (extendIdxLeft e) m =
      (mctx.restrict f₁).SIter e m := by
  unfold NonConstDDModuleCtx.SIter
  rw [finRange_add, SIterList_append]
  have hright : ∀ (l : List (Fin k₂)) (x : M),
      (mctx.restrict (Fin.append f₁ f₂)).SIterList (extendIdxLeft e) (l.map (Fin.natAdd k₁)) x = x := by
    intro l x; induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, NonConstDDModuleCtx.SIterList, ih]
      simp [extendIdxLeft]
  rw [hright]
  have hleft : ∀ (l : List (Fin k₁)) (x : M),
      (mctx.restrict (Fin.append f₁ f₂)).SIterList (extendIdxLeft e) (l.map (Fin.castAdd k₂)) x =
        (mctx.restrict f₁).SIterList e l x := by
    intro l x; induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, NonConstDDModuleCtx.SIterList, ih]
      have hlt : (Fin.castAdd k₂ r).val < k₁ := r.isLt
      have hfin : (⟨(Fin.castAdd k₂ r).val, hlt⟩ : Fin k₁) = r := by ext; rfl
      have happ : Fin.append f₁ f₂ (Fin.castAdd k₂ r) = f₁ r := Fin.append_left f₁ f₂ r
      simp only [extendIdxLeft, hlt, ↓reduceDIte, hfin, InfDDModuleCtx.restrict, happ]
  exact hleft (List.finRange k₁) m

lemma SIter_extendRight {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) (e : Fin k₂ → ℕ) (m : M) :
    (mctx.restrict (Fin.append f₁ f₂)).SIter (extendIdxRight e) m =
      (mctx.restrict f₂).SIter e m := by
  unfold NonConstDDModuleCtx.SIter
  rw [finRange_add, SIterList_append]
  have hleft : ∀ (l : List (Fin k₁)) (x : M),
      (mctx.restrict (Fin.append f₁ f₂)).SIterList (extendIdxRight e) (l.map (Fin.castAdd k₂)) x = x := by
    intro l x; induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, NonConstDDModuleCtx.SIterList, ih]
      have hnot : ¬ k₁ ≤ r.val := by omega
      simp [extendIdxRight, hnot]
  rw [hleft]
  have hright : ∀ (l : List (Fin k₂)) (x : M),
      (mctx.restrict (Fin.append f₁ f₂)).SIterList (extendIdxRight e) (l.map (Fin.natAdd k₁)) x =
        (mctx.restrict f₂).SIterList e l x := by
    intro l x; induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, NonConstDDModuleCtx.SIterList, ih]
      have hle : k₁ ≤ (Fin.natAdd k₁ r).val := by simp [Fin.natAdd]
      have hfin : (⟨(Fin.natAdd k₁ r).val - k₁, by omega⟩ : Fin k₂) = r := by ext; simp [Fin.natAdd]
      have happ : Fin.append f₁ f₂ (Fin.natAdd k₁ r) = f₂ r := Fin.append_right f₁ f₂ r
      simp only [extendIdxRight, hle, ↓reduceDIte, hfin, InfDDModuleCtx.restrict, happ]
  exact hright (List.finRange k₂) m

lemma eval_embedOpLeft {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) (P : NonConstOreOp K k₁) (m : M) :
    (mctx.restrict (Fin.append f₁ f₂)).eval (embedOpLeft (k₂ := k₂) P) m =
      (mctx.restrict f₁).eval P m := by
  unfold NonConstDDModuleCtx.eval embedOpLeft
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun p _ => ?_
  dsimp only
  rw [SIter_extendLeft]; rfl

lemma eval_embedOpRight {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) (P : NonConstOreOp K k₂) (m : M) :
    (mctx.restrict (Fin.append f₁ f₂)).eval (embedOpRight (k₁ := k₁) P) m =
      (mctx.restrict f₂).eval P m := by
  unfold NonConstDDModuleCtx.eval embedOpRight
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun p _ => ?_
  dsimp only
  rw [SIter_extendRight]; rfl

/-- **Target 3 (Directed-Union Left Ore Property)**:
    Given ANY two nonzero operators `P₁` (on finite tuple `f₁`) and `P₂` (on finite tuple `f₂`)
    in the infinite family `InfDDFieldCtx K ι`, their embeddings into the combined finite
    subalgebra `Fin.append f₁ f₂` admit nonzero common left multiples `U * P₁' = V * P₂'`. -/
theorem inf_left_ore_directed {K : Type*} [Field K] {ι : Type*} (ctx : InfDDFieldCtx K ι)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι)
    {P₁ : NonConstOreOp K k₁} {P₂ : NonConstOreOp K k₂} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) :
    ∃ U V : NonConstOreOp K (k₁ + k₂), U ≠ 0 ∧ V ≠ 0 ∧
      ncOreMul (ctx.restrict (Fin.append f₁ f₂)) U (embedOpLeft P₁) =
      ncOreMul (ctx.restrict (Fin.append f₁ f₂)) V (embedOpRight P₂) :=
  nc_left_ore (ctx.restrict (Fin.append f₁ f₂)) (embedOpLeft_ne_zero hP₁) (embedOpRight_ne_zero hP₂)

/-- Directed-union DD predicate over an arbitrary (possibly infinite) commuting family `ι`:
    `m` is DD in some finite subfamily `f : Fin k → ι`. -/
def InfDDModuleCtx.IsInfDD {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M) (m : M) : Prop :=
  ∃ (k : ℕ) (f : Fin k → ι), (mctx.restrict f).IsNonConstDD m

lemma isNonConstDD_liftLeft {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) {m : M}
    (hm : (mctx.restrict f₁).IsNonConstDD m) :
    (mctx.restrict (Fin.append f₁ f₂)).IsNonConstDD m := by
  rcases hm with ⟨P, r, hP, hPm⟩
  refine ⟨embedOpLeft P, r, embedOpLeft_ne_zero hP, ?_⟩
  rw [eval_embedOpLeft, hPm]; rfl

lemma isNonConstDD_liftRight {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {k₁ k₂ : ℕ} (f₁ : Fin k₁ → ι) (f₂ : Fin k₂ → ι) {m : M}
    (hm : (mctx.restrict f₂).IsNonConstDD m) :
    (mctx.restrict (Fin.append f₁ f₂)).IsNonConstDD m := by
  rcases hm with ⟨P, r, hP, hPm⟩
  refine ⟨embedOpRight P, r, embedOpRight_ne_zero hP, ?_⟩
  rw [eval_embedOpRight, hPm]; rfl

/-- Directed-union closure under addition. -/
theorem isInfDD_add {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {x y : M} (hx : mctx.IsInfDD x) (hy : mctx.IsInfDD y) : mctx.IsInfDD (x + y) := by
  rcases hx with ⟨k₁, f₁, hx₁⟩
  rcases hy with ⟨k₂, f₂, hy₂⟩
  exact ⟨k₁ + k₂, Fin.append f₁ f₂,
    (mctx.restrict (Fin.append f₁ f₂)).isNonConstDD_add
      (isNonConstDD_liftLeft mctx f₁ f₂ hx₁) (isNonConstDD_liftRight mctx f₁ f₂ hy₂)⟩

/-- Directed-union closure under `K`-scalar multiplication. -/
theorem isInfDD_smul {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    (c : K) {x : M} (hx : mctx.IsInfDD x) : mctx.IsInfDD (c • x) := by
  rcases hx with ⟨k, f, hxk⟩
  exact ⟨k, f, (mctx.restrict f).isNonConstDD_smul c hxk⟩

/-- Directed-union closure under differentiation `D`. -/
theorem isInfDD_D {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    {x : M} (hx : mctx.IsInfDD x) : mctx.IsInfDD (mctx.D x) := by
  rcases hx with ⟨k, f, hxk⟩
  exact ⟨k, f, (mctx.restrict f).isNonConstDD_D hxk⟩

/-- Directed-union closure under ANY generator `S i` (even one not in the original finite subfamily!). -/
theorem isInfDD_S {K : Type*} [Field K] {ι : Type*} {ctx : InfDDFieldCtx K ι}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : InfDDModuleCtx ctx M)
    (i : ι) {x : M} (hx : mctx.IsInfDD x) : mctx.IsInfDD (mctx.S i x) := by
  rcases hx with ⟨k, f, hxk⟩
  let f' : Fin (k + 1) → ι := Fin.append f (fun _ : Fin 1 => i)
  have hlift : (mctx.restrict f').IsNonConstDD x := isNonConstDD_liftLeft mctx f (fun _ => i) hxk
  have hS : (mctx.restrict f').S (Fin.natAdd k 0) x = mctx.S i x := by
    simp [InfDDModuleCtx.restrict, f', Fin.append_right]
  exact ⟨k + 1, f', hS ▸ (mctx.restrict f').isNonConstDD_S (Fin.natAdd k 0) hlift⟩

-- ============================================================================
-- Section 3 (Target 4 Stretch): Non-Commuting Substitutions & Modular Group
-- ============================================================================

section NonCommuting

/-- The modular T-transformation `τ ↦ τ + 1` on `ℚ(τ) = RatFuncQ`. -/
noncomputable def modT : RatFuncQ →+* RatFuncQ := shiftRat

lemma eval₂_neg_invX_ne_zero (p : Polynomial ℚ) (hp : p ≠ 0) :
    Polynomial.eval₂RingHom (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹) p ≠ 0 := by
  have hX : ιP Polynomial.X ≠ 0 := fun h =>
    Polynomial.X_ne_zero (ιP_injective (h.trans (map_zero ιP).symm))
  let d := p.natDegree
  let q : Polynomial ℚ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (p.coeff k * (-1 : ℚ) ^ k) * Polynomial.X ^ (d - k)
  have hmul : (ιP Polynomial.X) ^ d * Polynomial.eval₂RingHom (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹) p = ιP q := by
    change (ιP Polynomial.X) ^ d * Polynomial.eval₂ (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹) p = ιP q
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [RingHom.comp_apply, map_mul, map_pow, map_neg, map_one]
    rw [neg_eq_neg_one_mul (ιP Polynomial.X)⁻¹, mul_pow]
    have hpow : (ιP Polynomial.X) ^ d * ((ιP Polynomial.X)⁻¹) ^ k = (ιP Polynomial.X) ^ (d - k) := by
      rw [inv_pow, ← pow_sub₀ _ hX hkd]
    linear_combination ιP (Polynomial.C (p.coeff k)) * (-1 : RatFuncQ) ^ k * hpow
  have hq0 : q.coeff 0 ≠ 0 := by
    have hq_coeff : q.coeff 0 = p.coeff d * (-1 : ℚ) ^ d := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro k hk hkd
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : d - k ≠ 0 := by omega
        simp only [mul_ite, mul_one, mul_zero]
        exact ite_eq_right_iff.mpr fun heq => (hne heq.symm).elim
      · intro hd; exact (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    rw [hq_coeff]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (pow_ne_zero d (by norm_num))
  have hq_ne : q ≠ 0 := fun h => hq0 (by rw [h, Polynomial.coeff_zero])
  intro heval0
  rw [heval0, mul_zero] at hmul
  exact hq_ne (ιP_injective (hmul.symm.trans (map_zero ιP).symm))

/-- The modular S-transformation `τ ↦ -1/τ` on `ℚ(τ) = RatFuncQ`. -/
noncomputable def modS : RatFuncQ →+* RatFuncQ :=
  IsFractionRing.lift (g := Polynomial.eval₂RingHom (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹)) (by
    intro p q hpq
    by_contra hne
    have hdiff : Polynomial.eval₂RingHom (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹) (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    exact eval₂_neg_invX_ne_zero (p - q) (sub_ne_zero.mpr hne) hdiff)

lemma modS_ιP (p : Polynomial ℚ) :
    modS (ιP p) = Polynomial.eval₂RingHom (ιP.comp Polynomial.C) (-(ιP Polynomial.X)⁻¹) p :=
  IsFractionRing.lift_algebraMap _ p

/-- **Target 4a (Modular group non-commutativity)**:
    `modT (modS τ) ≠ modS (modT τ)` in `ℚ(τ)`, so the abelian normal form
    `∑ c_{a, e} D^a S^e` with `e : Fin k → ℕ` breaks for the modular group. -/
theorem modT_modS_ne_comm : modT (modS (ιP Polynomial.X)) ≠ modS (modT (ιP Polynomial.X)) := by
  have hX : ιP Polynomial.X ≠ 0 := fun h =>
    Polynomial.X_ne_zero (ιP_injective (h.trans (map_zero ιP).symm))
  have hX1 : ιP (Polynomial.X + 1) ≠ 0 := by
    intro h
    have h0 : (Polynomial.X + 1 : Polynomial ℚ) = 0 := ιP_injective (h.trans (map_zero ιP).symm)
    have := congrArg (fun p => Polynomial.coeff p 1) h0; simp [Polynomial.coeff_one] at this
  have hTS : modT (modS (ιP Polynomial.X)) = -(ιP (Polynomial.X + 1))⁻¹ := by
    rw [modS_ιP]; simp [modT, shiftRat_ιP, shiftPoly]
  have hST : modS (modT (ιP Polynomial.X)) = -(ιP Polynomial.X)⁻¹ + 1 := by
    rw [modT, shiftRat_ιP]; simp [shiftPoly, modS_ιP]
  rw [hTS, hST]
  intro heq
  have hmul : -(ιP Polynomial.X) = (-1 + ιP Polynomial.X) * ιP (Polynomial.X + 1) := by
    field_simp [hX, hX1] at heq
    linear_combination heq
  rw [map_add, map_one] at hmul
  have hpoly : ιP (Polynomial.X ^ 2 + Polynomial.X - 1) = 0 := by
    simp only [map_sub, map_add, map_pow, map_one]
    linear_combination -hmul
  have hp0 : (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial ℚ) = 0 :=
    ιP_injective (hpoly.trans (map_zero ιP).symm)
  have hcoeff2 := congrArg (fun p => Polynomial.coeff p 2) hp0
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at hcoeff2

/-- **Target 4b (Exponential growth breaks the `finrank` pigeonhole inequality)**:
    The number of words of length `≤ N` in 2 non-commuting generators is `2^{N+1} - 1`,
    and for every shift `d ≥ 1` and every `N : ℕ`, `2 · (2^{N+1} - 1) ≤ 2^{N+d+1} - 1`.
    Thus `dim(V_{N+d}) < 2 · dim(V_N)` NEVER holds for any `N`. -/
theorem freeMonoid_pigeonhole_fails (d : ℕ) (hd : 1 ≤ d) (N : ℕ) :
    2 * (2 ^ (N + 1) - 1) ≤ 2 ^ (N + d + 1) - 1 := by
  have h1 : 2 ^ (N + 1) ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2 : 2 ^ (N + 2) ≤ 2 ^ (N + d + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by rw [pow_succ']
  omega

/-- Word-concatenation multiplication on the free associative algebra `K⟨X, Y⟩`. -/
abbrev FreeWordOp (K : Type*) [Field K] := List (Fin 2) →₀ K

noncomputable def freeMul {K : Type*} [Field K] (P Q : FreeWordOp K) : FreeWordOp K :=
  P.sum fun w₁ c₁ => Q.sum fun w₂ c₂ => Finsupp.single (w₁ ++ w₂) (c₁ * c₂)

/-- **Target 4c (Failure of the Left Ore property in `K⟨X, Y⟩`)**:
    The two non-commuting generators `X = [0]` and `Y = [1]` admit NO nonzero
    common left multiple `U * X = V * Y` in the free associative algebra `K⟨X, Y⟩`. -/
theorem free_algebra_not_left_ore {K : Type*} [Field K] :
    ¬ ∃ U V : FreeWordOp K, U ≠ 0 ∧ V ≠ 0 ∧
      freeMul U (Finsupp.single [(0 : Fin 2)] 1) = freeMul V (Finsupp.single [(1 : Fin 2)] 1) := by
  rintro ⟨U, V, hU, _, hUV⟩
  have hUs : U.support.Nonempty := Finsupp.support_nonempty_iff.mpr hU
  rcases hUs with ⟨w, hw⟩
  have hUw : U w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hval := congrArg (fun F : FreeWordOp K => F (w ++ [(0 : Fin 2)])) hUV
  have hlhs : (freeMul U (Finsupp.single [(0 : Fin 2)] 1)) (w ++ [(0 : Fin 2)]) = U w := by
    unfold freeMul
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single w]
    · rw [Finsupp.sum_single_index (by simp), Finsupp.single_eq_same, mul_one]
    · intro w' _ hne
      rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun heq => (hne (List.append_cancel_right heq)).elim
    · intro hnw; exact (hnw hw).elim
  have hrhs : (freeMul V (Finsupp.single [(1 : Fin 2)] 1)) (w ++ [(0 : Fin 2)]) = 0 := by
    unfold freeMul
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun heq => ?_
    have hlast := congrArg List.getLast? heq
    simp at hlast
  rw [hlhs, hrhs] at hval
  exact hUw hval

end NonCommuting

end OreGeneral
