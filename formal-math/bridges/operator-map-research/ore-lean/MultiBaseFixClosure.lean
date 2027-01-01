import Mathlib
import OperatorMapStage10DD
import DDClosurePowerSeries
import MultiBaseOre

/-!
# Target 6: Fixed-Point Existence/Uniqueness and Multi-Base DD Fix-Closure

Formalizes:
1. Existence and uniqueness of `Fix(f; A)` (`g = f + A g`) for any valuation-raising
   additive operator `A : PowerSeries ℚ →+ PowerSeries ℚ`.
2. Verification that all six Target-6 operators `J_q`, `J ∘ S_a`, `J + J_q`, `H ∘ J`,
   `J² ∘ S_a`, and `M_x ∘ S_a` are valuation-raising additive operators on `PowerSeries ℚ`.
3. Instantiation of `MultiBaseOre.MultiDDFieldCtx` and `MultiBaseOre.MultiDDModuleCtx`
   on `FractionRing (PowerSeries ℚ)` for any subring `R ⊆ PowerSeries ℚ` closed under
   `ℚ`, `X`, `D`, and a finite family of nonzero dilations `S_{q_0}, …, S_{q_{k-1}}`.
4. Multi-base DD closure under all six fixed-point operators:
   `Fix(f; M_x ∘ S_a)`, `Fix(f; J ∘ S_a)`, `Fix(f; J² ∘ S_a)`, `Fix(f; H ∘ J)`,
   `Fix(f; J_q)`, and `Fix(f; J + J_q)`, plus concrete corollaries for `expPolySubring`.

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators Classical
open OperatorMapStage10DD Stage11DDPowerSeries MultiBaseOre

namespace OreLean

-- ============================================================================
-- Section 1: Existence and Uniqueness of Fix(f; A) for Valuation-Raising A
-- ============================================================================

/-- An additive operator `A` on `PowerSeries ℚ` strictly raises valuation if
    vanishing of `f` below degree `n` implies vanishing of `A f` at degree `n`. -/
def RaisesVal (A : PowerSeries ℚ →+ PowerSeries ℚ) : Prop :=
  ∀ (f : PowerSeries ℚ) (n : ℕ),
    (∀ k < n, PowerSeries.coeff k f = 0) → PowerSeries.coeff n (A f) = 0

lemma raisesVal_iter {A : PowerSeries ℚ →+ PowerSeries ℚ} (hA : RaisesVal A) :
    ∀ (k n : ℕ) (f : PowerSeries ℚ), n < k → PowerSeries.coeff n (A^[k] f) = 0 := by
  intro k
  induction k with
  | zero => intro n _ hn; omega
  | succ k ih =>
    intro n f hn
    rw [Function.iterate_succ_apply']
    apply hA
    intro m hm
    exact ih m f (by omega)

/-- The formal Neumann series `FixOp A f = ∑_{k ≥ 0} A^k f`, whose `n`-th coefficient
    truncates at `k = n`. -/
noncomputable def FixOp (A : PowerSeries ℚ →+ PowerSeries ℚ) (f : PowerSeries ℚ) :
    PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (A^[k] f)

@[simp] lemma coeff_FixOp (A : PowerSeries ℚ →+ PowerSeries ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (FixOp A f) = ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (A^[k] f) := by
  simp [FixOp]

/-- Target 6a (Existence): for any valuation-raising additive `A`, `FixOp A f` satisfies
    `g = f + A g`. -/
theorem fixOp_eq {A : PowerSeries ℚ →+ PowerSeries ℚ} (hA : RaisesVal A) (f : PowerSeries ℚ) :
    FixOp A f = f + A (FixOp A f) := by
  ext n
  rw [map_add, coeff_FixOp]
  let g_n : PowerSeries ℚ := ∑ k ∈ Finset.range n, A^[k] f
  have hdiff : PowerSeries.coeff n (A (FixOp A f - g_n)) = 0 := by
    apply hA
    intro m hm
    rw [map_sub, coeff_FixOp, map_sum]
    have hsplit : ∑ k ∈ Finset.range n, PowerSeries.coeff m (A^[k] f) =
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (A^[k] f) := by
      have hle : m + 1 ≤ n := hm
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      intro k hk hkm
      rw [Finset.mem_range] at hk hkm
      exact raisesVal_iter hA k m f (by omega)
    rw [hsplit, sub_self]
  have hA_eq : PowerSeries.coeff n (A (FixOp A f)) = PowerSeries.coeff n (A g_n) := by
    rw [map_sub, map_sub, sub_eq_zero] at hdiff
    exact hdiff
  rw [hA_eq, map_sum, map_sum]
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
  ring

/-- Target 6b (Uniqueness): if `A` strictly raises valuation and `g = f + A g`,
    then `g = FixOp A f`. -/
theorem fixOp_unique {A : PowerSeries ℚ →+ PowerSeries ℚ} (hA : RaisesVal A)
    {f g : PowerSeries ℚ} (hg : g = f + A g) : g = FixOp A f := by
  have hfix := fixOp_eq hA f
  have hdiff : g - FixOp A f = A (g - FixOp A f) := by
    rw [map_sub]
    calc
      g - FixOp A f = (f + A g) - (f + A (FixOp A f)) := by
        conv_lhs => rw [hg, hfix]
      _ = A g - A (FixOp A f) := by ring
  suffices h0 : ∀ n : ℕ, PowerSeries.coeff n (g - FixOp A f) = 0 by
    ext n
    have := h0 n
    rw [map_sub, sub_eq_zero] at this
    exact this
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hdiff]
    exact hA (g - FixOp A f) n ih

/-- Combined existence and uniqueness theorem for `Fix(f; A)`. -/
theorem existsUnique_fix {A : PowerSeries ℚ →+ PowerSeries ℚ} (hA : RaisesVal A)
    (f : PowerSeries ℚ) : ∃! g : PowerSeries ℚ, g = f + A g :=
  ⟨FixOp A f, fixOp_eq hA f, fun _ hg => fixOp_unique hA hg⟩

-- ============================================================================
-- Section 2: Concrete Valuation-Raising Operators for Target 6
-- ============================================================================

noncomputable def addHomJ : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun := J
  map_zero' := by ext n; cases n <;> simp [J]
  map_add' f g := by ext n; cases n <;> simp [J, add_div]

noncomputable def addHomH : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun := H
  map_zero' := by ext n; cases n <;> simp [H]
  map_add' f g := by ext n; cases n <;> simp [H, add_div]

noncomputable def addHomMx : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun := Mx
  map_zero' := by simp [Mx]
  map_add' f g := by simp [Mx, mul_add]

noncomputable def addHomJq (q : ℚ) : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun := Jq q
  map_zero' := by ext n; cases n <;> simp [Jq]
  map_add' f g := by ext n; cases n <;> simp [Jq]; ring

lemma raisesVal_Jq (q : ℚ) : RaisesVal (addHomJq q) := by
  intro f n hf
  cases n with
  | zero => simp [addHomJq, Jq]
  | succ n =>
    change PowerSeries.coeff (n + 1) (Jq q f) = 0
    rw [coeff_Jq_succ, hf n (Nat.lt_succ_self n)]; simp

lemma raisesVal_J_comp_S (a : ℚ) : RaisesVal (addHomJ.comp (S a).toAddMonoidHom) := by
  intro f n hf
  cases n with
  | zero => simp [addHomJ, J]
  | succ n =>
    change PowerSeries.coeff (n + 1) (J (S a f)) = 0
    rw [coeff_J_succ, coeff_S, hf n (Nat.lt_succ_self n), mul_zero, zero_div]

lemma raisesVal_J_add_Jq (q : ℚ) : RaisesVal (addHomJ + addHomJq q) := by
  intro f n hf
  change PowerSeries.coeff n (J f + Jq q f) = 0
  rw [map_add]
  cases n with
  | zero => simp [J, Jq]
  | succ n =>
    rw [coeff_J_succ, coeff_Jq_succ, hf n (Nat.lt_succ_self n)]
    simp

lemma raisesVal_H_comp_J : RaisesVal (addHomH.comp addHomJ) := by
  intro f n hf
  cases n with
  | zero => simp [addHomH, addHomJ, H, J]
  | succ n =>
    change PowerSeries.coeff (n + 1) (H (J f)) = 0
    rw [coeff_H_succ, coeff_J_succ, hf n (Nat.lt_succ_self n)]
    simp

lemma raisesVal_J2_comp_S (a : ℚ) :
    RaisesVal ((addHomJ.comp addHomJ).comp (S a).toAddMonoidHom) := by
  intro f n hf
  cases n with
  | zero => simp [addHomJ, J]
  | succ m =>
    cases m with
    | zero => simp [addHomJ, J]
    | succ k =>
      change PowerSeries.coeff (k + 2) (J (J (S a f))) = 0
      rw [coeff_J_succ, coeff_J_succ, coeff_S, hf k (by omega)]
      simp

lemma raisesVal_Mx_comp_S (a : ℚ) : RaisesVal (addHomMx.comp (S a).toAddMonoidHom) := by
  intro f n hf
  cases n with
  | zero => change PowerSeries.coeff 0 (Mx (S a f)) = 0; exact coeff_Mx_zero _
  | succ n =>
    change PowerSeries.coeff (n + 1) (Mx (S a f)) = 0
    rw [coeff_Mx_succ, coeff_S, hf n (Nat.lt_succ_self n), mul_zero]

-- ============================================================================
-- Section 3: Multi-Base Instantiation on PowerSeries ℚ
-- ============================================================================

/-- Multi-base `MultiDDFieldCtx` on `fracSubfield R` for any finite tuple of nonzero
    rational scales `qs : Fin k → ℚ`. -/
noncomputable def psMultiFieldCtx (R : Subring PS) {k : ℕ} (qs : Fin k → ℚ)
    (hqs : ∀ r, qs r ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ (i : Fin k) (r : PS), r ∈ R → S (qs i) r ∈ R) :
    MultiDDFieldCtx (fracSubfield R) k where
  q i := ⟨ι (PowerSeries.C (qs i)), ι_mem_fracSubfield (hC (qs i))⟩
  hq_ne i := by
    intro h
    have h1 : ι (PowerSeries.C (qs i)) = 0 := congrArg Subtype.val h
    have h2 : PowerSeries.C (qs i) = 0 := ι_injective (h1.trans (map_zero ι).symm)
    have h3 : qs i = 0 := by
      have := congrArg PowerSeries.constantCoeff h2
      simpa using this
    exact hqs i h3
  δ x := ⟨DL x.1, DL_mem_fracSubfield hD x.2⟩
  δ_add x y := Subtype.ext (DL_add x.1 y.1)
  δ_mul x y := Subtype.ext (DL_mul x.1 y.1)
  δ_q i := by
    apply Subtype.ext
    change DL (ι (PowerSeries.C (qs i))) = 0
    rw [DL_ι]
    have hDC : D (PowerSeries.C (qs i)) = 0 := by ext n; simp [D]
    rw [hDC, map_zero]
  σ i :=
    { toFun := fun x => ⟨SL (qs i) (hqs i) x.1, SL_mem_fracSubfield (hqs i) (hS i) x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  σ_injective i := by
    intro x y hxy
    have hval : SL (qs i) (hqs i) x.1 = SL (qs i) (hqs i) y.1 := congrArg Subtype.val hxy
    exact Subtype.ext ((SL (qs i) (hqs i)).injective hval)
  σ_comm i j x := Subtype.ext (SL_comm (qs i) (qs j) (hqs i) (hqs j) x.1)
  σ_q i j := by
    apply Subtype.ext
    change SL (qs i) (hqs i) (ι (PowerSeries.C (qs j))) = ι (PowerSeries.C (qs j))
    rw [SL_ι, S_C_eq]
  δ_σ i x := Subtype.ext (DL_SL (qs i) (hqs i) x.1)

/-- Multi-base `MultiDDModuleCtx` on `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def psMultiModuleCtx (R : Subring PS) {k : ℕ} (qs : Fin k → ℚ)
    (hqs : ∀ r, qs r ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ (i : Fin k) (r : PS), r ∈ R → S (qs i) r ∈ R) :
    MultiDDModuleCtx (psMultiFieldCtx R qs hqs hC hD hS) L where
  D :=
    { toFun := DL
      map_zero' := by
        have h : DL (ι 0) = ι (D 0) := DL_ι 0
        simpa using h
      map_add' := DL_add }
  S i := (SL (qs i) (hqs i)).toAddMonoidHom
  S_comm i j u := SL_comm (qs i) (qs j) (hqs i) (hqs j) u
  D_smul c u := DL_mul c.1 u
  S_smul i c u := map_mul (SL (qs i) (hqs i)) c.1 u
  D_S i u := DL_SL (qs i) (hqs i) u
  one := 1
  D_one := by
    have h : DL (ι 1) = ι (D 1) := DL_ι 1
    have hD1 : D (1 : PS) = 0 := by ext n; simp [D]
    simpa [hD1] using h
  S_one i := map_one (SL (qs i) (hqs i))

/-- Helper: `eval (opS i) u = SL (qs i) u` in `psMultiModuleCtx`. -/
lemma eval_opS_eq {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (i : Fin k) (f : M) :
    mctx.eval (MultiDDModuleCtx.opS i) f = mctx.S i f := by
  rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply]
  unfold MultiDDModuleCtx.SIter
  have hlist : ∀ (l : List (Fin k)), l.Nodup →
      mctx.SIterList (fun s => if s = i then 1 else 0) l f =
        if i ∈ l then mctx.S i f else f := by
    intro l hl
    induction l with
    | nil => simp [MultiDDModuleCtx.SIterList]
    | cons r rs ih =>
      rw [List.nodup_cons] at hl
      simp only [MultiDDModuleCtx.SIterList, ih hl.2, List.mem_cons]
      by_cases hri : r = i
      · subst hri
        have hnot : r ∉ rs := hl.1
        simp [hnot]
      · have hir : i ≠ r := Ne.symm hri
        simp [hri, hir]
  have hmem : i ∈ List.finRange k := List.mem_finRange i
  rw [hlist (List.finRange k) (List.nodup_finRange k)]; simp only [hmem, ↓reduceIte]

/-- Closure of multi-base DD under each generator `S i` (via `multi_left_ore`). -/
theorem isMultiDD_S {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (i : Fin k) {f : M} (hf : mctx.IsMultiDD f) :
    mctx.IsMultiDD (mctx.S i f) := by
  rw [mctx.isMultiDD_iff_isMultiDDHom] at hf ⊢
  rcases hf with ⟨P, hP, hPf⟩
  obtain ⟨U, V, _, hV, hUV⟩ := multi_left_ore ctx hP (MultiDDModuleCtx.opS_ne_zero i)
  refine ⟨V, hV, ?_⟩
  rw [← eval_opS_eq mctx i f, ← mctx.eval_multiOreMul, ← hUV, mctx.eval_multiOreMul, hPf,
      mctx.eval_zero_vec]

-- ============================================================================
-- Section 4: Multi-Base DD Fix-Closure for All Six Target-6 Operators
-- ============================================================================

section MultiBaseFix

variable (R : Subring PS) {k : ℕ} (qs : Fin k → ℚ)
variable (hqs : ∀ r, qs r ≠ 0)
variable (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
variable (hD : ∀ r ∈ R, D r ∈ R)
variable (hS : ∀ (i : Fin k) (r : PS), r ∈ R → S (qs i) r ∈ R)

/-- Multi-base DD predicate for `f : PowerSeries ℚ` over `(R, qs)`. -/
def IsMultiDD_R (f : PS) : Prop :=
  (psMultiModuleCtx R qs hqs hC hD hS).IsMultiDD (ι f)

/-- Elementary basis index `e_r : Fin k → ℕ`. -/
def basisVec (r : Fin k) : Fin k → ℕ := fun s => if s = r then 1 else 0

lemma basisVec_ne_zero (r : Fin k) : basisVec r ≠ (fun _ => 0) := by
  intro h
  have := congrFun h r
  simp [basisVec] at this

/-- Target 6c: Multi-base DD closure under `Fix(f; M_x ∘ S_a)`. -/
theorem isMultiDD_R_fix_Mx_S (hX : PowerSeries.X ∈ R) (r : Fin k) {f g : PS}
    (hg : g = f + Mx (S (qs r) g))
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let xK : fracSubfield R := ⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩
  let P : MultiOreOp (fracSubfield R) k :=
    Finsupp.single (0, fun _ => 0) 1 + Finsupp.single (0, basisVec r) (-xK)
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (0, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : (0, basisVec r) ≠ (0, fun _ => 0) := by
      intro heq; exact basisVec_ne_zero r (congrArg Prod.snd heq)
    simp only [P, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  have heval : mctx.eval P (ι g) = ι f := by
    have h1 : mctx.eval (Finsupp.single (0, fun _ => 0) (1 : fracSubfield R)) (ι g) = ι g := by
      simpa [MultiDDModuleCtx.opConst] using mctx.eval_opConst 1 (ι g)
    have h2 : mctx.eval (Finsupp.single (0, basisVec r) (-xK)) (ι g) =
        -(ι PowerSeries.X * SL (qs r) (hqs r) (ι g)) := by
      have hS1 : mctx.eval (MultiDDModuleCtx.opS r) (ι g) = SL (qs r) (hqs r) (ι g) :=
        eval_opS_eq mctx r (ι g)
      rw [mctx.eval_single, Function.iterate_zero_apply]
      have hSI : mctx.SIter (basisVec r) (ι g) = SL (qs r) (hqs r) (ι g) := by
        have := hS1
        rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply] at this
        exact this
      rw [hSI]
      change (-xK).1 * SL (qs r) (hqs r) (ι g) = _
      simp [xK]
    rw [mctx.eval_add_op, h1, h2, SL_ι]
    have hιg : ι g = ι f + ι PowerSeries.X * ι (S (qs r) g) := by
      conv_lhs => rw [hg]
      simp [Mx, map_add, map_mul]
    rw [hιg]; ring
  exact mctx.isMultiDD_of_eval_op hP (by rw [heval]; exact hf)

/-- Target 6d: Multi-base DD closure under `Fix(f; J ∘ S_a)`. -/
theorem isMultiDD_R_fix_J_S (r : Fin k) {f g : PS}
    (hg : g = f + J (S (qs r) g))
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let P : MultiOreOp (fracSubfield R) k :=
    MultiDDModuleCtx.opD + Finsupp.single (0, basisVec r) (-1)
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (1, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : (0, basisVec r) ≠ (1, fun _ => 0) := by
      intro heq; have := congrArg Prod.fst heq; omega
    simp only [P, MultiDDModuleCtx.opD, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne,
      add_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hDg : D g = D f + S (qs r) g := by
    conv_lhs => rw [hg]
    rw [map_add, D_comp_J]
  have heval : mctx.eval P (ι g) = mctx.D (ι f) := by
    have hSI : mctx.SIter (basisVec r) (ι g) = SL (qs r) (hqs r) (ι g) := by
      have hS1 := eval_opS_eq mctx r (ι g)
      rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply] at hS1
      exact hS1
    rw [mctx.eval_add_op, mctx.eval_opD, mctx.eval_single, Function.iterate_zero_apply, hSI]
    change DL (ι g) + (-1 : fracSubfield R).1 * SL (qs r) (hqs r) (ι g) = DL (ι f)
    rw [DL_ι, DL_ι, SL_ι, hDg, map_add]
    simp
  exact mctx.isMultiDD_of_eval_op hP (by rw [heval]; exact mctx.isMultiDD_D hf)

/-- Target 6e: Multi-base DD closure under `Fix(f; J² ∘ S_a)`. -/
theorem isMultiDD_R_fix_J2_S (r : Fin k) {f g : PS}
    (hg : g = f + J (J (S (qs r) g)))
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let P : MultiOreOp (fracSubfield R) k :=
    Finsupp.single (2, fun _ => 0) 1 + Finsupp.single (0, basisVec r) (-1)
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (2, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne : (0, basisVec r) ≠ (2, fun _ => 0) := by
      intro heq; have := congrArg Prod.fst heq; omega
    simp only [P, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hD2g : D (D g) = D (D f) + S (qs r) g := by
    conv_lhs => rw [hg]
    rw [map_add, D_comp_J, map_add, D_comp_J]
  have heval : mctx.eval P (ι g) = mctx.D (mctx.D (ι f)) := by
    have hSI0 : mctx.SIter (fun _ => 0) (ι g) = ι g := by
      unfold MultiDDModuleCtx.SIter
      have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (ι g) = ι g := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp only [MultiDDModuleCtx.SIterList, Function.iterate_zero_apply, ih]
      exact this (List.finRange k)
    have hSI : mctx.SIter (basisVec r) (ι g) = SL (qs r) (hqs r) (ι g) := by
      have hS1 := eval_opS_eq mctx r (ι g)
      rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply] at hS1
      exact hS1
    rw [mctx.eval_add_op, mctx.eval_single, mctx.eval_single, hSI0, hSI,
        one_smul, Function.iterate_zero_apply]
    change DL (DL (ι g)) + (-1 : fracSubfield R).1 * SL (qs r) (hqs r) (ι g) = DL (DL (ι f))
    rw [DL_ι, DL_ι, DL_ι, DL_ι, SL_ι, hD2g, map_add]
    simp
  exact mctx.isMultiDD_of_eval_op hP (by rw [heval]; exact mctx.isMultiDD_D (mctx.isMultiDD_D hf))

/-- Target 6f: Multi-base DD closure under `Fix(f; H ∘ J)`. -/
theorem isMultiDD_R_fix_H_J (hX : PowerSeries.X ∈ R) {f g : PS}
    (hg : g = f + H (J g))
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let xK : fracSubfield R := ⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩
  let P : MultiOreOp (fracSubfield R) k :=
    Finsupp.single (2, fun _ => 0) xK + MultiDDModuleCtx.opD + Finsupp.single (0, fun _ => 0) (-1)
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (1, fun _ => 0) = 0 := by rw [h0]; rfl
    have hne1 : (2, fun _ : Fin k => 0) ≠ (1, fun _ => 0) := by
      intro heq; have := congrArg Prod.fst heq; omega
    have hne2 : (0, fun _ : Fin k => 0) ≠ (1, fun _ => 0) := by
      intro heq; have := congrArg Prod.fst heq; omega
    simp only [P, MultiDDModuleCtx.opD, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
      hne1, hne2, zero_add, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hDMxD : D (Mx (D g)) = D (Mx (D f)) + g := by
    have h1 : Mx (D g) = Mx (D f) + J g := by
      conv_lhs => rw [hg]
      rw [map_add, Mx, mul_add]
      change Mx (D f) + Mx (D (H (J g))) = Mx (D f) + J g
      rw [Mx_comp_D_comp_H]
      have hc0 : PowerSeries.constantCoeff (J g) = 0 := by simp [J]
      rw [hc0, map_zero, sub_zero]
    rw [h1, map_add, D_comp_J]
  have hleib : D (Mx (D g)) = PowerSeries.X * D (D g) + D g := by
    rw [Mx, D_mul]
    have hDX : D (PowerSeries.X : PS) = 1 := by ext n; cases n <;> simp [D]
    rw [hDX, one_mul, add_comm]
  have hSI0 : mctx.SIter (fun _ => 0) (ι g) = ι g := by
    unfold MultiDDModuleCtx.SIter
    have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (ι g) = ι g := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [MultiDDModuleCtx.SIterList, Function.iterate_zero_apply, ih]
    exact this (List.finRange k)
  have heval : mctx.eval P (ι g) = mctx.D (xK • mctx.D (ι f)) := by
    rw [mctx.eval_add_op, mctx.eval_add_op, mctx.eval_single, mctx.eval_opD, mctx.eval_single,
        hSI0, Function.iterate_zero_apply]
    change xK.1 * DL (DL (ι g)) + DL (ι g) + (-1 : fracSubfield R).1 * ι g =
      DL (xK.1 * DL (ι f))
    have hLHS : xK.1 * DL (DL (ι g)) + DL (ι g) = ι (D (Mx (D g))) := by
      rw [hleib, map_add, map_mul, DL_ι, DL_ι]
    have hRHS : DL (xK.1 * DL (ι f)) = ι (D (Mx (D f))) := by
      rw [DL_ι, ← map_mul, DL_ι]
      rfl
    rw [hLHS, hRHS, hDMxD, map_add]
    simp
  exact mctx.isMultiDD_of_eval_op hP
    (by rw [heval]; exact mctx.isMultiDD_D (mctx.isMultiDD_smul xK (mctx.isMultiDD_D hf)))

/-- Target 6g: Multi-base DD closure under `Fix(f; J_q)`. -/
theorem isMultiDD_R_fix_Jq (hX : PowerSeries.X ∈ R) (r : Fin k)
    (hqn : ∀ n : ℕ, (qs r) ^ (n + 1) ≠ 1)
    {f g : PS} (hg : g = f + Jq (qs r) g)
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let xK : fracSubfield R := ⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩
  let qK : fracSubfield R := ⟨ι (PowerSeries.C (qs r)), ι_mem_fracSubfield (hC (qs r))⟩
  let c0 : fracSubfield R := 1 - (1 - qK) * xK
  let P : MultiOreOp (fracSubfield R) k :=
    Finsupp.single (0, fun _ => 0) c0 + Finsupp.single (0, basisVec r) (-1)
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (0, basisVec r) = 0 := by rw [h0]; rfl
    have hne : (0, fun _ : Fin k => 0) ≠ (0, basisVec r) := by
      intro heq; exact basisVec_ne_zero r (congrArg Prod.snd heq).symm
    simp only [P, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne, zero_add] at hcoeff
    exact neg_ne_zero.mpr one_ne_zero hcoeff
  have hIsubS : g - S (qs r) g = (f - S (qs r) f) + PowerSeries.C (1 - qs r) * Mx g := by
    have hJq := I_sub_S_comp_Jq hqn g
    rw [PowerSeries.smul_eq_C_mul] at hJq
    conv_lhs => rw [hg]
    rw [map_add]
    calc
      f + Jq (qs r) g - (S (qs r) f + S (qs r) (Jq (qs r) g))
          = (f - S (qs r) f) + (Jq (qs r) g - S (qs r) (Jq (qs r) g)) := by ring
      _ = (f - S (qs r) f) + PowerSeries.C (1 - qs r) * Mx g := by rw [hJq]
  have heval : mctx.eval P (ι g) = ι f - mctx.S r (ι f) := by
    have hSI0 : mctx.SIter (fun _ => 0) (ι g) = ι g := by
      unfold MultiDDModuleCtx.SIter
      have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (ι g) = ι g := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp only [MultiDDModuleCtx.SIterList, Function.iterate_zero_apply, ih]
      exact this (List.finRange k)
    have hSI : mctx.SIter (basisVec r) (ι g) = SL (qs r) (hqs r) (ι g) := by
      have hS1 := eval_opS_eq mctx r (ι g)
      rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply] at hS1
      exact hS1
    rw [mctx.eval_add_op, mctx.eval_single, mctx.eval_single, hSI0, hSI,
        Function.iterate_zero_apply, Function.iterate_zero_apply]
    change c0.1 * ι g + (-1 : fracSubfield R).1 * SL (qs r) (hqs r) (ι g) =
      ι f - SL (qs r) (hqs r) (ι f)
    rw [SL_ι, SL_ι]
    have h1 : ι g - ι (S (qs r) g) =
        (ι f - ι (S (qs r) f)) + (1 - ι (PowerSeries.C (qs r))) * (ι PowerSeries.X * ι g) := by
      have h := congrArg ι hIsubS
      simp only [map_sub, map_add, map_mul, Mx, map_one] at h
      exact h
    have hc0 : c0.1 = 1 - (1 - ι (PowerSeries.C (qs r))) * ι PowerSeries.X := rfl
    rw [hc0]
    have hneg1 : (-1 : fracSubfield R).1 = -1 := rfl
    rw [hneg1]
    linear_combination h1
  exact mctx.isMultiDD_of_eval_op hP
    (by rw [heval]; exact mctx.isMultiDD_sub hf (isMultiDD_S mctx r hf))

/-- Target 6h: Multi-base DD closure under `Fix(f; J + J_q)`. -/
theorem isMultiDD_R_fix_J_add_Jq (hX : PowerSeries.X ∈ R) (r : Fin k)
    (hqn : ∀ n : ℕ, (qs r) ^ (n + 1) ≠ 1)
    {f g : PS} (hg : g = f + J g + Jq (qs r) g)
    (hf : IsMultiDD_R R qs hqs hC hD hS f) :
    IsMultiDD_R R qs hqs hC hD hS g := by
  let mctx := psMultiModuleCtx R qs hqs hC hD hS
  let xK : fracSubfield R := ⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩
  let qK : fracSubfield R := ⟨ι (PowerSeries.C (qs r)), ι_mem_fracSubfield (hC (qs r))⟩
  let P : MultiOreOp (fracSubfield R) k :=
    Finsupp.single (1, fun _ => 0) (1 - (1 - qK) * xK) +
    Finsupp.single (1, basisVec r) (-1) +
    Finsupp.single (0, fun _ => 0) (qK - 2) +
    Finsupp.single (0, basisVec r) qK
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff : P (1, basisVec r) = 0 := by rw [h0]; rfl
    have hne1 : (1, fun _ : Fin k => 0) ≠ (1, basisVec r) := by
      intro heq; exact basisVec_ne_zero r (congrArg Prod.snd heq).symm
    have hne2 : (0, fun _ : Fin k => 0) ≠ (1, basisVec r) := by
      intro heq; have := congrArg Prod.fst heq; omega
    have hne3 : (0, basisVec r) ≠ (1, basisVec r) := by
      intro heq; have := congrArg Prod.fst heq; omega
    simp only [P, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne1, hne2, hne3,
      zero_add, add_zero] at hcoeff
    exact neg_ne_zero.mpr one_ne_zero hcoeff
  have hIsubS : g - S (qs r) g =
      (f - S (qs r) f) + (J g - S (qs r) (J g)) + PowerSeries.C (1 - qs r) * Mx g := by
    have hJq := I_sub_S_comp_Jq hqn g
    rw [PowerSeries.smul_eq_C_mul] at hJq
    conv_lhs => rw [hg]
    rw [map_add, map_add]
    calc
      f + J g + Jq (qs r) g - (S (qs r) f + S (qs r) (J g) + S (qs r) (Jq (qs r) g))
          = (f - S (qs r) f) + (J g - S (qs r) (J g)) + (Jq (qs r) g - S (qs r) (Jq (qs r) g)) := by ring
      _ = (f - S (qs r) f) + (J g - S (qs r) (J g)) + PowerSeries.C (1 - qs r) * Mx g := by rw [hJq]
  have hD_eq : D g - D (S (qs r) g) =
      D (f - S (qs r) f) + (g - PowerSeries.C (qs r) * S (qs r) g) +
        PowerSeries.C (1 - qs r) * (g + PowerSeries.X * D g) := by
    have hD1 := congrArg D hIsubS
    have hDC : D (PowerSeries.C (1 - qs r)) = 0 := by ext n; simp [D]
    have hDX : D (PowerSeries.X : PS) = 1 := by ext n; cases n <;> simp [D]
    have hDMx : D (PowerSeries.C (1 - qs r) * Mx g) =
        PowerSeries.C (1 - qs r) * (g + PowerSeries.X * D g) := by
      rw [Mx, D_mul, hDC, zero_mul, zero_add, D_mul, hDX, one_mul]
    rw [map_add, hDMx] at hD1
    simp only [map_add, map_sub, D_comp_J, D_comp_S, PowerSeries.smul_eq_C_mul] at hD1 ⊢
    exact hD1
  have hSI0 : mctx.SIter (fun _ => 0) (ι g) = ι g := by
    unfold MultiDDModuleCtx.SIter
    have : ∀ l : List (Fin k), mctx.SIterList (fun _ => 0) l (ι g) = ι g := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [MultiDDModuleCtx.SIterList, Function.iterate_zero_apply, ih]
    exact this (List.finRange k)
  have hSI : mctx.SIter (basisVec r) (ι g) = SL (qs r) (hqs r) (ι g) := by
    have hS1 := eval_opS_eq mctx r (ι g)
    rw [MultiDDModuleCtx.opS, mctx.eval_single, one_smul, Function.iterate_zero_apply] at hS1
    exact hS1
  have heval : mctx.eval P (ι g) = mctx.D (ι f - mctx.S r (ι f)) := by
    rw [mctx.eval_add_op, mctx.eval_add_op, mctx.eval_add_op,
        mctx.eval_single, mctx.eval_single, mctx.eval_single, mctx.eval_single,
        hSI0, hSI]
    simp only [Function.iterate_one, Function.iterate_zero_apply]
    change (1 - (1 - qK.1) * xK.1) * DL (ι g) + (-1 : L) * DL (SL (qs r) (hqs r) (ι g)) +
        (qK.1 - 2) * ι g + qK.1 * SL (qs r) (hqs r) (ι g) =
      DL (ι f - SL (qs r) (hqs r) (ι f))
    rw [SL_ι, SL_ι, DL_ι, DL_ι, ← map_sub, DL_ι]
    have h := congrArg ι hD_eq
    simp only [map_sub, map_add, map_mul, map_one] at h ⊢
    have hx : xK.1 = ι PowerSeries.X := rfl
    have hq : qK.1 = ι (PowerSeries.C (qs r)) := rfl
    rw [hx, hq]
    linear_combination h
  exact mctx.isMultiDD_of_eval_op hP
    (by rw [heval]; exact mctx.isMultiDD_D (mctx.isMultiDD_sub hf (isMultiDD_S mctx r hf)))

end MultiBaseFix

-- ============================================================================
-- Section 5: Concrete Instantiation on Exponential-Polynomial Ring
-- ============================================================================

/-- Multi-base DD predicate over `ℚ[x, {e^{ρx} : ρ ∈ ℚ}]` for any finite tuple of
    nonzero rational scales `qs : Fin k → ℚ`. -/
def IsExpPolyMultiDD {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (f : PS) : Prop :=
  IsMultiDD_R expPolySubring qs hqs C_mem_expPolySubring D_mem_expPolySubring
    (fun i r hr => S_mem_expPolySubring (qs i) r hr) f

theorem expPolyMultiDD_fix_Mx_S {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (r : Fin k)
    {f g : PS} (hg : g = f + Mx (S (qs r) g)) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_Mx_S expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) X_mem_expPolySubring r hg hf

theorem expPolyMultiDD_fix_J_S {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (r : Fin k)
    {f g : PS} (hg : g = f + J (S (qs r) g)) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_J_S expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) r hg hf

theorem expPolyMultiDD_fix_J2_S {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (r : Fin k)
    {f g : PS} (hg : g = f + J (J (S (qs r) g))) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_J2_S expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) r hg hf

theorem expPolyMultiDD_fix_H_J {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0)
    {f g : PS} (hg : g = f + H (J g)) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_H_J expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) X_mem_expPolySubring hg hf

theorem expPolyMultiDD_fix_Jq {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (r : Fin k)
    (hqn : ∀ n : ℕ, (qs r) ^ (n + 1) ≠ 1)
    {f g : PS} (hg : g = f + Jq (qs r) g) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_Jq expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) X_mem_expPolySubring r hqn hg hf

theorem expPolyMultiDD_fix_J_add_Jq {k : ℕ} (qs : Fin k → ℚ) (hqs : ∀ r, qs r ≠ 0) (r : Fin k)
    (hqn : ∀ n : ℕ, (qs r) ^ (n + 1) ≠ 1)
    {f g : PS} (hg : g = f + J g + Jq (qs r) g) (hf : IsExpPolyMultiDD qs hqs f) :
    IsExpPolyMultiDD qs hqs g :=
  isMultiDD_R_fix_J_add_Jq expPolySubring qs hqs C_mem_expPolySubring
    D_mem_expPolySubring (fun i s hs => S_mem_expPolySubring (qs i) s hs) X_mem_expPolySubring r hqn hg hf

end OreLean
