import Mathlib
import OperatorMapStage10DD
import DDClosurePowerSeries
import MultiBaseOre
import MultiBaseFixClosure
import ConstantTwistInstantiations

/-!
# Algebraic Core of the Hauptmodul Bridge (Lean 4)

Formalizes the three algebraic pillars of bridging the modular obstruction:
1. **Invariant-coordinate quotient**: If a coordinate `t : X → Y` is invariant under a
   group action `G ↷ X` (e.g. `PSL₂(ℤ)` acting on `ℍ` with Hauptmodul `j` or `λ`),
   then every function `F = f ∘ t` is `G`-invariant; the group-substitution operators
   `σ_g` act as the identity on `F`, every twisted difference `σ_g - 1` annihilates `F`,
   and the group-algebra action collapses through the augmentation `ε : K[G] → K`.
2. **Chain-rule equivalence of D-finiteness**: On a differential field `(K, δ)` acting on
   a differential module `(M, D)`, scaling the derivation by any unit `w ∈ Kˣ`
   (representing `w = dt/dτ`) defines a new derivation `δ' = w • δ` and compatible module
   derivation `D' = w • D`. We prove that `f ∈ M` is annihilated by a nonzero linear
   differential operator in `K⟨D⟩` if and only if it is annihilated by a nonzero linear
   differential operator in `K⟨D'⟩` (of the same order).
3. **Concrete modular Picard–Fuchs instances in `OreGeneral.IsDFinite`**:
   - Level-4 Jacobi modular form `θ₃²(λ) = ₂F₁(1/2, 1/2; 1; λ) = ∑ (C(2n,n)/4ⁿ)² xⁿ`
     satisfies `4x(1-x)y'' + 4(1-2x)y' - y = 0` and is D-finite (`IsDFinite`).
   - Level-1 modular form `E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t)`
     satisfies `144t(1-t)y'' + (144-216t)y' - 5y = 0` and is D-finite (`IsDFinite`).

Zero `sorry`, standard axioms only.
-/

open scoped BigOperators Classical
open OperatorMapStage10DD Stage11DDPowerSeries MultiBaseOre OreLean OreGeneral

namespace ModularBridge

-- ============================================================================
-- Part A: Invariant-Coordinate Quotient (Group Action Disappears)
-- ============================================================================

section InvariantCoordinate

variable {G X Y K : Type*} [Group G] [MulAction G X]

/-- A coordinate map `t : X → Y` is `G`-invariant if `t (g • x) = t x` for all `g, x`. -/
def IsGroupInvariant (t : X → Y) : Prop :=
  ∀ g : G, ∀ x : X, t (g • x) = t x

/-- The substitution operator `σ_g` on functions `X → K`: `(substOp g F) x = F (g • x)`. -/
def substOp (g : G) (F : X → K) : X → K :=
  fun x => F (g • x)

/-- If `t : X → Y` is `G`-invariant, then every function `f ∘ t` factoring through `t`
    is fixed by every substitution operator `σ_g`. -/
theorem substOp_comp_invariant {t : X → Y} (ht : IsGroupInvariant (G := G) t)
    (f : Y → K) (g : G) :
    substOp g (f ∘ t) = f ∘ t := by
  funext x
  simp [substOp, ht g x]

/-- Every twisted difference operator `σ_g - 1` annihilates every function `f ∘ t`
    factoring through a `G`-invariant coordinate `t`. -/
theorem substOp_sub_id_comp_invariant [CommRing K] {t : X → Y} (ht : IsGroupInvariant (G := G) t)
    (f : Y → K) (g : G) :
    substOp g (f ∘ t) - (f ∘ t) = 0 := by
  rw [substOp_comp_invariant ht f g, sub_self]

/-- Any finite `K`-linear combination `∑ c_i σ_{g_i}` in the group algebra `K[G]`
    acts on `f ∘ t` as scalar multiplication by its augmentation `∑ c_i`. -/
theorem groupAlgebra_action_collapses [CommRing K] {ι : Type*} (s : Finset ι)
    (c : ι → K) (g : ι → G) {t : X → Y} (ht : IsGroupInvariant (G := G) t) (f : Y → K) :
    (fun x => ∑ i ∈ s, c i * substOp (g i) (f ∘ t) x) =
    (fun x => (∑ i ∈ s, c i) * (f ∘ t) x) := by
  funext x
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [substOp_comp_invariant ht f (g i)]

/-- On the subspace of functions factoring through `t`, any two group-substitution
    operators `σ_g` and `σ_h` commute (even when `G` is non-abelian, e.g. `PSL₂(ℤ)`). -/
theorem substOp_comm_on_invariant {t : X → Y} (ht : IsGroupInvariant (G := G) t)
    (f : Y → K) (g h : G) :
    substOp g (substOp h (f ∘ t)) = substOp h (substOp g (f ∘ t)) := by
  rw [substOp_comp_invariant ht f h, substOp_comp_invariant ht f g,
      substOp_comp_invariant ht f h]

end InvariantCoordinate

-- ============================================================================
-- Part B: Chain-Rule Equivalence of D-Finiteness under Derivation Rescaling
-- ============================================================================

section ChainRule

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A differential module `(M, D)` over a differential field `(K, δ)`. -/
structure DiffMod (K M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  δ : K → K
  δ_add : ∀ a b, δ (a + b) = δ a + δ b
  δ_mul : ∀ a b, δ (a * b) = δ a * b + a * δ b
  D : M → M
  D_add : ∀ f g, D (f + g) = D f + D g
  D_smul : ∀ (a : K) (f : M), D (a • f) = δ a • f + a • D f

/-- Rescaling a derivation by a nonzero element `w ∈ K` (representing `w = dt/dτ`,
    i.e. `D_τ = w · D_t`) yields a new differential module structure on `(K, M)`. -/
def DiffMod.rescale (dm : DiffMod K M) (w : K) : DiffMod K M where
  δ a := w * dm.δ a
  δ_add a b := by rw [dm.δ_add, mul_add]
  δ_mul a b := by rw [dm.δ_mul]; ring
  D f := w • dm.D f
  D_add f g := by rw [dm.D_add, smul_add]
  D_smul a f := by rw [dm.D_smul, smul_add, smul_smul, smul_smul, mul_comm w a, ← smul_smul a w (dm.D f)]

/-- Rescaling by `w` then by `w⁻¹` (for `w ≠ 0`) recovers the original differential module. -/
theorem DiffMod.rescale_inv_cancel (dm : DiffMod K M) {w : K} (hw : w ≠ 0) :
    (dm.rescale w).rescale w⁻¹ = dm := by
  cases dm with
  | mk δ δa δm D Da Ds =>
    simp only [DiffMod.rescale]
    congr 1
    · funext a; rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    · funext f; rw [smul_smul, inv_mul_cancel₀ hw, one_smul]

/-- An element `f ∈ M` is linearly D-finite of order `≤ n` in `dm` if there exist
    coefficients `c : Fin (n + 1) → K`, not all zero, such that `∑ c_j • D^j f = 0`. -/
def DiffMod.IsLinearDFinite (dm : DiffMod K M) (f : M) : Prop :=
  ∃ (n : ℕ) (c : Fin (n + 1) → K), (∃ j, c j ≠ 0) ∧
    (∑ j : Fin (n + 1), c j • (dm.D^[j.1] f)) = 0

/-- Exact chain-rule triangular expansion: for any `dm` and any `w ∈ K`, every iterate
    `(w • D)^j f` is a `K`-linear combination of `D^0 f, …, D^j f` with leading
    coefficient `w^j`. -/
theorem DiffMod.rescale_iterate_expand (dm : DiffMod K M) (w : K) :
    ∀ n : ℕ, ∃ a : ℕ → K, a n = w ^ n ∧
      ∀ f : M, (dm.rescale w).D^[n] f = ∑ j ∈ Finset.range (n + 1), a j • (dm.D^[j] f) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => 1, by simp, fun f => by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, han, hsum⟩
    let b : ℕ → K := fun j =>
      (if j ≤ n then w * dm.δ (a j) else 0) +
      (if 1 ≤ j ∧ j ≤ n + 1 then w * a (j - 1) else 0)
    refine ⟨b, ?_, ?_⟩
    · simp [b, han, pow_succ']
    · intro f
      rw [Function.iterate_succ_apply', hsum f]
      change w • dm.D (∑ j ∈ Finset.range (n + 1), a j • dm.D^[j] f) = _
      have hDsum : ∀ (s : Finset ℕ) (g : ℕ → M),
          dm.D (∑ j ∈ s, g j) = ∑ j ∈ s, dm.D (g j) := by
        intro s g
        refine Finset.induction_on s ?_ ?_
        · have h0 : dm.D 0 + dm.D 0 = dm.D 0 + 0 := by
            rw [← dm.D_add, add_zero, add_zero]
          simpa using add_left_cancel h0
        · intro k s' hk ihs
          rw [Finset.sum_insert hk, dm.D_add, Finset.sum_insert hk, ihs]
      rw [hDsum, Finset.smul_sum]
      have hterm : ∑ j ∈ Finset.range (n + 1), w • dm.D (a j • dm.D^[j] f) =
          (∑ j ∈ Finset.range (n + 1), (w * dm.δ (a j)) • dm.D^[j] f) +
          (∑ j ∈ Finset.range (n + 1), (w * a j) • dm.D^[j + 1] f) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dm.D_smul, smul_add, smul_smul, smul_smul, Function.iterate_succ_apply']
      rw [hterm]
      have h1 : ∑ j ∈ Finset.range (n + 1), (w * dm.δ (a j)) • dm.D^[j] f =
          ∑ j ∈ Finset.range (n + 2), (if j ≤ n then w * dm.δ (a j) else 0) • dm.D^[j] f := by
        symm
        rw [Finset.sum_range_succ]
        have hzero : (if n + 1 ≤ n then w * dm.δ (a (n + 1)) else 0) • dm.D^[n + 1] f = 0 := by
          simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hjn]
      have h2 : ∑ j ∈ Finset.range (n + 1), (w * a j) • dm.D^[j + 1] f =
          ∑ j ∈ Finset.range (n + 2),
            (if 1 ≤ j ∧ j ≤ n + 1 then w * a (j - 1) else 0) • dm.D^[j] f := by
        symm
        rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0 ∧ 0 ≤ n + 1) by omega, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ n + 1 := ⟨Nat.succ_le_succ (Nat.zero_le j), Nat.succ_le_succ hjn⟩
        simp [hcond]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul]

/-- **Chain-rule forward preservation**: if `f` is D-finite for `dm.rescale w` (with `w ≠ 0`),
    then `f` is D-finite for `dm`. -/
theorem DiffMod.isLinearDFinite_of_rescale (dm : DiffMod K M) {w : K} (hw : w ≠ 0) {f : M}
    (hf : (dm.rescale w).IsLinearDFinite f) : dm.IsLinearDFinite f := by
  rcases hf with ⟨n, c, ⟨j0, hj0⟩, hzero⟩
  have hne : (Finset.univ.filter (fun j : Fin (n + 1) => c j ≠ 0)).Nonempty :=
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  let S := Finset.univ.filter (fun j : Fin (n + 1) => c j ≠ 0)
  let mFin := S.max' hne
  have hmFin_mem : mFin ∈ S := Finset.max'_mem S hne
  have hcm : c mFin ≠ 0 := (Finset.mem_filter.mp hmFin_mem).2
  have hmax : ∀ j : Fin (n + 1), mFin < j → c j = 0 := by
    intro j hj
    by_contra hcj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
    exact not_le_of_gt hj (Finset.le_max' S j hjS)
  choose a ha_lead ha_sum using dm.rescale_iterate_expand w
  let d : Fin (n + 1) → K := fun r =>
    ∑ k : Fin (n + 1), if r.1 ≤ k.1 then c k * a k.1 r.1 else 0
  refine ⟨n, d, ?_, ?_⟩
  · refine ⟨mFin, ?_⟩
    have hd_m : d mFin = c mFin * w ^ mFin.1 := by
      dsimp only [d]
      rw [Finset.sum_eq_single mFin]
      · simp [ha_lead]
      · intro k _ hkm
        by_cases hle : mFin.1 ≤ k.1
        · have hlt : mFin < k := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr hle) (Ne.symm hkm)
          simp [hle, hmax k hlt]
        · simp [hle]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hd_m]
    exact mul_ne_zero hcm (pow_ne_zero _ hw)
  · have hswap : ∑ r : Fin (n + 1), d r • dm.D^[r.1] f =
        ∑ k : Fin (n + 1), c k • (dm.rescale w).D^[k.1] f := by
      calc ∑ r : Fin (n + 1), d r • dm.D^[r.1] f
          = ∑ r : Fin (n + 1), ∑ k : Fin (n + 1),
              (if r.1 ≤ k.1 then c k * a k.1 r.1 else 0) • dm.D^[r.1] f := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [d]; rw [Finset.sum_smul]
        _ = ∑ k : Fin (n + 1), ∑ r : Fin (n + 1),
              (if r.1 ≤ k.1 then c k * a k.1 r.1 else 0) • dm.D^[r.1] f :=
            Finset.sum_comm
        _ = ∑ k : Fin (n + 1), c k • (dm.rescale w).D^[k.1] f := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ha_sum k.1 f, Finset.smul_sum]
            have hfilt : ∑ r : Fin (n + 1),
                (if r.1 ≤ k.1 then c k * a k.1 r.1 else 0) • dm.D^[r.1] f =
                ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.1 ≤ k.1),
                  c k • (a k.1 r.1 • dm.D^[r.1] f) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.1 ≤ k.1 <;> simp [hr, smul_smul]
            rw [hfilt]
            refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
            · intro r hr
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
            · intro r1 _ r2 _ h; exact Fin.ext h
            · intro j hj
              have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact ⟨⟨j, lt_of_le_of_lt hjk k.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
            · intro r _; rfl
    rw [hswap, hzero]

/-- **Chain-rule equivalence of D-finiteness**: for any nonzero `w ∈ K` (e.g. `w = θ_q t`),
    `f` is D-finite with respect to `D_t` if and only if it is D-finite with respect to
    `D_τ = w · D_t`. -/
theorem DiffMod.isLinearDFinite_rescale_iff (dm : DiffMod K M) {w : K} (hw : w ≠ 0) (f : M) :
    (dm.rescale w).IsLinearDFinite f ↔ dm.IsLinearDFinite f := by
  constructor
  · exact dm.isLinearDFinite_of_rescale hw
  · intro hf
    have hinv : w⁻¹ ≠ 0 := inv_ne_zero hw
    have h := (dm.rescale w).isLinearDFinite_of_rescale (f := f) hinv
    rw [dm.rescale_inv_cancel hw] at h
    exact h hf

end ChainRule

-- ============================================================================
-- Part C: Concrete Modular Picard–Fuchs Instances in OreGeneral.IsDFinite
-- ============================================================================

section ModularPicardFuchs

private lemma eval_smul_op' {K : Type*} [Field K] {k : ℕ} {ctx : MultiDDFieldCtx K k}
    {M : Type*} [AddCommGroup M] [Module K M] (mctx : MultiDDModuleCtx ctx M)
    (c : K) (P : MultiOreOp K k) (f : M) : mctx.eval (c • P) f = c • mctx.eval P f := by
  by_cases hc : c = 0
  · subst hc; simp [mctx.eval_zero_op]
  · unfold MultiDDModuleCtx.eval
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_smul_eq hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => by simp [smul_smul]

/-- Helper: pure differential monomial `D^m` in `MultiOreOp (fracSubfield polySubring) 0`. -/
noncomputable def opDPow (m : ℕ) : MultiOreOp (fracSubfield polySubring) 0 :=
  Finsupp.single (m, fun _ => 0) 1

private lemma eval_opDPow (m : ℕ) (f : L) :
    dfiniteModuleCtx.eval (opDPow m) f = DL^[m] f := by
  unfold MultiDDModuleCtx.eval opDPow
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_smul]
  have hS : dfiniteModuleCtx.SIter (fun _ : Fin 0 => 0) f = f := by
    simp [MultiDDModuleCtx.SIter, MultiDDModuleCtx.SIterList]
  rw [hS]
  rfl

private lemma DL_iterate_ι (m : ℕ) (f : PS) : DL^[m] (ι f) = ι (D^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' DL m (ι f), ih, DL_ι,
        Function.iterate_succ_apply' D m f]

/-- Embed any `p ∈ polySubring` into the base field `fracSubfield polySubring`. -/
noncomputable def polyElem (p : PS) (hp : p ∈ polySubring) : fracSubfield polySubring :=
  ⟨ι p, ι_mem_fracSubfield hp⟩

private lemma polyElem_smul_ι (p : PS) (hp : p ∈ polySubring) (f : PS) :
    polyElem p hp • ι f = ι (p * f) := by
  simp [polyElem, Subfield.smul_def, map_mul]

private lemma C_poly (q : ℚ) : PowerSeries.C q ∈ polySubring := C_mem_polySubring q
private lemma X_poly : (PowerSeries.X : PS) ∈ polySubring := X_mem_polySubring

/-- Build a 2nd-order differential operator `a₂ D² + a₁ D + a₀` in `dfiniteModuleCtx`
    from polynomials `a₂, a₁, a₀ ∈ polySubring`, and prove it is nonzero whenever `a₂ ≠ 0`. -/
noncomputable def order2Op (a2 a1 a0 : fracSubfield polySubring) :
    MultiOreOp (fracSubfield polySubring) 0 :=
  a2 • opDPow 2 + a1 • opDPow 1 + a0 • opDPow 0

private lemma order2Op_ne_zero {a2 a1 a0 : fracSubfield polySubring} (ha2 : a2 ≠ 0) :
    order2Op a2 a1 a0 ≠ 0 := by
  intro h0
  have hval := congrArg (fun T : MultiOreOp (fracSubfield polySubring) 0 =>
    T (2, fun _ => 0)) h0
  have hne1 : ((1, fun _ : Fin 0 => 0) : MultiIdx 0) ≠ (2, fun _ => 0) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  have hne0 : ((0, fun _ : Fin 0 => 0) : MultiIdx 0) ≠ (2, fun _ => 0) := by
    intro h; have := congrArg Prod.fst h; norm_num at this
  simp only [order2Op, opDPow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, ite_true, ite_eq_right_iff.mpr (fun h => (hne1 h).elim),
    ite_eq_right_iff.mpr (fun h => (hne0 h).elim), mul_one, mul_zero, add_zero,
    Finsupp.zero_apply] at hval
  exact ha2 hval

private lemma eval_order2Op (a2 a1 a0 : PS)
    (h2 : a2 ∈ polySubring) (h1 : a1 ∈ polySubring) (h0 : a0 ∈ polySubring) (f : PS) :
    dfiniteModuleCtx.eval
      (order2Op (polyElem a2 h2) (polyElem a1 h1) (polyElem a0 h0)) (ι f) =
    ι (a2 * D (D f) + a1 * D f + a0 * f) := by
  simp only [order2Op]
  rw [dfiniteModuleCtx.eval_add_op, dfiniteModuleCtx.eval_add_op,
      eval_smul_op', eval_smul_op', eval_smul_op',
      eval_opDPow, eval_opDPow, eval_opDPow,
      DL_iterate_ι 2, DL_iterate_ι 1, DL_iterate_ι 0]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [polyElem_smul_ι, polyElem_smul_ι, polyElem_smul_ι, ← map_add, ← map_add]

private lemma coeff_X_mul_zero (f : PS) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]; simp

private lemma coeff_X_mul_succ (f : PS) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, n)]
  · simp
  · intro p hp hne
    have hsum : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ 1 := by intro h1; apply hne; exact Prod.ext h1 (by omega)
    simp [PowerSeries.coeff_X, hp1]
  · intro hmem; exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : 1 + n = n + 1))).elim

private lemma coeff_D_eq (f : PS) (n : ℕ) :
    PowerSeries.coeff n (D f) = ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) f := by
  rw [D, PowerSeries.coeff_derivative]; ring

private lemma coeff_DD_eq (f : PS) (n : ℕ) :
    PowerSeries.coeff n (D (D f)) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * PowerSeries.coeff (n + 2) f := by
  rw [coeff_D_eq, coeff_D_eq]; push_cast; ring

-- ---- Concrete Instance 1: Level-4 Jacobi θ₃²(λ) = ₂F₁(1/2, 1/2; 1; λ) ----

/-- Exact rational coefficients of `₂F₁(1/2, 1/2; 1; x) = ∑ ((2n choose n)/4ⁿ)² xⁿ`. -/
def theta3SqCoeff (n : ℕ) : ℚ :=
  ((Nat.choose (2 * n) n : ℚ) / (4 : ℚ) ^ n) ^ 2

/-- Formal power series `θ₃²(λ) = ₂F₁(1/2, 1/2; 1; λ) ∈ ℚ[[x]]`. -/
noncomputable def theta3SqSeries : PS :=
  PowerSeries.mk theta3SqCoeff

/-- Exact coefficient recurrence: `4 (n + 1)² a_{n+1} = (2n + 1)² a_n`. -/
theorem theta3SqCoeff_recurrence (n : ℕ) :
    4 * ((n : ℚ) + 1) ^ 2 * theta3SqCoeff (n + 1) =
    (2 * (n : ℚ) + 1) ^ 2 * theta3SqCoeff n := by
  have hbinom : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
      2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    have hf0 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
    have hsub0 : 2 * n - n = n := by omega
    rw [hsub1] at hf1
    rw [hsub0] at hf0
    have h2n2 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hn1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
    have hmul : ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * ((n + 1) * n.factorial * n.factorial) =
        (2 * (2 * n + 1) * Nat.choose (2 * n) n) * ((n + 1) * n.factorial * n.factorial) := by
      calc ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * ((n + 1) * n.factorial * n.factorial)
          = Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * n.factorial) * ((n + 1) * n.factorial) := by ring
        _ = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial := by rw [hn1]
        _ = (2 * (n + 1)).factorial := hf1
        _ = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := h2n2
        _ = (2 * n + 2) * (2 * n + 1) * (Nat.choose (2 * n) n * n.factorial * n.factorial) := by rw [hf0]
        _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) * ((n + 1) * n.factorial * n.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hq : ((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by
    exact_mod_cast hbinom
  unfold theta3SqCoeff
  have h4n : (4 : ℚ) ^ (n + 1) = 4 * (4 : ℚ) ^ n := by ring
  have h4pos : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h4n]
  field_simp [h4pos]
  calc ((n : ℚ) + 1) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) ^ 2
      = (((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ)) ^ 2 := by ring
    _ = (2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ)) ^ 2 := by rw [hq]
    _ = 4 * ((n : ℚ) * 2 + 1) ^ 2 * (Nat.choose (2 * n) n : ℚ) ^ 2 := by ring

/-- Exact Picard–Fuchs ODE in `PowerSeries ℚ` for `θ₃²(λ) = ₂F₁(1/2, 1/2; 1; λ)`:
    `(4x - 4x²) D²y + (4 - 8x) Dy - y = 0`. -/
theorem theta3Sq_picard_fuchs_ode :
    (PowerSeries.C 4 * PowerSeries.X - PowerSeries.C 4 * (PowerSeries.X * PowerSeries.X)) *
        D (D theta3SqSeries) +
      (PowerSeries.C 4 - PowerSeries.C 8 * PowerSeries.X) * D theta3SqSeries +
      PowerSeries.C (-1) * theta3SqSeries = 0 := by
  ext n
  simp only [map_zero, map_add, sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_X_mul_zero, coeff_D_eq]
    simp only [theta3SqSeries, PowerSeries.coeff_mk, Nat.cast_zero]
    have h0 := theta3SqCoeff_recurrence 0
    simp only [Nat.cast_zero] at h0
    linarith
  | succ m =>
    rw [coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_succ]
    cases m with
    | zero =>
      rw [coeff_X_mul_zero, coeff_DD_eq, coeff_D_eq, coeff_D_eq]
      simp only [theta3SqSeries, PowerSeries.coeff_mk, Nat.cast_zero]
      have h1 := theta3SqCoeff_recurrence 1
      have heq1 : (0 : ℕ) + 2 = 1 + 1 := rfl
      have heq2 : (0 : ℕ) + 1 + 1 = 1 + 1 := rfl
      rw [heq1, heq2]
      push_cast at h1 ⊢
      linarith
    | succ k =>
      rw [coeff_X_mul_succ, coeff_DD_eq, coeff_DD_eq, coeff_D_eq, coeff_D_eq]
      simp only [theta3SqSeries, PowerSeries.coeff_mk]
      have hk := theta3SqCoeff_recurrence (k + 2)
      have heq1 : k + 1 + 2 = k + 2 + 1 := by omega
      have heq2 : k + 1 + 1 + 1 = k + 2 + 1 := by omega
      have heq3 : k + 1 + 1 = k + 2 := by omega
      rw [heq1, heq2, heq3]
      push_cast at hk ⊢
      linarith

/-- **Level-4 Modular Bridge Theorem**: `θ₃²(λ) = ₂F₁(1/2, 1/2; 1; λ)` is D-finite
    in `OreGeneral.IsDFinite` (`dfiniteModuleCtx` over `ℚ(λ)`). -/
theorem theta3Sq_isDFinite : IsDFinite theta3SqSeries := by
  unfold IsDFinite
  rw [dfiniteModuleCtx.isMultiDD_iff_isMultiDDHom]
  let a2 : PS := PowerSeries.C 4 * PowerSeries.X - PowerSeries.C 4 * (PowerSeries.X * PowerSeries.X)
  let a1 : PS := PowerSeries.C 4 - PowerSeries.C 8 * PowerSeries.X
  let a0 : PS := PowerSeries.C (-1)
  have ha2_mem : a2 ∈ polySubring :=
    polySubring.sub_mem (polySubring.mul_mem (C_poly 4) X_poly)
      (polySubring.mul_mem (C_poly 4) (polySubring.mul_mem X_poly X_poly))
  have ha1_mem : a1 ∈ polySubring :=
    polySubring.sub_mem (C_poly 4) (polySubring.mul_mem (C_poly 8) X_poly)
  have ha0_mem : a0 ∈ polySubring := C_poly (-1)
  have ha2_ne : polyElem a2 ha2_mem ≠ 0 := by
    intro h0
    have hι : ι a2 = 0 := congrArg Subtype.val h0
    have ha20 : a2 = 0 := IsFractionRing.injective PS L (hι.trans (map_zero ι).symm)
    have hc1 := congrArg (PowerSeries.coeff 1) ha20
    simp only [a2, map_sub, map_zero, PowerSeries.coeff_C_mul] at hc1
    rw [coeff_X_mul_succ] at hc1
    simp [PowerSeries.coeff_X] at hc1
  refine ⟨order2Op (polyElem a2 ha2_mem) (polyElem a1 ha1_mem) (polyElem a0 ha0_mem),
    order2Op_ne_zero ha2_ne, ?_⟩
  rw [eval_order2Op, theta3Sq_picard_fuchs_ode, map_zero]

-- ---- Concrete Instance 2: Level-1 Modular Form E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t) ----

/-- Exact rational coefficients of `E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t)` defined
    recursively by `a₀ = 1` and `a_{n+1} = ((1/12 + n)(5/12 + n) / (n + 1)²) a_n`. -/
def e4QuarterCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      ((1 / 12 + (n : ℚ)) * (5 / 12 + (n : ℚ)) / ((n : ℚ) + 1) ^ 2) * e4QuarterCoeff n

/-- Formal power series `E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t) ∈ ℚ[[t]]`. -/
noncomputable def e4QuarterSeries : PS :=
  PowerSeries.mk e4QuarterCoeff

/-- Exact coefficient recurrence: `144 (n + 1)² a_{n+1} = (12n + 1)(12n + 5) a_n`. -/
theorem e4QuarterCoeff_recurrence (n : ℕ) :
    144 * ((n : ℚ) + 1) ^ 2 * e4QuarterCoeff (n + 1) =
    (12 * (n : ℚ) + 1) * (12 * (n : ℚ) + 5) * e4QuarterCoeff n := by
  simp only [e4QuarterCoeff]
  have hn : ((n : ℚ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  field_simp [hn]
  ring

/-- Exact Picard–Fuchs ODE in `PowerSeries ℚ` for `E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t)`:
    `(144t - 144t²) D²y + (144 - 216t) Dy - 5y = 0`. -/
theorem e4Quarter_picard_fuchs_ode :
    (PowerSeries.C 144 * PowerSeries.X - PowerSeries.C 144 * (PowerSeries.X * PowerSeries.X)) *
        D (D e4QuarterSeries) +
      (PowerSeries.C 144 - PowerSeries.C 216 * PowerSeries.X) * D e4QuarterSeries +
      PowerSeries.C (-5) * e4QuarterSeries = 0 := by
  ext n
  simp only [map_zero, map_add, sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_X_mul_zero, coeff_D_eq]
    simp only [e4QuarterSeries, PowerSeries.coeff_mk, Nat.cast_zero]
    have h0 := e4QuarterCoeff_recurrence 0
    simp only [Nat.cast_zero] at h0
    linarith
  | succ m =>
    rw [coeff_X_mul_succ, coeff_X_mul_succ, coeff_X_mul_succ]
    cases m with
    | zero =>
      rw [coeff_X_mul_zero, coeff_DD_eq, coeff_D_eq, coeff_D_eq]
      simp only [e4QuarterSeries, PowerSeries.coeff_mk, Nat.cast_zero]
      have h1 := e4QuarterCoeff_recurrence 1
      have heq1 : (0 : ℕ) + 2 = 1 + 1 := rfl
      have heq2 : (0 : ℕ) + 1 + 1 = 1 + 1 := rfl
      rw [heq1, heq2]
      push_cast at h1 ⊢
      linarith
    | succ k =>
      rw [coeff_X_mul_succ, coeff_DD_eq, coeff_DD_eq, coeff_D_eq, coeff_D_eq]
      simp only [e4QuarterSeries, PowerSeries.coeff_mk]
      have hk := e4QuarterCoeff_recurrence (k + 2)
      have heq1 : k + 1 + 2 = k + 2 + 1 := by omega
      have heq2 : k + 1 + 1 + 1 = k + 2 + 1 := by omega
      have heq3 : k + 1 + 1 = k + 2 := by omega
      rw [heq1, heq2, heq3]
      push_cast at hk ⊢
      linarith

/-- **Level-1 Modular Bridge Theorem**: `E₄(t)^{1/4} = ₂F₁(1/12, 5/12; 1; t)` is D-finite
    in `OreGeneral.IsDFinite` (`dfiniteModuleCtx` over `ℚ(t)`). -/
theorem e4Quarter_isDFinite : IsDFinite e4QuarterSeries := by
  unfold IsDFinite
  rw [dfiniteModuleCtx.isMultiDD_iff_isMultiDDHom]
  let a2 : PS := PowerSeries.C 144 * PowerSeries.X - PowerSeries.C 144 * (PowerSeries.X * PowerSeries.X)
  let a1 : PS := PowerSeries.C 144 - PowerSeries.C 216 * PowerSeries.X
  let a0 : PS := PowerSeries.C (-5)
  have ha2_mem : a2 ∈ polySubring :=
    polySubring.sub_mem (polySubring.mul_mem (C_poly 144) X_poly)
      (polySubring.mul_mem (C_poly 144) (polySubring.mul_mem X_poly X_poly))
  have ha1_mem : a1 ∈ polySubring :=
    polySubring.sub_mem (C_poly 144) (polySubring.mul_mem (C_poly 216) X_poly)
  have ha0_mem : a0 ∈ polySubring := C_poly (-5)
  have ha2_ne : polyElem a2 ha2_mem ≠ 0 := by
    intro h0
    have hι : ι a2 = 0 := congrArg Subtype.val h0
    have ha20 : a2 = 0 := IsFractionRing.injective PS L (hι.trans (map_zero ι).symm)
    have hc1 := congrArg (PowerSeries.coeff 1) ha20
    simp only [a2, map_sub, map_zero, PowerSeries.coeff_C_mul] at hc1
    rw [coeff_X_mul_succ] at hc1
    simp [PowerSeries.coeff_X] at hc1
  refine ⟨order2Op (polyElem a2 ha2_mem) (polyElem a1 ha1_mem) (polyElem a0 ha0_mem),
    order2Op_ne_zero ha2_ne, ?_⟩
  rw [eval_order2Op, e4Quarter_picard_fuchs_ode, map_zero]

/-- Closure corollaries: both bridged modular Picard–Fuchs seeds remain D-finite under
    the full Weyl-algebra operator suite (`D, J, M_x`). -/
theorem theta3Sq_D_isDFinite : IsDFinite (D theta3SqSeries) := dfinite_D theta3Sq_isDFinite
theorem theta3Sq_J_isDFinite : IsDFinite (J theta3SqSeries) := dfinite_J theta3Sq_isDFinite
theorem theta3Sq_Mx_isDFinite : IsDFinite (Mx theta3SqSeries) := dfinite_Mx theta3Sq_isDFinite
theorem e4Quarter_D_isDFinite : IsDFinite (D e4QuarterSeries) := dfinite_D e4Quarter_isDFinite
theorem e4Quarter_J_isDFinite : IsDFinite (J e4QuarterSeries) := dfinite_J e4Quarter_isDFinite
theorem e4Quarter_Mx_isDFinite : IsDFinite (Mx e4QuarterSeries) := dfinite_Mx e4Quarter_isDFinite

end ModularPicardFuchs

end ModularBridge
