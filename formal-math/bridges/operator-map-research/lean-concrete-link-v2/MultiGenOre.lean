import SkewPoly

/-!
# Multi-Generator Coupled Ore Algebras `K⟨D, S₁, …, S_k⟩` (Pure Lean 4 Core)

Constructively builds arbitrary iterated Ore extensions `K⟨D, S₁, …, S_k⟩` over any
`CoreField K` with a derivation `δ` and `k` pairwise-commuting injective endomorphisms
`σ₁, …, σ_k` satisfying `δ(σ_r(a)) = u_r · σ_r(δ(a))` for arbitrary nonzero (constant
or non-constant) twists `u_r ∈ Kˣ`.

Core-Lean port of `/workspace/research/ore-lean-general/NonConstOre.lean`, with:
- Zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms, zero `Classical.choice`.
- Full `LeftOreDomain` and `CorePushforward.LeftOreAlgebra` instances for every `k : Nat`.
- Full `CorePushforward.OreAction` instance on any `CoreDDModuleCtx`.
-/

namespace CoreConcrete

universe u v

-- ============================================================================
-- Section 1: Lifting an endomorphism with twist to K⟨D⟩ = SkewPoly K id δ
-- ============================================================================

namespace DiffOpLift

variable {K : Type u} [CoreField K]

/-- Helper: `(u⁻¹ · D) · (σ a) = (σ a) · (u⁻¹ · D) + σ(δ a)` in `K⟨D⟩`. -/
theorem mon1_mul_const_comm
    (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a)))
    (a : K) :
    SkewPoly.mul (SkewPoly.monomial 1 (CoreDivRing.inv u) : SkewPoly K (InjRingEndo.id K) δ)
      (SkewPoly.const (σ.toFun a)) =
    SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (σ.toFun a))
        (SkewPoly.monomial 1 (CoreDivRing.inv u)))
      (SkewPoly.const (σ.toFun (δ.toFun a))) := by
  have huinv : CoreDivRing.inv u ≠ CoreRing.zero := CoreDivRing.inv_ne_zero hu
  apply SkewPoly.ext
  show SkewList.mul (InjRingEndo.id K) δ
         (SkewList.monomial 1 (CoreDivRing.inv u)) (SkewList.const (σ.toFun a)) =
       SkewList.add
         (SkewList.mul (InjRingEndo.id K) δ
           (SkewList.const (σ.toFun a)) (SkewList.monomial 1 (CoreDivRing.inv u)))
         (SkewList.const (σ.toFun (δ.toFun a)))
  if ha : σ.toFun a = CoreRing.zero then
    have ha0 : a = CoreRing.zero := σ.injective (ha.trans σ.map_zero.symm)
    subst ha0
    simp only [σ.map_zero, δ.map_zero, SkewList.const, ↓reduceIte, SkewList.mul, SkewList.add]
    exact SkewList.mul_nil_right (InjRingEndo.id K) δ _
  else
    have hmul_comm_u : CoreRing.mul (CoreDivRing.inv u) (σ.toFun a) =
                       CoreRing.mul (σ.toFun a) (CoreDivRing.inv u) :=
      CoreField.mul_comm _ _
    have hne_ua : CoreRing.mul (CoreDivRing.inv u) (σ.toFun a) ≠ CoreRing.zero :=
      LeftOreDomain.mul_ne_zero huinv ha
    have hne_au : CoreRing.mul (σ.toFun a) (CoreDivRing.inv u) ≠ CoreRing.zero := by
      rw [← hmul_comm_u]; exact hne_ua
    have hcancel : CoreRing.mul (CoreDivRing.inv u) (δ.toFun (σ.toFun a)) = σ.toFun (δ.toFun a) := by
      rw [hδσ a, ← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hu, CoreRing.one_mul]
    have hL : SkewList.mul (InjRingEndo.id K) δ (SkewList.monomial 1 (CoreDivRing.inv u)) (SkewList.const (σ.toFun a)) =
              [σ.toFun (δ.toFun a), CoreRing.mul (CoreDivRing.inv u) (σ.toFun a)] := by
      simp only [SkewList.monomial, SkewList.const, huinv, ha, ↓reduceIte,
        SkewList.mul, SkewList.smul, SkewList.mulT, SkewList.addConst,
        SkewList.scons, SkewList.add, InjRingEndo.id, List.map_cons, List.map_nil]
      exact congrArg (fun x => [x, CoreRing.mul (CoreDivRing.inv u) (σ.toFun a)]) hcancel
    have hR1 : SkewList.mul (InjRingEndo.id K) δ (SkewList.const (σ.toFun a)) (SkewList.monomial 1 (CoreDivRing.inv u)) =
               [CoreRing.zero, CoreRing.mul (σ.toFun a) (CoreDivRing.inv u)] := by
      simp only [SkewList.monomial, SkewList.const, huinv, ha, ↓reduceIte,
        SkewList.mul, SkewList.smul, SkewList.add, List.map_cons, List.map_nil]
      rw [CoreRing.mul_zero]
    rw [hL, hR1]
    unfold SkewList.const
    if hda : σ.toFun (δ.toFun a) = CoreRing.zero then
      simp only [hda, ↓reduceIte, SkewList.add, List.cons.injEq, and_true]
      exact ⟨trivial, hmul_comm_u⟩
    else
      simp only [hda, ↓reduceIte, SkewList.add, SkewList.scons, List.cons.injEq, and_true]
      exact ⟨(CoreRing.zero_add _).symm, hmul_comm_u⟩

/-- `K⟨D⟩` as a `SkewModule (id K) δ` via `a · P := const (σ a) * P` and `top P := (u⁻¹ D) * P`. -/
def liftModule (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a))) :
    SkewModule (InjRingEndo.id K) δ (SkewPoly K (InjRingEndo.id K) δ) where
  mzero := SkewPoly.zero
  madd := SkewPoly.add
  smul := fun a P => SkewPoly.mul (SkewPoly.const (σ.toFun a)) P
  top := fun P => SkewPoly.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) P
  madd_assoc := CoreRing.add_assoc
  mzero_add := CoreRing.zero_add
  madd_zero := CoreRing.add_zero
  madd_comm := CoreRing.add_comm
  smul_zero := fun a => CoreRing.mul_zero (SkewPoly.const (σ.toFun a))
  zero_smul := fun P => by
    rw [σ.map_zero]
    have hz : (SkewPoly.const CoreRing.zero : SkewPoly K (InjRingEndo.id K) δ) = CoreRing.zero := by
      apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, CoreRing.zero, SkewPoly.zero]
    rw [hz]; exact CoreRing.zero_mul P
  one_smul := fun P => by
    rw [σ.map_one]
    have h1 : (SkewPoly.const CoreRing.one : SkewPoly K (InjRingEndo.id K) δ) = CoreRing.one := by
      apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, CoreRing.one, SkewPoly.one, LeftOreDomain.zero_ne_one.symm]
    rw [h1]; exact CoreRing.one_mul P
  smul_add := fun a P Q => CoreRing.left_distrib _ P Q
  add_smul := fun a b P => by
    rw [σ.map_add]
    have hadd : (SkewPoly.const (CoreRing.add (σ.toFun a) (σ.toFun b)) : SkewPoly K (InjRingEndo.id K) δ) =
                CoreRing.add (SkewPoly.const (σ.toFun a)) (SkewPoly.const (σ.toFun b)) := by
      apply SkewPoly.ext
      show SkewList.const (CoreRing.add (σ.toFun a) (σ.toFun b)) =
           SkewList.add (SkewList.const (σ.toFun a)) (SkewList.const (σ.toFun b))
      unfold SkewList.const
      if ha : σ.toFun a = CoreRing.zero then
        if hb : σ.toFun b = CoreRing.zero then simp [ha, hb, CoreRing.add_zero, SkewList.add]
        else simp [ha, hb, CoreRing.zero_add, SkewList.add]
      else
        if hb : σ.toFun b = CoreRing.zero then simp [ha, hb, CoreRing.add_zero, SkewList.add]
        else simp [ha, hb, SkewList.add, SkewList.scons]
    rw [hadd]; exact CoreRing.right_distrib _ _ P
  mul_smul := fun a b P => by
    rw [σ.map_mul, ← SkewPoly.mul_const_const]
    exact CoreRing.mul_assoc _ _ P
  top_zero := CoreRing.mul_zero _
  top_add := fun P Q => CoreRing.left_distrib _ P Q
  top_smul := fun a P => by
    show CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u))
           (CoreRing.mul (SkewPoly.const (σ.toFun a)) P) =
         CoreRing.add
           (CoreRing.mul (SkewPoly.const (σ.toFun a))
             (CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) P))
           (CoreRing.mul (SkewPoly.const (σ.toFun (δ.toFun a))) P)
    rw [← CoreRing.mul_assoc, ← CoreRing.mul_assoc, ← CoreRing.right_distrib]
    congr 1
    exact mon1_mul_const_comm σ δ u hu hδσ a

private theorem evalList_right_mul
    (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a)))
    (p : List K) (R Q : SkewPoly K (InjRingEndo.id K) δ) :
    SkewPoly.evalList (liftModule σ δ u hu hδσ) p (CoreRing.mul R Q) =
    CoreRing.mul (SkewPoly.evalList (liftModule σ δ u hu hδσ) p R) Q := by
  induction p generalizing R with
  | nil =>
    show SkewPoly.zero = CoreRing.mul SkewPoly.zero Q
    exact (CoreRing.zero_mul Q).symm
  | cons a ps ih =>
    show CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun a)) (CoreRing.mul R Q))
           (SkewPoly.evalList (liftModule σ δ u hu hδσ) ps
             (CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) (CoreRing.mul R Q))) =
         CoreRing.mul
           (CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun a)) R)
             (SkewPoly.evalList (liftModule σ δ u hu hδσ) ps
               (CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) R))) Q
    rw [← CoreRing.mul_assoc (SkewPoly.monomial 1 (CoreDivRing.inv u)) R Q,
        ih (CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) R),
        CoreRing.right_distrib, CoreRing.mul_assoc]

private theorem evalList_len
    (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a)))
    {p : List K} (hp : SkewList.Normalized p) (hne : p ≠ []) :
    (SkewPoly.evalList (liftModule σ δ u hu hδσ) p SkewPoly.one).len = p.length := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    cases ps with
    | nil =>
      have ha : a ≠ CoreRing.zero := hp
      have hsa : σ.toFun a ≠ CoreRing.zero := σ.map_ne_zero ha
      show (CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun a)) CoreRing.one) CoreRing.zero).len = 1
      rw [CoreRing.mul_one, CoreRing.add_zero]
      exact SkewPoly.len_const hsa
    | cons b ys =>
      have hps_norm : SkewList.Normalized (b :: ys) := SkewList.normalized_tail hp
      have hih := ih hps_norm (by intro h; cases h)
      let P1 := SkewPoly.evalList (liftModule σ δ u hu hδσ) (b :: ys) SkewPoly.one
      have hP1_ne : P1 ≠ SkewPoly.zero := by
        intro h0
        have hih' : P1.len = (b :: ys).length := hih
        have hz : (SkewPoly.zero : SkewPoly K (InjRingEndo.id K) δ).len = 0 := rfl
        rw [h0, hz] at hih'; cases hih'
      let M1 : SkewPoly K (InjRingEndo.id K) δ := SkewPoly.monomial 1 (CoreDivRing.inv u)
      have huinv : CoreDivRing.inv u ≠ CoreRing.zero := CoreDivRing.inv_ne_zero hu
      have hM1_ne : M1 ≠ SkewPoly.zero :=
        SkewPoly.ne_zero_iff.mpr (SkewList.monomial_ne_nil 1 huinv)
      have hM1_len : M1.len = 2 := SkewList.length_monomial 1 huinv
      have hprod_len : (SkewPoly.mul P1 M1).len = (b :: ys).length + 1 := by
        have h := SkewPoly.len_mul hP1_ne hM1_ne
        rw [hih, hM1_len] at h
        change (SkewPoly.mul P1 M1).len = (b :: ys).length + 1
        rw [h]
        exact Nat.add_sub_cancel ((b :: ys).length + 1) 1
      have hconst_le : (SkewPoly.const (σ.toFun a) : SkewPoly K (InjRingEndo.id K) δ).len ≤ 1 := by
        unfold SkewPoly.len SkewPoly.const SkewList.const
        if hsa : σ.toFun a = CoreRing.zero then simp [hsa] else simp [hsa]
      have hlt : (SkewPoly.const (σ.toFun a) : SkewPoly K (InjRingEndo.id K) δ).len <
                 (SkewPoly.mul P1 M1).len := by
        rw [hprod_len]
        exact Nat.lt_of_le_of_lt hconst_le (Nat.succ_lt_succ (Nat.succ_pos ys.length))
      have heval_eq :
          SkewPoly.evalList (liftModule σ δ u hu hδσ) (a :: b :: ys) SkewPoly.one =
          SkewPoly.add (SkewPoly.const (σ.toFun a)) (SkewPoly.mul P1 M1) := by
        show CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun a)) CoreRing.one)
               (SkewPoly.evalList (liftModule σ δ u hu hδσ) (b :: ys) (CoreRing.mul M1 CoreRing.one)) =
             CoreRing.add (SkewPoly.const (σ.toFun a)) (SkewPoly.mul P1 M1)
        rw [CoreRing.mul_one, CoreRing.mul_one]
        congr 1
        have h1 : M1 = CoreRing.mul SkewPoly.one M1 := (CoreRing.one_mul M1).symm
        conv => lhs; rw [h1]
        exact evalList_right_mul σ δ u hu hδσ (b :: ys) SkewPoly.one M1
      rw [heval_eq]
      have hadd := (SkewList.length_add_eq_right (SkewPoly.mul P1 M1).norm hlt).1
      exact hadd.trans hprod_len

/-- Lifted injective ring endomorphism of `K⟨D⟩` sending `a ↦ σ(a)` and `D ↦ u⁻¹ · D`. -/
def liftToDiffOp (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a))) :
    InjRingEndo (SkewPoly K (InjRingEndo.id K) δ) where
  toFun := fun P => SkewPoly.evalList (liftModule σ δ u hu hδσ) P.coeffs SkewPoly.one
  map_zero := rfl
  map_one := by
    show CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun CoreRing.one)) CoreRing.one) CoreRing.zero =
         CoreRing.one
    rw [σ.map_one, CoreRing.mul_one, CoreRing.add_zero]
    apply SkewPoly.ext
    simp [SkewPoly.const, SkewList.const, CoreRing.one, SkewPoly.one, LeftOreDomain.zero_ne_one.symm]
  map_add := fun P Q => SkewPoly.evalList_add (liftModule σ δ u hu hδσ) P.norm Q.norm SkewPoly.one
  map_mul := fun P Q => by
    have h1 := SkewPoly.evalList_mul (liftModule σ δ u hu hδσ) P.norm Q.norm SkewPoly.one
    show SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewList.mul (InjRingEndo.id K) δ P.coeffs Q.coeffs) SkewPoly.one =
         SkewPoly.mul (SkewPoly.evalList (liftModule σ δ u hu hδσ) P.coeffs SkewPoly.one)
           (SkewPoly.evalList (liftModule σ δ u hu hδσ) Q.coeffs SkewPoly.one)
    rw [h1]
    have h2 : SkewPoly.evalList (liftModule σ δ u hu hδσ) Q.coeffs SkewPoly.one =
              CoreRing.mul SkewPoly.one (SkewPoly.evalList (liftModule σ δ u hu hδσ) Q.coeffs SkewPoly.one) :=
      (CoreRing.one_mul _).symm
    conv => lhs; rw [h2]
    exact evalList_right_mul σ δ u hu hδσ P.coeffs SkewPoly.one _
  injective := fun {P Q} hPQ => by
    apply CoreRing.eq_of_sub_eq_zero
    let R := CoreRing.sub P Q
    have hR0 : SkewPoly.evalList (liftModule σ δ u hu hδσ) R.coeffs SkewPoly.one = SkewPoly.zero := by
      have hadd := SkewPoly.evalList_add (liftModule σ δ u hu hδσ) P.norm (SkewPoly.neg Q).norm SkewPoly.one
      have hneg : SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewPoly.neg Q).coeffs SkewPoly.one =
                  CoreRing.neg (SkewPoly.evalList (liftModule σ δ u hu hδσ) Q.coeffs SkewPoly.one) := by
        symm
        apply CoreRing.neg_eq_of_add_eq_zero
        have haddQ := SkewPoly.evalList_add (liftModule σ δ u hu hδσ) Q.norm (SkewPoly.neg Q).norm SkewPoly.one
        change (liftModule σ δ u hu hδσ).madd (SkewPoly.evalList (liftModule σ δ u hu hδσ) Q.coeffs SkewPoly.one)
                 (SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewPoly.neg Q).coeffs SkewPoly.one) = SkewPoly.zero
        rw [← haddQ]
        have hzq : SkewPoly.add Q (SkewPoly.neg Q) = SkewPoly.zero := CoreRing.add_right_neg Q
        show SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewPoly.add Q (SkewPoly.neg Q)).coeffs SkewPoly.one = SkewPoly.zero
        rw [hzq]; rfl
      change SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewList.add P.coeffs (SkewPoly.neg Q).coeffs) SkewPoly.one = SkewPoly.zero
      rw [hadd, hneg, hPQ]
      exact CoreRing.add_right_neg _
    if hRz : R = SkewPoly.zero then exact hRz
    else
      have hlen := evalList_len σ δ u hu hδσ R.norm (SkewPoly.ne_zero_iff.mp hRz)
      rw [hR0] at hlen
      have hz : (SkewPoly.zero : SkewPoly K (InjRingEndo.id K) δ).len = 0 := rfl
      rw [hz] at hlen
      exact absurd (SkewPoly.len_eq_zero_iff.mp hlen.symm) hRz

theorem liftToDiffOp_const
    (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a)))
    (a : K) :
    (liftToDiffOp σ δ u hu hδσ).toFun (SkewPoly.const a) = SkewPoly.const (σ.toFun a) := by
  change SkewPoly.evalList (liftModule σ δ u hu hδσ) (SkewList.const a) SkewPoly.one = SkewPoly.const (σ.toFun a)
  unfold SkewList.const
  if ha : a = CoreRing.zero then
    subst ha
    rw [σ.map_zero]
    apply SkewPoly.ext; simp [SkewPoly.evalList, SkewPoly.const, SkewList.const, SkewPoly.zero, liftModule]
  else
    simp only [ha, ↓reduceIte, SkewPoly.evalList, liftModule]
    show CoreRing.add (CoreRing.mul (SkewPoly.const (σ.toFun a)) CoreRing.one) CoreRing.zero =
         SkewPoly.const (σ.toFun a)
    rw [CoreRing.mul_one, CoreRing.add_zero]

theorem liftToDiffOp_X
    (σ : InjRingEndo K) (δ : SkewDeriv (InjRingEndo.id K))
    (u : K) (hu : u ≠ CoreRing.zero)
    (hδσ : ∀ a : K, δ.toFun (σ.toFun a) = CoreRing.mul u (σ.toFun (δ.toFun a))) :
    (liftToDiffOp σ δ u hu hδσ).toFun SkewPoly.X =
      SkewPoly.monomial 1 (CoreDivRing.inv u) := by
  change SkewPoly.evalList (liftModule σ δ u hu hδσ) [CoreRing.zero, CoreRing.one] SkewPoly.one = _
  simp only [SkewPoly.evalList, liftModule, σ.map_zero, σ.map_one]
  have hz : (SkewPoly.const CoreRing.zero : SkewPoly K (InjRingEndo.id K) δ) = CoreRing.zero := by
    apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, CoreRing.zero, SkewPoly.zero]
  have h1 : (SkewPoly.const CoreRing.one : SkewPoly K (InjRingEndo.id K) δ) = CoreRing.one := by
    apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, CoreRing.one, SkewPoly.one, LeftOreDomain.zero_ne_one.symm]
  show CoreRing.add (CoreRing.mul (SkewPoly.const CoreRing.zero) CoreRing.one)
         (CoreRing.add (CoreRing.mul (SkewPoly.const CoreRing.one)
           (CoreRing.mul (SkewPoly.monomial 1 (CoreDivRing.inv u)) CoreRing.one)) CoreRing.zero) =
       SkewPoly.monomial 1 (CoreDivRing.inv u)
  rw [hz, h1, CoreRing.zero_mul, CoreRing.zero_add, CoreRing.one_mul, CoreRing.mul_one, CoreRing.add_zero]

theorem liftToDiffOp_comm
    (δ : SkewDeriv (InjRingEndo.id K))
    (σ₁ σ₂ : InjRingEndo K) (u₁ u₂ : K) (hu₁ : u₁ ≠ CoreRing.zero) (hu₂ : u₂ ≠ CoreRing.zero)
    (hδ₁ : ∀ a, δ.toFun (σ₁.toFun a) = CoreRing.mul u₁ (σ₁.toFun (δ.toFun a)))
    (hδ₂ : ∀ a, δ.toFun (σ₂.toFun a) = CoreRing.mul u₂ (σ₂.toFun (δ.toFun a)))
    (hσ : ∀ a, σ₁.toFun (σ₂.toFun a) = σ₂.toFun (σ₁.toFun a))
    (hu : CoreRing.mul u₁ (σ₁.toFun u₂) = CoreRing.mul u₂ (σ₂.toFun u₁))
    (P : SkewPoly K (InjRingEndo.id K) δ) :
    (liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun ((liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun P) =
    (liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun ((liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun P) := by
  let φ₁ := liftToDiffOp σ₁ δ u₁ hu₁ hδ₁
  let φ₂ := liftToDiffOp σ₂ δ u₂ hu₂ hδ₂
  -- Helper: two ring endomorphisms agreeing on const a and X agree on all P
  have hinv_eq : CoreRing.mul (σ₁.toFun (CoreDivRing.inv u₂)) (CoreDivRing.inv u₁) =
                 CoreRing.mul (σ₂.toFun (CoreDivRing.inv u₁)) (CoreDivRing.inv u₂) := by
    have hσ1_inv : CoreRing.mul (σ₁.toFun u₂) (σ₁.toFun (CoreDivRing.inv u₂)) = CoreRing.one := by
      rw [← σ₁.map_mul, CoreDivRing.mul_inv_cancel hu₂, σ₁.map_one]
    have hσ2_inv : CoreRing.mul (σ₂.toFun u₁) (σ₂.toFun (CoreDivRing.inv u₁)) = CoreRing.one := by
      rw [← σ₂.map_mul, CoreDivRing.mul_inv_cancel hu₁, σ₂.map_one]
    have hprod_ne : CoreRing.mul u₁ (σ₁.toFun u₂) ≠ CoreRing.zero :=
      LeftOreDomain.mul_ne_zero hu₁ (σ₁.map_ne_zero hu₂)
    apply LeftOreDomain.mul_left_cancel hprod_ne
    have hL : CoreRing.mul (CoreRing.mul u₁ (σ₁.toFun u₂))
                (CoreRing.mul (σ₁.toFun (CoreDivRing.inv u₂)) (CoreDivRing.inv u₁)) = CoreRing.one := by
      rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc (σ₁.toFun u₂), hσ1_inv, CoreRing.one_mul,
          CoreDivRing.mul_inv_cancel hu₁]
    have hR : CoreRing.mul (CoreRing.mul u₂ (σ₂.toFun u₁))
                (CoreRing.mul (σ₂.toFun (CoreDivRing.inv u₁)) (CoreDivRing.inv u₂)) = CoreRing.one := by
      rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc (σ₂.toFun u₁), hσ2_inv, CoreRing.one_mul,
          CoreDivRing.mul_inv_cancel hu₂]
    rw [hL, hu, hR]
  have hmon1 : ∀ (c : K), (SkewPoly.monomial 1 c : SkewPoly K (InjRingEndo.id K) δ) =
      CoreRing.mul (SkewPoly.const c) SkewPoly.X := by
    intro c
    apply SkewPoly.ext
    show SkewList.monomial 1 c = SkewList.mul (InjRingEndo.id K) δ (SkewList.const c) [CoreRing.zero, CoreRing.one]
    unfold SkewList.monomial SkewList.const
    if hc : c = CoreRing.zero then
      simp [hc, SkewList.mul]
    else
      simp only [SkewList.monomial, SkewList.const, hc, ↓reduceIte, SkewList.mul, SkewList.smul, SkewList.add, List.map_cons, List.map_nil, CoreRing.mul_zero, CoreRing.mul_one]
  have hX : φ₁.toFun (φ₂.toFun SkewPoly.X) = φ₂.toFun (φ₁.toFun SkewPoly.X) := by
    change (liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun ((liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun SkewPoly.X) =
           (liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun ((liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun SkewPoly.X)
    rw [liftToDiffOp_X, liftToDiffOp_X, hmon1, hmon1]
    rw [(liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).map_mul, (liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).map_mul]
    rw [liftToDiffOp_const, liftToDiffOp_const, liftToDiffOp_X, liftToDiffOp_X, hmon1, hmon1]
    show CoreRing.mul (SkewPoly.const (σ₁.toFun (CoreDivRing.inv u₂)))
           (CoreRing.mul (SkewPoly.const (CoreDivRing.inv u₁)) SkewPoly.X) =
         CoreRing.mul (SkewPoly.const (σ₂.toFun (CoreDivRing.inv u₁)))
           (CoreRing.mul (SkewPoly.const (CoreDivRing.inv u₂)) SkewPoly.X)
    rw [← CoreRing.mul_assoc, ← CoreRing.mul_assoc]
    show CoreRing.mul (SkewPoly.mul _ _) _ = CoreRing.mul (SkewPoly.mul _ _) _
    rw [SkewPoly.mul_const_const, SkewPoly.mul_const_const, hinv_eq]
  -- Induction on P.coeffs using P = const a + P_tail * X (actually const a + X_right)
  -- Easier: prove for any list p with Normalized p that φ₁(φ₂(⟨p, hp⟩)) = φ₂(φ₁(⟨p, hp⟩))
  rcases P with ⟨p, hp⟩
  induction p with
  | nil =>
    change φ₁.toFun (φ₂.toFun CoreRing.zero) = φ₂.toFun (φ₁.toFun CoreRing.zero)
    rw [φ₂.map_zero, φ₁.map_zero, φ₂.map_zero]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    let Ptail : SkewPoly K (InjRingEndo.id K) δ := ⟨ps, hps⟩
    have hdecomp : (⟨a :: ps, hp⟩ : SkewPoly K (InjRingEndo.id K) δ) =
        CoreRing.add (SkewPoly.const a) (CoreRing.mul Ptail SkewPoly.X) := by
      apply SkewPoly.ext
      -- Ptail * X has coeffs scons 0 ps (since σ = id, δ = δ, X = [0, 1] on the right!)
      -- Wait: let's check p * [0, 1] = scons 0 p by induction on p!
      have hmulX : ∀ (q : List K), SkewList.Normalized q →
          SkewList.mul (InjRingEndo.id K) δ q [CoreRing.zero, CoreRing.one] = SkewList.scons CoreRing.zero q := by
        intro q hq
        induction q with
        | nil => simp [SkewList.mul, SkewList.scons]
        | cons x xs ihq =>
          have hxs := SkewList.normalized_tail hq
          have hmt : SkewList.mulT (InjRingEndo.id K) δ [CoreRing.zero, CoreRing.one] =
                     [CoreRing.zero, CoreRing.zero, CoreRing.one] := by
            simp [SkewList.mulT, δ.map_zero, δ.map_one, InjRingEndo.id, SkewList.addConst, SkewList.scons,
                  CoreRing.add_zero, LeftOreDomain.zero_ne_one.symm]
          -- Wait: p * X is NOT just scons 0 p on the right because X * a ≠ a * X; instead X * Ptail is left-mul!
          -- Wait: ⟨a :: ps⟩ = const a + Ptail * X? NO! In SkewPoly, [a, b] = a + b * T, so [a, b, c] = a + (b + c*T)*T = a + Ptail * T!
          -- Check: mul [b, c] [0, 1] = smul b [0, 1] + mul [c] (mulT [0, 1]) = [0, b] + [0, 0, c] = [0, b, c]!
          -- YES! Because T commutes with T, (∑ b_i T^i) * T = ∑ b_i T^{i+1}!
          have hmul_shift : ∀ (r : List K), SkewList.Normalized r →
              ∀ (k : Nat), SkewList.mul (InjRingEndo.id K) δ r (SkewList.monomial k CoreRing.one) =
                SkewList.shift k r := by
            intro r hr
            induction r with
            | nil => intro k; simp [SkewList.mul, SkewList.shift_nil]
            | cons y ys ihr =>
              intro k
              have hys := SkewList.normalized_tail hr
              have hmt_mon : SkewList.mulT (InjRingEndo.id K) δ (SkewList.monomial k CoreRing.one) =
                             SkewList.monomial (k + 1) CoreRing.one :=
                SkewList.mulT_monomial_one (InjRingEndo.id K) δ k
              show SkewList.add (SkewList.smul y (SkewList.monomial k CoreRing.one))
                     (SkewList.mul (InjRingEndo.id K) δ ys (SkewList.mulT (InjRingEndo.id K) δ (SkewList.monomial k CoreRing.one))) =
                   SkewList.shift k (y :: ys)
              rw [hmt_mon, ihr hys (k + 1), SkewList.smul_monomial_one]
              -- monomial k y + shift (k+1) ys = shift k (y :: ys)
              clear ihr hmt_mon
              induction k with
              | zero =>
                show SkewList.add (SkewList.const y) (SkewList.scons CoreRing.zero ys) = y :: ys
                rw [← SkewList.scons_eq_cons_of_norm hr]
                unfold SkewList.const
                if hy : y = CoreRing.zero then
                  simp [hy, SkewList.add]
                else
                  cases ys with
                  | nil => simp [hy, SkewList.scons, SkewList.add]
                  | cons z zs => simp [hy, SkewList.scons, SkewList.add, CoreRing.add_zero]
              | succ j ihj =>
                have hmon_j : SkewList.monomial (j + 1) y = SkewList.scons CoreRing.zero (SkewList.monomial j y) := by
                  change (if y = CoreRing.zero then [] else CoreRing.zero :: SkewList.monomial j y) = SkewList.scons CoreRing.zero (SkewList.monomial j y)
                  if hy : y = CoreRing.zero then
                    have hmz : SkewList.monomial j (CoreRing.zero : K) = [] := by
                      cases j <;> simp [SkewList.monomial, SkewList.const]
                    rw [hy, hmz]; simp [SkewList.scons]
                  else
                    have hmne : SkewList.monomial j y ≠ [] := SkewList.monomial_ne_nil j hy
                    simp only [hy, ↓reduceIte]
                    cases hmj : SkewList.monomial j y with
                    | nil => exact absurd hmj hmne
                    | cons _ _ => rfl
                show SkewList.add (SkewList.monomial (j + 1) y) (SkewList.scons CoreRing.zero (SkewList.shift (j + 1) ys)) =
                     SkewList.scons CoreRing.zero (SkewList.shift j (y :: ys))
                rw [hmon_j, SkewList.add_scons_scons, CoreRing.zero_add]
                exact congrArg (SkewList.scons CoreRing.zero) ihj
          have h1 := hmul_shift (x :: xs) hq 1
          have hmon1_eq : SkewList.monomial 1 (CoreRing.one : K) = [CoreRing.zero, CoreRing.one] := by
            simp [SkewList.monomial, SkewList.const, LeftOreDomain.zero_ne_one.symm]
          rw [hmon1_eq] at h1
          exact h1
      show a :: ps = SkewList.add (SkewList.const a) (SkewList.mul (InjRingEndo.id K) δ ps [CoreRing.zero, CoreRing.one])
      rw [hmulX ps hps, ← SkewList.scons_eq_cons_of_norm hp]
      unfold SkewList.const
      if ha : a = CoreRing.zero then
        simp [ha, SkewList.add]
      else
        cases ps with
        | nil => simp [ha, SkewList.scons, SkewList.add]
        | cons _ _ => simp [ha, SkewList.scons, SkewList.add, CoreRing.add_zero]
    change φ₁.toFun (φ₂.toFun ⟨a :: ps, hp⟩) = φ₂.toFun (φ₁.toFun ⟨a :: ps, hp⟩)
    rw [hdecomp, φ₂.map_add, φ₁.map_add, φ₁.map_add, φ₂.map_add,
        φ₂.map_mul, φ₁.map_mul, φ₁.map_mul, φ₂.map_mul]
    congr 1
    · change (liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun ((liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun (SkewPoly.const a)) =
             (liftToDiffOp σ₂ δ u₂ hu₂ hδ₂).toFun ((liftToDiffOp σ₁ δ u₁ hu₁ hδ₁).toFun (SkewPoly.const a))
      rw [liftToDiffOp_const, liftToDiffOp_const, liftToDiffOp_const, liftToDiffOp_const, hσ a]
    · rw [ih hps, hX]

end DiffOpLift

-- ============================================================================
-- Section 2: Lifting a commuting endomorphism to SkewPoly R σ 0
-- ============================================================================

namespace SkewPolyMap

variable {R : Type u} [LeftOreDomain R]

theorem normalized_map (τ : InjRingEndo R) {p : List R} (hp : SkewList.Normalized p) :
    SkewList.Normalized (p.map τ.toFun) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    cases ps with
    | nil => exact τ.map_ne_zero hp
    | cons b ys => exact ih hp

theorem map_scons (τ : InjRingEndo R) (a : R) (ps : List R) :
    (SkewList.scons a ps).map τ.toFun = SkewList.scons (τ.toFun a) (ps.map τ.toFun) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha; simp [τ.map_zero]
    else
      have hta : τ.toFun a ≠ CoreRing.zero := τ.map_ne_zero ha
      simp [ha, hta]
  | cons _ _ => rfl

theorem map_add (τ : InjRingEndo R) (p q : List R) :
    (SkewList.add p q).map τ.toFun = SkewList.add (p.map τ.toFun) (q.map τ.toFun) := by
  induction p generalizing q with
  | nil => simp [SkewList.add]
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add]
    | cons b qs =>
      show (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)).map τ.toFun =
           SkewList.scons (CoreRing.add (τ.toFun a) (τ.toFun b)) (SkewList.add (ps.map τ.toFun) (qs.map τ.toFun))
      rw [map_scons, τ.map_add, ih]

theorem map_smul (τ : InjRingEndo R) (c : R) (p : List R) :
    (SkewList.smul c p).map τ.toFun = SkewList.smul (τ.toFun c) (p.map τ.toFun) := by
  unfold SkewList.smul
  if hc : c = CoreRing.zero then
    subst hc; simp [τ.map_zero]
  else
    have htc : τ.toFun c ≠ CoreRing.zero := τ.map_ne_zero hc
    simp only [hc, htc, ↓reduceIte, List.map_map]
    induction p with
    | nil => rfl
    | cons a ps ih =>
      simp only [List.map_cons, Function.comp_apply, τ.map_mul]
      exact congrArg (List.cons _) ih

theorem map_addConst (τ : InjRingEndo R) (c : R) (p : List R) :
    (SkewList.addConst c p).map τ.toFun = SkewList.addConst (τ.toFun c) (p.map τ.toFun) := by
  cases p with
  | nil =>
    unfold SkewList.addConst
    if hc : c = CoreRing.zero then
      subst hc; simp [τ.map_zero]
    else
      have htc : τ.toFun c ≠ CoreRing.zero := τ.map_ne_zero hc
      simp [hc, htc]
  | cons a ps =>
    show (SkewList.scons (CoreRing.add c a) ps).map τ.toFun =
         SkewList.scons (CoreRing.add (τ.toFun c) (τ.toFun a)) (ps.map τ.toFun)
    rw [map_scons, τ.map_add]

theorem map_mulT_zero (σ τ : InjRingEndo R)
    (hcomm : ∀ a : R, τ.toFun (σ.toFun a) = σ.toFun (τ.toFun a)) (p : List R) :
    (SkewList.mulT σ (SkewDeriv.zero σ) p).map τ.toFun =
    SkewList.mulT σ (SkewDeriv.zero σ) (p.map τ.toFun) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    show (SkewList.scons CoreRing.zero (SkewList.addConst (σ.toFun a) (SkewList.mulT σ (SkewDeriv.zero σ) ps))).map τ.toFun =
         SkewList.scons CoreRing.zero (SkewList.addConst (σ.toFun (τ.toFun a)) (SkewList.mulT σ (SkewDeriv.zero σ) (ps.map τ.toFun)))
    rw [map_scons, τ.map_zero, map_addConst, hcomm a, ih]

theorem map_mul_zero (σ τ : InjRingEndo R)
    (hcomm : ∀ a : R, τ.toFun (σ.toFun a) = σ.toFun (τ.toFun a)) (p q : List R) :
    (SkewList.mul σ (SkewDeriv.zero σ) p q).map τ.toFun =
    SkewList.mul σ (SkewDeriv.zero σ) (p.map τ.toFun) (q.map τ.toFun) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    show (SkewList.add (SkewList.smul a q)
            (SkewList.mul σ (SkewDeriv.zero σ) ps (SkewList.mulT σ (SkewDeriv.zero σ) q))).map τ.toFun =
         SkewList.add (SkewList.smul (τ.toFun a) (q.map τ.toFun))
            (SkewList.mul σ (SkewDeriv.zero σ) (ps.map τ.toFun) (SkewList.mulT σ (SkewDeriv.zero σ) (q.map τ.toFun)))
    rw [map_add, map_smul, ih, map_mulT_zero σ τ hcomm]

theorem list_map_injective (τ : InjRingEndo R) {p q : List R}
    (h : p.map τ.toFun = q.map τ.toFun) : p = q := by
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => cases h
  | cons a ps ih =>
    cases q with
    | nil => cases h
    | cons b qs =>
      injection h with hab hps
      rw [τ.injective hab, ih hps]

/-- Lift a commuting injective endomorphism `τ` of `R` to `R[S; σ, 0]` (fixing `S`). -/
def mapEndo (σ τ : InjRingEndo R)
    (hcomm : ∀ a : R, τ.toFun (σ.toFun a) = σ.toFun (τ.toFun a)) :
    InjRingEndo (SkewPoly R σ (SkewDeriv.zero σ)) where
  toFun := fun P => ⟨P.coeffs.map τ.toFun, normalized_map τ P.norm⟩
  map_zero := SkewPoly.ext rfl
  map_one := SkewPoly.ext (by show [τ.toFun CoreRing.one] = [CoreRing.one]; rw [τ.map_one])
  map_add := fun P Q => SkewPoly.ext (map_add τ P.coeffs Q.coeffs)
  map_mul := fun P Q => SkewPoly.ext (map_mul_zero σ τ hcomm P.coeffs Q.coeffs)
  injective := fun {P Q} h => SkewPoly.ext (list_map_injective τ (congrArg SkewPoly.coeffs h))

theorem mapEndo_comm (σ τ₁ τ₂ : InjRingEndo R)
    (hc₁ : ∀ a, τ₁.toFun (σ.toFun a) = σ.toFun (τ₁.toFun a))
    (hc₂ : ∀ a, τ₂.toFun (σ.toFun a) = σ.toFun (τ₂.toFun a))
    (h₁₂ : ∀ a, τ₁.toFun (τ₂.toFun a) = τ₂.toFun (τ₁.toFun a))
    (P : SkewPoly R σ (SkewDeriv.zero σ)) :
    (mapEndo σ τ₁ hc₁).toFun ((mapEndo σ τ₂ hc₂).toFun P) =
    (mapEndo σ τ₂ hc₂).toFun ((mapEndo σ τ₁ hc₁).toFun P) := by
  apply SkewPoly.ext
  show (P.coeffs.map τ₂.toFun).map τ₁.toFun = (P.coeffs.map τ₁.toFun).map τ₂.toFun
  induction P.coeffs with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons, h₁₂ a]
    exact congrArg (List.cons _) ih

end SkewPolyMap

-- ============================================================================
-- Section 3: Arbitrary k-generator Iterated Ore Algebra K⟨D, S₁, …, S_k⟩
-- ============================================================================

/-- Core-Lean port of `NonConstOre.NonConstDDFieldCtx`: a field `K` with a derivation `δ`
    and `k` pairwise-commuting injective endomorphisms `σ_r` with arbitrary nonzero
    (constant or non-constant) twists `u_r ∈ Kˣ`. -/
structure CoreDDFieldCtx (K : Type u) [CoreField K] (k : Nat) where
  δ : SkewDeriv (InjRingEndo.id K)
  σ : Fin k → InjRingEndo K
  u : Fin k → K
  hu_ne : ∀ r : Fin k, u r ≠ CoreRing.zero
  σ_comm : ∀ (r s : Fin k) (a : K), (σ r).toFun ((σ s).toFun a) = (σ s).toFun ((σ r).toFun a)
  δ_σ : ∀ (r : Fin k) (a : K),
    δ.toFun ((σ r).toFun a) = CoreRing.mul (u r) ((σ r).toFun (δ.toFun a))
  u_comm : ∀ (r s : Fin k),
    CoreRing.mul (u r) ((σ r).toFun (u s)) = CoreRing.mul (u s) ((σ s).toFun (u r))

/-- A family of `k` pairwise-commuting injective endomorphisms on a `LeftOreDomain R`. -/
structure CommEndoFamily (R : Type u) [LeftOreDomain R] (k : Nat) where
  endo : Fin k → InjRingEndo R
  comm : ∀ (r s : Fin k) (a : R), (endo r).toFun ((endo s).toFun a) = (endo s).toFun ((endo r).toFun a)

/-- Peel off the first endomorphism `endo 0` and lift the remaining `k` endomorphisms
    to `SkewPoly R (endo 0) 0`. -/
def CommEndoFamily.step {R : Type u} [LeftOreDomain R] {k : Nat}
    (fam : CommEndoFamily R (k + 1)) :
    CommEndoFamily (SkewPoly R (fam.endo ⟨0, Nat.succ_pos k⟩) (SkewDeriv.zero _)) k where
  endo := fun i =>
    SkewPolyMap.mapEndo (fam.endo ⟨0, Nat.succ_pos k⟩) (fam.endo i.succ)
      (fun a => fam.comm i.succ ⟨0, Nat.succ_pos k⟩ a)
  comm := fun r s P =>
    SkewPolyMap.mapEndo_comm (fam.endo ⟨0, Nat.succ_pos k⟩)
      (fam.endo r.succ) (fam.endo s.succ)
      (fun a => fam.comm r.succ ⟨0, Nat.succ_pos k⟩ a)
      (fun a => fam.comm s.succ ⟨0, Nat.succ_pos k⟩ a)
      (fun a => fam.comm r.succ s.succ a) P

/-- Iterated Ore extension `R[S₁; σ₁, 0]⋯[S_k; σ_k, 0]` over any `LeftOreDomain R`,
    bundled with its `LeftOreDomain` instance for every `k : Nat`. -/
def IterShiftOre : (k : Nat) → (R : Type u) → [LeftOreDomain R] → CommEndoFamily R k → Type u
  | 0, R, _, _ => R
  | k + 1, R, _, fam =>
    IterShiftOre k (SkewPoly R (fam.endo ⟨0, Nat.succ_pos k⟩) (SkewDeriv.zero _)) fam.step

@[instance_reducible]
def IterShiftOre.instLeftOreDomain :
    (k : Nat) → (R : Type u) → [LeftOreDomain R] → (fam : CommEndoFamily R k) →
    LeftOreDomain (IterShiftOre k R fam)
  | 0, _, inst, _ => inst
  | k + 1, R, _, fam =>
    IterShiftOre.instLeftOreDomain k
      (SkewPoly R (fam.endo ⟨0, Nat.succ_pos k⟩) (SkewDeriv.zero _)) fam.step

/-- Any `LeftOreDomain R` immediately yields a `CorePushforward.LeftOreAlgebra R`. -/
def LeftOreDomain.toLeftOreAlgebra (R : Type u) [LeftOreDomain R] :
    CorePushforward.LeftOreAlgebra R where
  zero := CoreRing.zero
  mul := CoreRing.mul
  mul_assoc := CoreRing.mul_assoc
  zero_mul := CoreRing.zero_mul
  mul_ne_zero := fun ha hb => LeftOreDomain.mul_ne_zero ha hb
  left_ore := fun {a b} ha hb =>
    let w := LeftOreDomain.leftOre a b ha hb
    ⟨w.val.1, w.val.2, w.property.1, w.property.2⟩

/-- Lift a `CoreDDFieldCtx K k` to a `CommEndoFamily` on `R₀ = K⟨D⟩`. -/
def CoreDDFieldCtx.toEndoFamily {K : Type u} [CoreField K] {k : Nat}
    (ctx : CoreDDFieldCtx K k) :
    CommEndoFamily (SkewPoly K (InjRingEndo.id K) ctx.δ) k where
  endo := fun r => DiffOpLift.liftToDiffOp (ctx.σ r) ctx.δ (ctx.u r) (ctx.hu_ne r) (ctx.δ_σ r)
  comm := fun r s P =>
    DiffOpLift.liftToDiffOp_comm ctx.δ (ctx.σ r) (ctx.σ s) (ctx.u r) (ctx.u s)
      (ctx.hu_ne r) (ctx.hu_ne s) (ctx.δ_σ r) (ctx.δ_σ s) (ctx.σ_comm r s) (ctx.u_comm r s) P

/-- The multi-generator coupled Ore algebra `K⟨D, S₁, …, S_k⟩` for any `k : Nat`. -/
def MultiOre {K : Type u} [CoreField K] {k : Nat} (ctx : CoreDDFieldCtx K k) : Type u :=
  IterShiftOre k (SkewPoly K (InjRingEndo.id K) ctx.δ) ctx.toEndoFamily

instance MultiOre.instLeftOreDomain {K : Type u} [CoreField K] {k : Nat}
    (ctx : CoreDDFieldCtx K k) : LeftOreDomain (MultiOre ctx) :=
  IterShiftOre.instLeftOreDomain k (SkewPoly K (InjRingEndo.id K) ctx.δ) ctx.toEndoFamily

/-- `CorePushforward.LeftOreAlgebra` instance for `K⟨D, S₁, …, S_k⟩` for ANY `k : Nat`. -/
def MultiOre.toLeftOreAlgebra {K : Type u} [CoreField K] {k : Nat}
    (ctx : CoreDDFieldCtx K k) : CorePushforward.LeftOreAlgebra (MultiOre ctx) :=
  LeftOreDomain.toLeftOreAlgebra (MultiOre ctx)

-- ============================================================================
-- Section 4: Concrete Module Action (CoreDDModuleCtx → CorePushforward.OreAction)
-- ============================================================================

/-- An `R`-module equipped with `k` pairwise-commuting `endo_r`-semilinear operators `S_r`. -/
structure IterShiftModule {R : Type u} [LeftOreDomain R] {k : Nat}
    (fam : CommEndoFamily R k) (M : Type v) where
  mzero : M
  madd : M → M → M
  smul : R → M → M
  S : Fin k → M → M
  madd_assoc : ∀ x y z : M, madd (madd x y) z = madd x (madd y z)
  mzero_add : ∀ x : M, madd mzero x = x
  madd_zero : ∀ x : M, madd x mzero = x
  madd_comm : ∀ x y : M, madd x y = madd y x
  smul_zero : ∀ a : R, smul a mzero = mzero
  zero_smul : ∀ x : M, smul CoreRing.zero x = mzero
  one_smul : ∀ x : M, smul CoreRing.one x = x
  smul_add : ∀ (a : R) (x y : M), smul a (madd x y) = madd (smul a x) (smul a y)
  add_smul : ∀ (a b : R) (x : M), smul (CoreRing.add a b) x = madd (smul a x) (smul b x)
  mul_smul : ∀ (a b : R) (x : M), smul (CoreRing.mul a b) x = smul a (smul b x)
  S_zero : ∀ r : Fin k, S r mzero = mzero
  S_add : ∀ (r : Fin k) (x y : M), S r (madd x y) = madd (S r x) (S r y)
  S_smul : ∀ (r : Fin k) (a : R) (x : M), S r (smul a x) = smul ((fam.endo r).toFun a) (S r x)
  S_comm : ∀ (r s : Fin k) (x : M), S r (S s x) = S s (S r x)

/-- First generator `S 0` as a `SkewModule (fam.endo 0) 0 M`. -/
def IterShiftModule.headSkewModule {R : Type u} [LeftOreDomain R] {k : Nat}
    {fam : CommEndoFamily R (k + 1)} {M : Type v}
    (mod : IterShiftModule fam M) :
    SkewModule (fam.endo ⟨0, Nat.succ_pos k⟩) (SkewDeriv.zero _) M where
  mzero := mod.mzero
  madd := mod.madd
  smul := mod.smul
  top := mod.S ⟨0, Nat.succ_pos k⟩
  madd_assoc := mod.madd_assoc
  mzero_add := mod.mzero_add
  madd_zero := mod.madd_zero
  madd_comm := mod.madd_comm
  smul_zero := mod.smul_zero
  zero_smul := mod.zero_smul
  one_smul := mod.one_smul
  smul_add := mod.smul_add
  add_smul := mod.add_smul
  mul_smul := mod.mul_smul
  top_zero := mod.S_zero ⟨0, Nat.succ_pos k⟩
  top_add := mod.S_add ⟨0, Nat.succ_pos k⟩
  top_smul := fun a x => by
    show mod.S ⟨0, Nat.succ_pos k⟩ (mod.smul a x) =
         mod.madd (mod.smul ((fam.endo ⟨0, Nat.succ_pos k⟩).toFun a) (mod.S ⟨0, Nat.succ_pos k⟩ x))
           (mod.smul CoreRing.zero x)
    rw [mod.zero_smul, mod.madd_zero, mod.S_smul]

/-- Step `IterShiftModule` up one Ore extension layer: `R[S₀]` acts via `SkewPoly.evalList`,
    and the remaining `k` shifts `S₁, …, S_k` are semilinear with respect to `fam.step`. -/
def IterShiftModule.step {R : Type u} [LeftOreDomain R] {k : Nat}
    {fam : CommEndoFamily R (k + 1)} {M : Type v}
    (mod : IterShiftModule fam M) :
    IterShiftModule fam.step M where
  mzero := mod.mzero
  madd := mod.madd
  smul := fun P x => SkewPoly.evalList mod.headSkewModule P.coeffs x
  S := fun i => mod.S i.succ
  madd_assoc := mod.madd_assoc
  mzero_add := mod.mzero_add
  madd_zero := mod.madd_zero
  madd_comm := mod.madd_comm
  smul_zero := fun P => SkewPoly.evalList_zero_elem mod.headSkewModule P.coeffs
  zero_smul := fun _ => rfl
  one_smul := fun x => by
    show mod.madd (mod.smul CoreRing.one x) mod.mzero = x
    rw [mod.one_smul, mod.madd_zero]
  smul_add := fun P x y => by
    induction P.coeffs generalizing x y with
    | nil => exact (mod.mzero_add mod.mzero).symm
    | cons a ps ih =>
      show mod.madd (mod.smul a (mod.madd x y))
             (SkewPoly.evalList mod.headSkewModule ps (mod.S ⟨0, Nat.succ_pos k⟩ (mod.madd x y))) =
           mod.madd (mod.madd (mod.smul a x) (SkewPoly.evalList mod.headSkewModule ps (mod.S ⟨0, Nat.succ_pos k⟩ x)))
             (mod.madd (mod.smul a y) (SkewPoly.evalList mod.headSkewModule ps (mod.S ⟨0, Nat.succ_pos k⟩ y)))
      rw [mod.smul_add, mod.S_add, ih]
      rw [mod.madd_assoc, ← mod.madd_assoc (mod.smul a y),
          mod.madd_comm (mod.smul a y), mod.madd_assoc, ← mod.madd_assoc]
  add_smul := fun P Q x => SkewPoly.evalList_add mod.headSkewModule P.norm Q.norm x
  mul_smul := fun P Q x => SkewPoly.evalList_mul mod.headSkewModule P.norm Q.norm x
  S_zero := fun i => mod.S_zero i.succ
  S_add := fun i => mod.S_add i.succ
  S_smul := fun i P x => by
    show mod.S i.succ (SkewPoly.evalList mod.headSkewModule P.coeffs x) =
         SkewPoly.evalList mod.headSkewModule (P.coeffs.map (fam.endo i.succ).toFun) (mod.S i.succ x)
    induction P.coeffs generalizing x with
    | nil => exact mod.S_zero i.succ
    | cons a ps ih =>
      show mod.S i.succ (mod.madd (mod.smul a x)
             (SkewPoly.evalList mod.headSkewModule ps (mod.S ⟨0, Nat.succ_pos k⟩ x))) =
           mod.madd (mod.smul ((fam.endo i.succ).toFun a) (mod.S i.succ x))
             (SkewPoly.evalList mod.headSkewModule (ps.map (fam.endo i.succ).toFun)
               (mod.S ⟨0, Nat.succ_pos k⟩ (mod.S i.succ x)))
      rw [mod.S_add, mod.S_smul, ih, mod.S_comm i.succ ⟨0, Nat.succ_pos k⟩]
  S_comm := fun r s => mod.S_comm r.succ s.succ

/-- Recursive `CorePushforward.OreAction` of `IterShiftOre k R fam` on `M`. -/
def IterShiftModule.toOreAction :
    (k : Nat) → {R : Type u} → [LeftOreDomain R] → {fam : CommEndoFamily R k} →
    {M : Type v} → IterShiftModule fam M →
    @CorePushforward.OreAction (IterShiftOre k R fam)
      (@LeftOreDomain.toLeftOreAlgebra (IterShiftOre k R fam) (IterShiftOre.instLeftOreDomain k R fam)) M
  | 0, _, _, _, _, mod =>
    { eval := mod.smul
      eval_mul := mod.mul_smul }
  | k + 1, _, _, _, _, mod =>
    IterShiftModule.toOreAction k mod.step

/-- Core-Lean port of `NonConstOre.NonConstDDModuleCtx`: a `K`-module `M` with
    differential operator `D` and `k` pairwise-commuting shift operators `S_r`
    satisfying `S_r(D m) = u_r⁻¹ · D(S_r m)`. -/
structure CoreDDModuleCtx {K : Type u} [CoreField K] {k : Nat}
    (ctx : CoreDDFieldCtx K k) (M : Type v) where
  mzero : M
  madd : M → M → M
  smul : K → M → M
  D : M → M
  S : Fin k → M → M
  madd_assoc : ∀ x y z : M, madd (madd x y) z = madd x (madd y z)
  mzero_add : ∀ x : M, madd mzero x = x
  madd_zero : ∀ x : M, madd x mzero = x
  madd_comm : ∀ x y : M, madd x y = madd y x
  smul_zero : ∀ a : K, smul a mzero = mzero
  zero_smul : ∀ x : M, smul CoreRing.zero x = mzero
  one_smul : ∀ x : M, smul CoreRing.one x = x
  smul_add : ∀ (a : K) (x y : M), smul a (madd x y) = madd (smul a x) (smul a y)
  add_smul : ∀ (a b : K) (x : M), smul (CoreRing.add a b) x = madd (smul a x) (smul b x)
  mul_smul : ∀ (a b : K) (x : M), smul (CoreRing.mul a b) x = smul a (smul b x)
  D_zero : D mzero = mzero
  D_add : ∀ x y : M, D (madd x y) = madd (D x) (D y)
  D_smul : ∀ (a : K) (x : M), D (smul a x) = madd (smul a (D x)) (smul (ctx.δ.toFun a) x)
  S_zero : ∀ r : Fin k, S r mzero = mzero
  S_add : ∀ (r : Fin k) (x y : M), S r (madd x y) = madd (S r x) (S r y)
  S_smul : ∀ (r : Fin k) (a : K) (x : M), S r (smul a x) = smul ((ctx.σ r).toFun a) (S r x)
  S_D : ∀ (r : Fin k) (x : M), S r (D x) = smul (CoreDivRing.inv (ctx.u r)) (D (S r x))
  S_comm : ∀ (r s : Fin k) (x : M), S r (S s x) = S s (S r x)

def CoreDDModuleCtx.toDiffSkewModule {K : Type u} [CoreField K] {k : Nat}
    {ctx : CoreDDFieldCtx K k} {M : Type v} (mctx : CoreDDModuleCtx ctx M) :
    SkewModule (InjRingEndo.id K) ctx.δ M where
  mzero := mctx.mzero
  madd := mctx.madd
  smul := mctx.smul
  top := mctx.D
  madd_assoc := mctx.madd_assoc
  mzero_add := mctx.mzero_add
  madd_zero := mctx.madd_zero
  madd_comm := mctx.madd_comm
  smul_zero := mctx.smul_zero
  zero_smul := mctx.zero_smul
  one_smul := mctx.one_smul
  smul_add := mctx.smul_add
  add_smul := mctx.add_smul
  mul_smul := mctx.mul_smul
  top_zero := mctx.D_zero
  top_add := mctx.D_add
  top_smul := mctx.D_smul

/-- Key semilinearity lemma: `S_r (P · m) = (liftToDiffOp σ_r P) · (S_r m)` for all `P ∈ K⟨D⟩`. -/
theorem CoreDDModuleCtx.S_eval_diffOp {K : Type u} [CoreField K] {k : Nat}
    {ctx : CoreDDFieldCtx K k} {M : Type v} (mctx : CoreDDModuleCtx ctx M)
    (r : Fin k) (P : SkewPoly K (InjRingEndo.id K) ctx.δ) (m : M) :
    mctx.S r (SkewPoly.evalList mctx.toDiffSkewModule P.coeffs m) =
    SkewPoly.evalList mctx.toDiffSkewModule
      ((ctx.toEndoFamily.endo r).toFun P).coeffs (mctx.S r m) := by
  let mod := mctx.toDiffSkewModule
  let lmod := DiffOpLift.liftModule (ctx.σ r) ctx.δ (ctx.u r) (ctx.hu_ne r) (ctx.δ_σ r)
  -- Helper: evalList mod (evalList lmod p R) x = evalList mod (evalList lmod p 1) (evalList mod R x)
  have heval_lmod : ∀ (p : List K) (R : SkewPoly K (InjRingEndo.id K) ctx.δ) (x : M),
      SkewPoly.evalList mod (SkewPoly.evalList lmod p R).coeffs x =
      SkewPoly.evalList mod (SkewPoly.evalList lmod p SkewPoly.one).coeffs
        (SkewPoly.evalList mod R.coeffs x) := by
    intro p R x
    have h1 : R = CoreRing.mul SkewPoly.one R := (CoreRing.one_mul R).symm
    have h2 : SkewPoly.evalList lmod p R =
              CoreRing.mul (SkewPoly.evalList lmod p SkewPoly.one) R := by
      conv => lhs; rw [h1]
      exact DiffOpLift.evalList_right_mul (ctx.σ r) ctx.δ (ctx.u r) (ctx.hu_ne r) (ctx.δ_σ r) p SkewPoly.one R
    rw [h2]
    exact SkewPoly.evalList_mul mod (SkewPoly.evalList lmod p SkewPoly.one).norm R.norm x
  -- Induction on P.coeffs
  have hmain : ∀ (p : List K) (x : M),
      mctx.S r (SkewPoly.evalList mod p x) =
      SkewPoly.evalList mod (SkewPoly.evalList lmod p SkewPoly.one).coeffs (mctx.S r x) := by
    intro p
    induction p with
    | nil => intro x; exact mctx.S_zero r
    | cons a ps ih =>
      intro x
      show mctx.S r (mctx.madd (mctx.smul a x) (SkewPoly.evalList mod ps (mctx.D x))) =
           SkewPoly.evalList mod
             (SkewPoly.add (SkewPoly.mul (SkewPoly.const ((ctx.σ r).toFun a)) SkewPoly.one)
               (SkewPoly.evalList lmod ps
                 (SkewPoly.mul (SkewPoly.monomial 1 (CoreDivRing.inv (ctx.u r))) SkewPoly.one))).coeffs
             (mctx.S r x)
      rw [mctx.S_add, mctx.S_smul, ih (mctx.D x), mctx.S_D]
      change mctx.madd _ _ = SkewPoly.evalList mod
        (SkewList.add (SkewPoly.mul (SkewPoly.const ((ctx.σ r).toFun a)) SkewPoly.one).coeffs
          (SkewPoly.evalList lmod ps (SkewPoly.mul (SkewPoly.monomial 1 (CoreDivRing.inv (ctx.u r))) SkewPoly.one)).coeffs)
        (mctx.S r x)
      rw [SkewPoly.evalList_add mod (SkewPoly.mul _ _).norm (SkewPoly.evalList lmod ps _).norm]
      congr 1
      · have h1 : SkewPoly.mul (SkewPoly.const ((ctx.σ r).toFun a) : SkewPoly K (InjRingEndo.id K) ctx.δ) SkewPoly.one = SkewPoly.const ((ctx.σ r).toFun a) := CoreRing.mul_one _
        rw [h1]
        show mctx.smul ((ctx.σ r).toFun a) (mctx.S r x) =
             SkewPoly.evalList mod (SkewList.const ((ctx.σ r).toFun a)) (mctx.S r x)
        unfold SkewList.const
        if ha : (ctx.σ r).toFun a = CoreRing.zero then
          rw [ha]; simp [SkewPoly.evalList, mod, CoreDDModuleCtx.toDiffSkewModule, mctx.zero_smul]
        else
          simp [ha, SkewPoly.evalList, mod, CoreDDModuleCtx.toDiffSkewModule, mctx.madd_zero]
      · have h1 : SkewPoly.mul (SkewPoly.monomial 1 (CoreDivRing.inv (ctx.u r)) : SkewPoly K (InjRingEndo.id K) ctx.δ) SkewPoly.one = SkewPoly.monomial 1 (CoreDivRing.inv (ctx.u r)) := CoreRing.mul_one _
        rw [h1, heval_lmod ps (SkewPoly.monomial 1 (CoreDivRing.inv (ctx.u r))) (mctx.S r x)]
        congr 1
        have huinv : CoreDivRing.inv (ctx.u r) ≠ CoreRing.zero := CoreDivRing.inv_ne_zero (ctx.hu_ne r)
        show mctx.smul (CoreDivRing.inv (ctx.u r)) (mctx.D (mctx.S r x)) =
             SkewPoly.evalList mod (SkewList.monomial 1 (CoreDivRing.inv (ctx.u r))) (mctx.S r x)
        simp [SkewList.monomial, SkewList.const, huinv, SkewPoly.evalList, mod,
              CoreDDModuleCtx.toDiffSkewModule, mctx.zero_smul, mctx.mzero_add, mctx.madd_zero]
  exact hmain P.coeffs m

/-- Convert a `CoreDDModuleCtx ctx M` into an `IterShiftModule ctx.toEndoFamily M`. -/
def CoreDDModuleCtx.toIterShiftModule {K : Type u} [CoreField K] {k : Nat}
    {ctx : CoreDDFieldCtx K k} {M : Type v} (mctx : CoreDDModuleCtx ctx M) :
    IterShiftModule ctx.toEndoFamily M where
  mzero := mctx.mzero
  madd := mctx.madd
  smul := fun P x => SkewPoly.evalList mctx.toDiffSkewModule P.coeffs x
  S := mctx.S
  madd_assoc := mctx.madd_assoc
  mzero_add := mctx.mzero_add
  madd_zero := mctx.madd_zero
  madd_comm := mctx.madd_comm
  smul_zero := fun P => SkewPoly.evalList_zero_elem mctx.toDiffSkewModule P.coeffs
  zero_smul := fun _ => rfl
  one_smul := fun x => by
    show mctx.madd (mctx.smul CoreRing.one x) mctx.mzero = x
    rw [mctx.one_smul, mctx.madd_zero]
  smul_add := fun P x y => by
    induction P.coeffs generalizing x y with
    | nil => exact (mctx.mzero_add mctx.mzero).symm
    | cons a ps ih =>
      show mctx.madd (mctx.smul a (mctx.madd x y))
             (SkewPoly.evalList mctx.toDiffSkewModule ps (mctx.D (mctx.madd x y))) =
           mctx.madd (mctx.madd (mctx.smul a x) (SkewPoly.evalList mctx.toDiffSkewModule ps (mctx.D x)))
             (mctx.madd (mctx.smul a y) (SkewPoly.evalList mctx.toDiffSkewModule ps (mctx.D y)))
      rw [mctx.smul_add, mctx.D_add, ih]
      rw [mctx.madd_assoc, ← mctx.madd_assoc (mctx.smul a y),
          mctx.madd_comm (mctx.smul a y), mctx.madd_assoc, ← mctx.madd_assoc]
  add_smul := fun P Q x => SkewPoly.evalList_add mctx.toDiffSkewModule P.norm Q.norm x
  mul_smul := fun P Q x => SkewPoly.evalList_mul mctx.toDiffSkewModule P.norm Q.norm x
  S_zero := mctx.S_zero
  S_add := mctx.S_add
  S_smul := fun r P x => mctx.S_eval_diffOp r P x
  S_comm := mctx.S_comm

/-- `CorePushforward.OreAction` of `MultiOre ctx = K⟨D, S₁, …, S_k⟩` on any `CoreDDModuleCtx`. -/
def CoreDDModuleCtx.toOreAction {K : Type u} [CoreField K] {k : Nat}
    {ctx : CoreDDFieldCtx K k} {M : Type v} (mctx : CoreDDModuleCtx ctx M) :
    CorePushforward.OreAction (MultiOre.toLeftOreAlgebra ctx) M :=
  IterShiftModule.toOreAction k mctx.toIterShiftModule

theorem IterShiftModule.toOreAction_eval_zero :
    (k : Nat) → {R : Type u} → [LeftOreDomain R] → {fam : CommEndoFamily R k} →
    {M : Type v} → (mod : IterShiftModule fam M) → (P : IterShiftOre k R fam) →
    (IterShiftModule.toOreAction k mod).eval P mod.mzero = mod.mzero
  | 0, _, _, _, _, mod, P => mod.smul_zero P
  | k + 1, _, _, _, _, mod, P => IterShiftModule.toOreAction_eval_zero k mod.step P

theorem CoreDDModuleCtx.toOreAction_eval_zero {K : Type u} [CoreField K] {k : Nat}
    {ctx : CoreDDFieldCtx K k} {M : Type v} (mctx : CoreDDModuleCtx ctx M)
    (P : MultiOre ctx) :
    mctx.toOreAction.eval P mctx.mzero = mctx.mzero :=
  IterShiftModule.toOreAction_eval_zero k mctx.toIterShiftModule P

end CoreConcrete
