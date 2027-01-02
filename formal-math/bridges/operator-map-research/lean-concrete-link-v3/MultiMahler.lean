import RatFunc
import MultiGenOre
import CoupledInstances

/-!
# Multi-Generator Mahler Ore Algebras Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩ (Pure Core Lean 4.34.1)

Instantiates `CoreDDFieldCtx (RatFunc Q) k` and `MultiOre` for arbitrary families of
commuting Mahler substitutions `S_{m_r} : x ↦ x^{m_r}` (`m_r ≥ 1`) with non-constant
twists `u_r = m_r · x^{m_r - 1}`, and specializes to `Q(x)⟨D, S_2, S_3⟩` with a
genuinely coupled three-generator seed `L_{2,3}` annihilating `f(x) = 1/(1 - x) ≠ 0`.

Zero Mathlib, zero Std/Batteries, zero `Classical.choice`, zero `sorry`.
-/

namespace CoreConcrete

-- ============================================================================
-- Section 1: Elementary choice-free Nat and Poly.substPow lemmas
-- ============================================================================

private theorem nat_sub_one_add_mul_sub_one {m₁ m₂ : Nat} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    (m₁ - 1) + m₁ * (m₂ - 1) = m₁ * m₂ - 1 := by
  cases m₁ with
  | zero => exact absurd h₁ (by decide)
  | succ a =>
    cases m₂ with
    | zero => exact absurd h₂ (by decide)
    | succ b =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_comm a (Nat.succ a * b)]
      rfl

private theorem nat_add_sub_one_mul {m k : Nat} (hm : 1 ≤ m) :
    Nat.succ ((m - 1) + m * k) = m * (k + 1) := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ a =>
    simp only [Nat.add_sub_cancel, Nat.mul_succ]
    rw [Nat.add_comm a (Nat.succ a * k), ← Nat.add_succ]

theorem natCast_add {R : Type u} [CoreRing R] (a b : Nat) :
    CoreRing.add (CoreRing.natCast a : R) (CoreRing.natCast b) = CoreRing.natCast (a + b) := by
  induction b with
  | zero =>
    show CoreRing.add (CoreRing.natCast a : R) CoreRing.zero = CoreRing.natCast (a + 0)
    rw [CoreRing.add_zero, Nat.add_zero]
  | succ n ih =>
    show CoreRing.add (CoreRing.natCast a : R) (CoreRing.add (CoreRing.natCast n) CoreRing.one) =
         CoreRing.add (CoreRing.natCast (a + n)) CoreRing.one
    rw [← CoreRing.add_assoc, ih]

theorem natCast_mul {R : Type u} [CoreRing R] (a b : Nat) :
    CoreRing.mul (CoreRing.natCast a : R) (CoreRing.natCast b) = CoreRing.natCast (a * b) := by
  induction b with
  | zero =>
    show CoreRing.mul (CoreRing.natCast a : R) CoreRing.zero = CoreRing.zero
    exact CoreRing.mul_zero _
  | succ n ih =>
    show CoreRing.mul (CoreRing.natCast a : R) (CoreRing.add (CoreRing.natCast n) CoreRing.one) =
         CoreRing.natCast (a * n + a)
    rw [CoreRing.left_distrib, CoreRing.mul_one, ih, natCast_add]

section MultiMahlerPoly

variable {K : Type u} [CoreField K]

theorem shift_add_nat (a b : Nat) (r : List K) :
    SkewList.shift a (SkewList.shift b r) = SkewList.shift (a + b) r := by
  induction a with
  | zero =>
    show SkewList.shift b r = SkewList.shift (0 + b) r
    rw [Nat.zero_add]
  | succ j ih =>
    show SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.shift b r)) =
         SkewList.shift (Nat.succ j + b) r
    rw [ih, Nat.succ_add]
    rfl

theorem monomial_zero_coeff (k : Nat) :
    SkewList.monomial k (CoreRing.zero : K) = [] := by
  cases k with
  | zero => simp [SkewList.monomial, SkewList.const]
  | succ _ => simp [SkewList.monomial]

theorem monomial_succ_eq_scons (k : Nat) (c : K) :
    SkewList.monomial (k + 1) c = SkewList.scons CoreRing.zero (SkewList.monomial k c) := by
  if hc : c = CoreRing.zero then
    subst hc
    rw [monomial_zero_coeff (k + 1), monomial_zero_coeff k]
    simp [SkewList.scons]
  else
    have hne : SkewList.monomial k c ≠ [] := by
      cases k with
      | zero => simp [SkewList.monomial, SkewList.const, hc]
      | succ _ => simp [SkewList.monomial, hc]
    cases hm : SkewList.monomial k c with
    | nil => exact absurd hm hne
    | cons x xs =>
      simp only [SkewList.scons]
      show (if c = CoreRing.zero then [] else CoreRing.zero :: SkewList.monomial k c) = CoreRing.zero :: x :: xs
      simp [hm, hc]

theorem shift_monomial (n d : Nat) (c : K) :
    SkewList.shift n (SkewList.monomial d c) = SkewList.monomial (n + d) c := by
  induction n with
  | zero =>
    show SkewList.monomial d c = SkewList.monomial (0 + d) c
    rw [Nat.zero_add]
  | succ j ih =>
    show SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.monomial d c)) =
         SkewList.monomial (Nat.succ j + d) c
    rw [ih, ← monomial_succ_eq_scons, Nat.succ_add]

theorem substPowList_shift (m k : Nat) (hm : 1 ≤ m) (r : List K) :
    Poly.substPowList m (SkewList.shift k r) = SkewList.shift (m * k) (Poly.substPowList m r) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, SkewList.shift]
  | succ j ih =>
    show Poly.substPowList m (SkewList.scons CoreRing.zero (SkewList.shift j r)) =
         SkewList.shift (m * (j + 1)) (Poly.substPowList m r)
    rw [Poly.substPowList_scons, ih, shift_add_nat]
    show SkewList.shift (Nat.succ ((m - 1) + m * j)) (Poly.substPowList m r) =
         SkewList.shift (m * (j + 1)) (Poly.substPowList m r)
    rw [nat_add_sub_one_mul hm]

theorem substPowList_comp (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (p : List K) :
    Poly.substPowList m₁ (Poly.substPowList m₂ p) = Poly.substPowList (m₁ * m₂) p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    show Poly.substPowList m₁ (SkewList.scons a (SkewList.shift (m₂ - 1) (Poly.substPowList m₂ ps))) =
         SkewList.scons a (SkewList.shift (m₁ * m₂ - 1) (Poly.substPowList (m₁ * m₂) ps))
    rw [Poly.substPowList_scons, substPowList_shift m₁ (m₂ - 1) h₁, ih, shift_add_nat,
        nat_sub_one_add_mul_sub_one h₁ h₂]

theorem substPow_comp (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (p : Poly K) :
    Poly.substPow m₁ (Poly.substPow m₂ p) = Poly.substPow (m₁ * m₂) p :=
  SkewPoly.ext (substPowList_comp m₁ m₂ h₁ h₂ p.coeffs)

theorem substPow_comm (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (p : Poly K) :
    Poly.substPow m₁ (Poly.substPow m₂ p) = Poly.substPow m₂ (Poly.substPow m₁ p) := by
  rw [substPow_comp m₁ m₂ h₁ h₂, substPow_comp m₂ m₁ h₂ h₁, Nat.mul_comm]

theorem ratFunc_substPow_comm (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (x : RatFunc K) :
    (RatFunc.substPow m₁ h₁).toFun ((RatFunc.substPow m₂ h₂).toFun x) =
    (RatFunc.substPow m₂ h₂).toFun ((RatFunc.substPow m₁ h₁).toFun x) :=
  RatFunc.liftEndo_comm (Poly.substPowEndo m₁ h₁) (Poly.substPowEndo m₂ h₂)
    (fun p => substPow_comm m₁ m₂ h₁ h₂ p) x

theorem substPowList_monomial (m k : Nat) (hm : 1 ≤ m) (c : K) :
    Poly.substPowList m (SkewList.monomial k c) = SkewList.monomial (m * k) c := by
  induction k with
  | zero =>
    unfold SkewList.monomial SkewList.const
    simp only [Nat.mul_zero]
    if hc : c = CoreRing.zero then
      simp [hc, Poly.substPowList]
    else
      simp [hc, Poly.substPowList, SkewList.shift_nil, SkewList.scons]
  | succ j ih =>
    rw [monomial_succ_eq_scons, Poly.substPowList_scons, ih]
    show SkewList.shift (Nat.succ (m - 1)) (SkewList.monomial (m * j) c) =
         SkewList.monomial (m * (j + 1)) c
    rw [shift_monomial]
    have hidx : Nat.succ (m - 1) + m * j = m * (j + 1) := by
      cases m with
      | zero => exact absurd hm (by decide)
      | succ a =>
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
        rw [Nat.add_comm]
    rw [hidx]

theorem smul_monomial (c₁ : K) (k : Nat) (c₂ : K) :
    SkewList.smul c₁ (SkewList.monomial k c₂) = SkewList.monomial k (CoreRing.mul c₁ c₂) := by
  induction k with
  | zero =>
    unfold SkewList.monomial SkewList.const
    if hc₂ : c₂ = CoreRing.zero then
      subst hc₂; rw [CoreRing.mul_zero]; simp [SkewList.smul_nil]
    else if hc₁ : c₁ = CoreRing.zero then
      subst hc₁; rw [CoreRing.zero_mul]; simp [SkewList.smul_zero_coeff]
    else
      have hne : CoreRing.mul c₁ c₂ ≠ CoreRing.zero := CoreDivRing.mul_ne_zero hc₁ hc₂
      simp [hc₁, hc₂, hne, SkewList.smul]
  | succ j ih =>
    rw [monomial_succ_eq_scons, SkewList.smul_scons, CoreRing.mul_zero, ih, ← monomial_succ_eq_scons]

theorem poly_mul_monomial (k₁ k₂ : Nat) (c₁ c₂ : K) :
    SkewPoly.mul (SkewPoly.monomial k₁ c₁ : Poly K) (SkewPoly.monomial k₂ c₂) =
      SkewPoly.monomial (k₁ + k₂) (CoreRing.mul c₁ c₂) := by
  apply SkewPoly.ext
  show SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) (SkewList.monomial k₁ c₁) (SkewList.monomial k₂ c₂) =
       SkewList.monomial (k₁ + k₂) (CoreRing.mul c₁ c₂)
  induction k₁ with
  | zero =>
    simp only [Nat.zero_add]
    if hc₁ : c₁ = CoreRing.zero then
      subst hc₁
      rw [CoreRing.zero_mul, monomial_zero_coeff 0, monomial_zero_coeff k₂]
      rfl
    else
      have h0 : SkewList.monomial 0 c₁ = [c₁] := by simp [SkewList.monomial, SkewList.const, hc₁]
      rw [h0]
      show SkewList.add (SkewList.smul c₁ (SkewList.monomial k₂ c₂)) [] = SkewList.monomial k₂ (CoreRing.mul c₁ c₂)
      rw [SkewList.add_nil_right]
      exact smul_monomial c₁ k₂ c₂
  | succ j ih =>
    rw [monomial_succ_eq_scons, SkewList.mul_scons, SkewList.smul_zero_coeff, SkewList.add_nil_left,
        Poly.mulT_eq_scons_zero (SkewList.normalized_monomial k₂ c₂),
        Poly.mul_scons_zero_right (SkewList.normalized_monomial j c₁) (SkewList.normalized_monomial k₂ c₂),
        ih, ← monomial_succ_eq_scons, Nat.succ_add]

theorem ratFunc_ofPoly_mul (p q : Poly K) :
    CoreRing.mul (RatFunc.ofPoly p) (RatFunc.ofPoly q) = RatFunc.ofPoly (SkewPoly.mul p q) := by
  apply RatFunc.mk_eq_iff.mpr
  change CoreRing.mul (SkewPoly.mul p q) (CoreRing.one : Poly K) =
         CoreRing.mul (SkewPoly.mul p q) (CoreRing.mul CoreRing.one CoreRing.one)
  rw [CoreRing.mul_one (CoreRing.one : Poly K)]

theorem ratFunc_substPow_ofPoly (m : Nat) (hm : 1 ≤ m) (p : Poly K) :
    (RatFunc.substPow m hm).toFun (RatFunc.ofPoly p) = RatFunc.ofPoly (Poly.substPow m p) := by
  apply RatFunc.mk_eq_iff.mpr
  have h1 : Poly.substPow m (SkewPoly.one : Poly K) = SkewPoly.one :=
    (Poly.substPowEndo m hm).map_one
  change SkewPoly.mul (Poly.substPow m p) SkewPoly.one =
         SkewPoly.mul (Poly.substPow m p) (Poly.substPow m SkewPoly.one)
  rw [h1]

theorem ratFunc_mahler_u_comm (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    CoreRing.mul
      (RatFunc.ofPoly (SkewPoly.monomial (m₁ - 1) (CoreRing.natCast m₁ : K)))
      ((RatFunc.substPow m₁ h₁).toFun
        (RatFunc.ofPoly (SkewPoly.monomial (m₂ - 1) (CoreRing.natCast m₂ : K)))) =
    CoreRing.mul
      (RatFunc.ofPoly (SkewPoly.monomial (m₂ - 1) (CoreRing.natCast m₂ : K)))
      ((RatFunc.substPow m₂ h₂).toFun
        (RatFunc.ofPoly (SkewPoly.monomial (m₁ - 1) (CoreRing.natCast m₁ : K)))) := by
  rw [ratFunc_substPow_ofPoly, ratFunc_substPow_ofPoly, ratFunc_ofPoly_mul, ratFunc_ofPoly_mul]
  congr 1
  have hsub1 : Poly.substPow m₁ (SkewPoly.monomial (m₂ - 1) (CoreRing.natCast m₂ : K)) =
               SkewPoly.monomial (m₁ * (m₂ - 1)) (CoreRing.natCast m₂) :=
    SkewPoly.ext (substPowList_monomial m₁ (m₂ - 1) h₁ _)
  have hsub2 : Poly.substPow m₂ (SkewPoly.monomial (m₁ - 1) (CoreRing.natCast m₁ : K)) =
               SkewPoly.monomial (m₂ * (m₁ - 1)) (CoreRing.natCast m₁) :=
    SkewPoly.ext (substPowList_monomial m₂ (m₁ - 1) h₂ _)
  rw [hsub1, hsub2, poly_mul_monomial, poly_mul_monomial,
      nat_sub_one_add_mul_sub_one h₁ h₂, nat_sub_one_add_mul_sub_one h₂ h₁,
      natCast_mul, natCast_mul, Nat.mul_comm m₁ m₂]

end MultiMahlerPoly

-- ============================================================================
-- Section 2: Arbitrary k-generator Multi-Mahler Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩
-- ============================================================================

private theorem q_natCast_ne_zero_of_ge_one {m : Nat} (hm : 1 ≤ m) :
    (CoreRing.natCast m : Q) ≠ Q.zero := by
  have hnat : ∀ n : Nat, (CoreRing.natCast n : Q) = Q.ofNat n := by
    intro n
    induction n with
    | zero => rfl
    | succ j ih =>
      show Q.add (CoreRing.natCast j) Q.one = Q.ofNat (j + 1)
      rw [ih]
      apply Q.eq_iff.mpr
      show (Q.add (Q.ofNat j) Q.one).num * (Q.ofNat (j + 1)).den =
           (Q.ofNat (j + 1)).num * (Q.add (Q.ofNat j) Q.one).den
      have hd := Q.mk'_num_den ((j : Int) * 1 + 1 * 1) (1 * 1) (by decide)
      have hmul : (j : Int) * 1 + 1 * 1 = ((j + 1 : Nat) : Int) := by
        rw [Int.mul_one, Int.mul_one]; rfl
      rw [hmul] at hd
      show (Q.mk' ((j : Int) * 1 + 1 * 1) (1 * 1) (by decide)).num * ((1 : Nat) : Int) =
           ((j + 1 : Nat) : Int) * ((Q.mk' ((j : Int) * 1 + 1 * 1) (1 * 1) (by decide)).den : Int)
      have hnum : Q.mk' ((j : Int) * 1 + 1 * 1) (1 * 1) (by decide) = Q.mk' ((j + 1 : Nat) : Int) (1 * 1) (by decide) := by
        rw [hmul]
      rw [hnum]
      exact hd
  rw [hnat m]
  intro h
  have hnum := congrArg Q.num h
  cases m with
  | zero => exact absurd hm (by decide)
  | succ j => cases hnum

private theorem ofPoly_ne_zero {K : Type u} [CoreField K] {p : Poly K} (hp : p ≠ SkewPoly.zero) :
    RatFunc.ofPoly p ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul p (CoreRing.one : Poly K) = CoreRing.mul CoreRing.zero CoreRing.one at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  exact hp hrel

private theorem ofPoly_monomial_ne_zero_mm (k : Nat) {c : Q} (hc : c ≠ Q.zero) :
    (RatFunc.ofPoly (SkewPoly.monomial k c) : RatFunc Q) ≠ RatFunc.zero := by
  apply ofPoly_ne_zero
  intro h
  have hc' := congrArg SkewPoly.coeffs h
  cases k with
  | zero =>
    simp [SkewPoly.monomial, SkewList.monomial, SkewList.const, SkewPoly.zero] at hc'
    exact hc hc'
  | succ _ =>
    simp [SkewPoly.monomial, SkewList.monomial, SkewPoly.zero] at hc'
    exact hc hc'

/-- Multi-Mahler differential-difference field context on `Q(x)` for any `k`
    Mahler shifts `S_{m_r} : x ↦ x^{m_r}` (`m_r ≥ 1`) with non-constant twists
    `u_r = m_r · x^{m_r - 1}`. -/
def ratFuncMultiMahlerCtx {k : Nat} (ms : Fin k → Nat) (hms : ∀ r : Fin k, 1 ≤ ms r) :
    CoreDDFieldCtx (RatFunc Q) k where
  δ := RatFunc.deriv
  σ := fun r => RatFunc.substPow (ms r) (hms r)
  u := fun r => RatFunc.ofPoly (SkewPoly.monomial (ms r - 1) (CoreRing.natCast (ms r)))
  hu_ne := fun r => ofPoly_monomial_ne_zero_mm (ms r - 1) (q_natCast_ne_zero_of_ge_one (hms r))
  σ_comm := fun r s x => ratFunc_substPow_comm (ms r) (ms s) (hms r) (hms s) x
  δ_σ := fun r x => RatFunc.deriv_substPow (ms r) (hms r) x
  u_comm := fun r s => ratFunc_mahler_u_comm (ms r) (ms s) (hms r) (hms s)

/-- Concrete `LeftOreAlgebra` for `Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩`. -/
def ratFuncMultiMahlerLeftOre {k : Nat} (ms : Fin k → Nat) (hms : ∀ r : Fin k, 1 ≤ ms r) :
    CorePushforward.LeftOreAlgebra (MultiOre (ratFuncMultiMahlerCtx ms hms)) :=
  MultiOre.toLeftOreAlgebra (ratFuncMultiMahlerCtx ms hms)

/-- Concrete `CoreDDModuleCtx` for `Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩` acting on `Q(x)`. -/
def ratFuncMultiMahlerModule {k : Nat} (ms : Fin k → Nat) (hms : ∀ r : Fin k, 1 ≤ ms r) :
    CoreDDModuleCtx (ratFuncMultiMahlerCtx ms hms) (RatFunc Q) where
  mzero := RatFunc.zero
  madd := RatFunc.add
  smul := RatFunc.mul
  D := RatFunc.deriv.toFun
  S := fun r => (RatFunc.substPow (ms r) (hms r)).toFun
  madd_assoc := RatFunc.add_assoc
  mzero_add := RatFunc.zero_add
  madd_zero := RatFunc.add_zero
  madd_comm := RatFunc.add_comm
  smul_zero := CoreRing.mul_zero
  zero_smul := CoreRing.zero_mul
  one_smul := RatFunc.one_mul
  smul_add := RatFunc.left_distrib
  add_smul := RatFunc.right_distrib
  mul_smul := RatFunc.mul_assoc
  D_zero := RatFunc.deriv.map_zero
  D_add := RatFunc.deriv.map_add
  D_smul := RatFunc.deriv.map_mul
  S_zero := fun r => (RatFunc.substPow (ms r) (hms r)).map_zero
  S_add := fun r => (RatFunc.substPow (ms r) (hms r)).map_add
  S_smul := fun r => (RatFunc.substPow (ms r) (hms r)).map_mul
  S_D := fun r x => by
    have h := RatFunc.deriv_substPow (ms r) (hms r) x
    have hu : (RatFunc.ofPoly (SkewPoly.monomial (ms r - 1) (CoreRing.natCast (ms r))) : RatFunc Q) ≠ RatFunc.zero :=
      ofPoly_monomial_ne_zero_mm (ms r - 1) (q_natCast_ne_zero_of_ge_one (hms r))
    rw [h]
    show (RatFunc.substPow (ms r) (hms r)).toFun (RatFunc.deriv.toFun x) =
         CoreRing.mul (CoreDivRing.inv (RatFunc.ofPoly (SkewPoly.monomial (ms r - 1) (CoreRing.natCast (ms r)))))
           (CoreRing.mul (RatFunc.ofPoly (SkewPoly.monomial (ms r - 1) (CoreRing.natCast (ms r))))
             ((RatFunc.substPow (ms r) (hms r)).toFun (RatFunc.deriv.toFun x)))
    rw [← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hu, CoreRing.one_mul]
  S_comm := fun r s x => ratFunc_substPow_comm (ms r) (ms s) (hms r) (hms s) x

/-- Concrete `CorePushforward.OreAction` of `Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩` on `Q(x)`. -/
def ratFuncMultiMahlerAction {k : Nat} (ms : Fin k → Nat) (hms : ∀ r : Fin k, 1 ≤ ms r) :
    CorePushforward.OreAction (ratFuncMultiMahlerLeftOre ms hms) (RatFunc Q) :=
  (ratFuncMultiMahlerModule ms hms).toOreAction

-- ============================================================================
-- Section 3: Concrete Instantiation Q(x)⟨D, S_2, S_3⟩ and Coupled Seed
-- ============================================================================

namespace MultiMahlerSeeds

/-- Mahler exponents `m₀ = 2, m₁ = 3`. -/
def ms23 : Fin 2 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

theorem hms23 : ∀ r : Fin 2, 1 ≤ ms23 r
  | ⟨0, _⟩ => Nat.le_succ 1
  | ⟨1, _⟩ => Nat.le_succ_of_le (Nat.le_succ 1)

abbrev Mahler23Ctx := ratFuncMultiMahlerCtx ms23 hms23
abbrev Mahler23Alg := MultiOre Mahler23Ctx
abbrev Mahler23Layer0 := SkewPoly (RatFunc Q) (InjRingEndo.id (RatFunc Q)) RatFunc.deriv
abbrev Mahler23Layer1 := SkewPoly Mahler23Layer0
  (DiffOpLift.liftToDiffOp (RatFunc.substPow 2 (by decide)) RatFunc.deriv
    (RatFunc.ofPoly (SkewPoly.monomial 1 (CoreRing.natCast 2)))
    (Mahler23Ctx.hu_ne ⟨0, by decide⟩) (Mahler23Ctx.δ_σ ⟨0, by decide⟩))
  (SkewDeriv.zero _)

/-- `Q(x)⟨D, S_2, S_3⟩` as a concrete `LeftOreAlgebra`. -/
def mahler23LeftOre : CorePushforward.LeftOreAlgebra Mahler23Alg :=
  ratFuncMultiMahlerLeftOre ms23 hms23

/-- Concrete action of `Q(x)⟨D, S_2, S_3⟩` on `Q(x)`. -/
def mahler23Action : CorePushforward.OreAction mahler23LeftOre (RatFunc Q) :=
  ratFuncMultiMahlerAction ms23 hms23

-- Polynomials in Q[x] embedded in Q(x)
private def poly1mx : Poly Q := ⟨[Q.one, Q.neg Q.one], show Q.neg Q.one ≠ Q.zero by decide⟩
private def poly1px : Poly Q := ⟨[Q.one, Q.one], show Q.one ≠ Q.zero by decide⟩
private def poly1pxpx2 : Poly Q := ⟨[Q.one, Q.one, Q.one], show Q.one ≠ Q.zero by decide⟩

private theorem poly1mx_ne_zero : poly1mx ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

private theorem poly1pxpx2_ne_zero : poly1pxpx2 ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- `f(x) = 1 / (1 - x) ∈ Q(x)`, the geometric series rational function. -/
def geomRat : RatFunc Q := RatFunc.mk SkewPoly.one poly1mx poly1mx_ne_zero

theorem geomRat_ne_zero : geomRat ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul (CoreRing.one : Poly Q) CoreRing.one = CoreRing.mul CoreRing.zero poly1mx at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  have hc := congrArg SkewPoly.coeffs hrel
  simp [CoreRing.one, CoreRing.zero, SkewPoly.one, SkewPoly.zero] at hc

-- Coefficients of L_{2,3} = ((1 - x) D - 3) + (1 + x) S_2 + (1 + x + x^2) S_3
private def rf1mx : RatFunc Q := RatFunc.ofPoly poly1mx
private def rf1px : RatFunc Q := RatFunc.ofPoly poly1px
private def rf1pxpx2 : RatFunc Q := RatFunc.ofPoly poly1pxpx2
private def rfNeg3 : RatFunc Q := RatFunc.ofConst (Q.ofInt (-3))

private theorem rf1mx_ne_zero : rf1mx ≠ RatFunc.zero := ofPoly_ne_zero poly1mx_ne_zero
private theorem rf1pxpx2_ne_zero : rf1pxpx2 ≠ RatFunc.zero := ofPoly_ne_zero poly1pxpx2_ne_zero

/-- `(1 - x) D - 3 ∈ Q(x)⟨D⟩`. -/
def L23_dPart : Mahler23Layer0 :=
  ⟨[rfNeg3, rf1mx], rf1mx_ne_zero⟩

/-- `(1 + x) ∈ Q(x)⟨D⟩`. -/
def L23_s2Coeff : Mahler23Layer0 :=
  SkewPoly.const rf1px

/-- `((1 - x) D - 3) + (1 + x) S_2 ∈ Q(x)⟨D, S_2⟩`. -/
def L23_s3c0 : Mahler23Layer1 :=
  SkewPoly.add (SkewPoly.const L23_dPart) (SkewPoly.monomial 1 L23_s2Coeff)

/-- `(1 + x + x^2) ∈ Q(x)⟨D, S_2⟩`. -/
def L23_s3c1 : Mahler23Layer1 :=
  SkewPoly.const (SkewPoly.const rf1pxpx2)

theorem L23_s3c1_ne_zero : L23_s3c1 ≠ SkewPoly.zero := by
  intro h
  have hc := congrArg SkewPoly.coeffs h
  have h1 : (SkewPoly.const rf1pxpx2 : Mahler23Layer0) ≠ SkewPoly.zero := by
    intro h0
    have hc0 := congrArg SkewPoly.coeffs h0
    simp only [SkewPoly.const, SkewList.const, SkewPoly.zero] at hc0
    if hz : rf1pxpx2 = CoreRing.zero then exact rf1pxpx2_ne_zero hz
    else simp [hz] at hc0
  change SkewList.const (SkewPoly.const rf1pxpx2 : Mahler23Layer0) = [] at hc
  unfold SkewList.const at hc
  if hz : (SkewPoly.const rf1pxpx2 : Mahler23Layer0) = CoreRing.zero then exact h1 hz
  else
    simp only [hz, ↓reduceIte] at hc
    cases hc

/-- Genuinely coupled three-generator Mahler-differential operator:
    `L_{2,3} = (1 + x + x^2) S_3 + (1 + x) S_2 + (1 - x) D - 3 ∈ Q(x)⟨D, S_2, S_3⟩`. -/
def L_mahler23 : Mahler23Alg :=
  ⟨[L23_s3c0, L23_s3c1], L23_s3c1_ne_zero⟩

theorem L_mahler23_ne_zero : L_mahler23 ≠ mahler23LeftOre.zero := by
  intro h
  have hc := congrArg SkewPoly.coeffs h
  cases hc

/-- Exact evaluation: `L_{2,3}(1/(1 - x)) = 0` in `Q(x)`. -/
theorem L_mahler23_annihilates_geomRat :
    mahler23Action.eval L_mahler23 geomRat = RatFunc.zero := by
  decide

/-- Nontriviality witness: `L_{2,3}(1) ≠ 0` (in fact `L_{2,3}(1) = x^2 + 2x - 1`). -/
theorem L_mahler23_nontrivial :
    mahler23Action.eval L_mahler23 RatFunc.one ≠ RatFunc.zero := by
  decide

/-- All-words homogeneous pushforward for the three-generator coupled Mahler seed `L_{2,3}`
    on `Q(x)`: for any word `w` in `{DIFF, INT, MUL_P, ...}` mapping `f` to `g`,
    if `L_{2,3}(f) = 0` then there exists a nonzero `L' ∈ Q(x)⟨D, S_2, S_3⟩` with `L'(g) = 0`. -/
theorem mahler23_all_words_hom
    (f g : RatFunc Q)
    (hf : mahler23Action.eval L_mahler23 f = RatFunc.zero)
    (w : List (CorePushforward.Step mahler23LeftOre))
    (hw : CorePushforward.WordRel mahler23Action w f g) :
    ∃ L' : Mahler23Alg, L' ≠ mahler23LeftOre.zero ∧
      mahler23Action.eval L' g = RatFunc.zero :=
  CorePushforward.pushforward_word_hom mahler23Action RatFunc.zero
    (fun P => (ratFuncMultiMahlerModule ms23 hms23).toOreAction_eval_zero P)
    L_mahler23_ne_zero hf hw

/-- Concrete specialization to the explicit nonzero witness `f(x) = 1/(1 - x)`:
    every pushforward image `g` of `1/(1 - x)` under any word `w` is annihilated
    by some nonzero operator `L' ∈ Q(x)⟨D, S_2, S_3⟩`. -/
theorem mahler23_geomRat_all_words_hom
    (g : RatFunc Q)
    (w : List (CorePushforward.Step mahler23LeftOre))
    (hw : CorePushforward.WordRel mahler23Action w geomRat g) :
    ∃ L' : Mahler23Alg, L' ≠ mahler23LeftOre.zero ∧
      mahler23Action.eval L' g = RatFunc.zero :=
  mahler23_all_words_hom geomRat g L_mahler23_annihilates_geomRat w hw

end MultiMahlerSeeds

end CoreConcrete
