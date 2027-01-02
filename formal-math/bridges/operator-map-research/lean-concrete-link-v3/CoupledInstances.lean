import ConcreteInstances
import MultiGenOre

/-!
# Concrete Multi-Generator Coupled Ore Algebras & Seeds (Pure Lean 4 Core)

Instantiates `MultiOre` (`K⟨D, S₁, …, S_k⟩`) and `CoreDDModuleCtx.toOreAction` for:
1. Constant-coefficient multi-dilation algebra `Q⟨D, S_{c₁}, …, S_{c_k}⟩` acting on `FPS`.
2. Rational-function multi-dilation algebra `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩` acting on `Q(x)`.
3. Non-constant-twist Mahler+D algebra `Q(x)⟨D, S_m⟩` (twist `u = m · x^{m-1} ∈ Q(x)ˣ`) acting on `Q(x)`.

Proves all-words pushforward theorems (via `CorePushforward.pushforward_word_hom`) for
genuinely coupled multi-generator seeds from `/workspace/research/cgmp-proofs/seeds.c`:
- `A3_weierstrass_ps_analog` in `Q⟨D, S_{1/2}⟩` (on `FPS`) and `Q(x)⟨D, S_{1/2}⟩` (on `Q(x)`).
- `E1a_smooth_2_3` in `Q⟨D, S_{1/2}, S_{1/3}⟩` (3 coupled generators on `FPS`), together with
  its exact nonzero power-series solution `smooth23FPS` (`L_E1a · smooth23FPS = 0`).
- Coupled non-constant-twist Mahler+D operator `D · S_2 - 1` in `Q(x)⟨D, S_2⟩`.

Zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms, zero `Classical.choice`.
-/

namespace CoreConcrete

-- ============================================================================
-- Section 1: Q⟨D, S_{c₁}, …, S_{c_k}⟩ acting on FPS := Nat → Q
-- ============================================================================

/-- Constant-coefficient differential + `k`-dilation field context over `Q`. -/
def constDilCtx {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CoreDDFieldCtx Q k where
  δ := SkewDeriv.zero (InjRingEndo.id Q)
  σ := fun _ => InjRingEndo.id Q
  u := cs
  hu_ne := hcs
  σ_comm := fun _ _ _ => rfl
  δ_σ := fun r _ => (CoreRing.mul_zero (cs r)).symm
  u_comm := fun r s => Q.mul_comm (cs r) (cs s)

/-- Concrete `LeftOreAlgebra` for `Q⟨D, S_{c₁}, …, S_{c_k}⟩`. -/
def multiConstDilLeftOre {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CorePushforward.LeftOreAlgebra (MultiOre (constDilCtx cs hcs)) :=
  MultiOre.toLeftOreAlgebra (constDilCtx cs hcs)

/-- Helper: `(c⁻¹) * (c * x) = x` in `Q`. -/
private theorem q_inv_mul_cancel_left {c : Q} (hc : c ≠ Q.zero) (x : Q) :
    Q.mul (Q.inv c) (Q.mul c x) = x := by
  rw [← Q.mul_assoc, Q.inv_mul_cancel hc, Q.one_mul]

/-- `FPS := Nat → Q` as a `CoreDDModuleCtx` for `Q⟨D, S_{c₁}, …, S_{c_k}⟩`. -/
def constDilFpsModule {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CoreDDModuleCtx (constDilCtx cs hcs) FPS where
  mzero := FPS.zero
  madd := FPS.add
  smul := FPS.smul
  D := FPS.deriv
  S := fun r => FPS.dilate (cs r)
  madd_assoc := fun x y z => funext fun n => Q.add_assoc (x n) (y n) (z n)
  mzero_add := fun x => funext fun n => Q.zero_add (x n)
  madd_zero := fun x => funext fun n => Q.add_zero (x n)
  madd_comm := fun x y => funext fun n => Q.add_comm (x n) (y n)
  smul_zero := fun a => funext fun _ => CoreRing.mul_zero a
  zero_smul := fun x => funext fun n => CoreRing.zero_mul (x n)
  one_smul := fun x => funext fun n => Q.one_mul (x n)
  smul_add := fun a x y => funext fun n => Q.left_distrib a (x n) (y n)
  add_smul := fun a b x => funext fun n => Q.right_distrib a b (x n)
  mul_smul := fun a b x => funext fun n => Q.mul_assoc a b (x n)
  D_zero := funext fun n => CoreRing.mul_zero (Q.ofNat (n + 1))
  D_add := fun x y => funext fun n => Q.left_distrib (Q.ofNat (n + 1)) (x (n + 1)) (y (n + 1))
  D_smul := fun a x => funext fun n => by
    show Q.mul (Q.ofNat (n + 1)) (Q.mul a (x (n + 1))) =
         Q.add (Q.mul a (Q.mul (Q.ofNat (n + 1)) (x (n + 1)))) (Q.mul Q.zero (x n))
    have hz : Q.mul Q.zero (x n) = Q.zero := CoreRing.zero_mul (x n)
    rw [hz, Q.add_zero, ← Q.mul_assoc, Q.mul_comm (Q.ofNat (n + 1)) a, Q.mul_assoc]
  S_zero := fun r => funext fun n => CoreRing.mul_zero (CoreRing.npow (cs r) n)
  S_add := fun r x y => funext fun n => Q.left_distrib (CoreRing.npow (cs r) n) (x n) (y n)
  S_smul := fun r a x => funext fun n => by
    show Q.mul (CoreRing.npow (cs r) n) (Q.mul a (x n)) =
         Q.mul a (Q.mul (CoreRing.npow (cs r) n) (x n))
    rw [← Q.mul_assoc, Q.mul_comm (CoreRing.npow (cs r) n) a, Q.mul_assoc]
  S_D := fun r x => funext fun n => by
    show Q.mul (CoreRing.npow (cs r) n) (Q.mul (Q.ofNat (n + 1)) (x (n + 1))) =
         Q.mul (Q.inv (cs r)) (Q.mul (Q.ofNat (n + 1))
           (Q.mul (Q.mul (cs r) (CoreRing.npow (cs r) n)) (x (n + 1))))
    have hc : cs r ≠ Q.zero := hcs r
    -- Pull cs r to the front on RHS and cancel with Q.inv (cs r)
    rw [← Q.mul_assoc (Q.ofNat (n + 1)), ← Q.mul_assoc (Q.ofNat (n + 1)),
        Q.mul_comm (Q.ofNat (n + 1)) (cs r),
        Q.mul_assoc (cs r), Q.mul_assoc (cs r),
        q_inv_mul_cancel_left hc]
    rw [← Q.mul_assoc, Q.mul_comm (CoreRing.npow (cs r) n) (Q.ofNat (n + 1)), Q.mul_assoc]
  S_comm := fun r s x => funext fun n => by
    show Q.mul (CoreRing.npow (cs r) n) (Q.mul (CoreRing.npow (cs s) n) (x n)) =
         Q.mul (CoreRing.npow (cs s) n) (Q.mul (CoreRing.npow (cs r) n) (x n))
    rw [← Q.mul_assoc, Q.mul_comm (CoreRing.npow (cs r) n) (CoreRing.npow (cs s) n), Q.mul_assoc]

/-- Concrete `CorePushforward.OreAction` of `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `FPS`. -/
def multiConstDilFpsAction {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CorePushforward.OreAction (multiConstDilLeftOre cs hcs) FPS :=
  (constDilFpsModule cs hcs).toOreAction

-- ============================================================================
-- Section 2: Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩ acting on Q(x)
-- ============================================================================

private theorem ofConst_ne_zero {c : Q} (hc : c ≠ Q.zero) :
    (RatFunc.ofConst c : RatFunc Q) ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change SkewPoly.mul (SkewPoly.const c) SkewPoly.one =
         SkewPoly.mul SkewPoly.zero SkewPoly.one at hrel
  have h1 : CoreRing.mul (SkewPoly.const c : Poly Q) CoreRing.one = SkewPoly.const c := CoreRing.mul_one _
  have h0 : CoreRing.mul (CoreRing.zero : Poly Q) CoreRing.one = CoreRing.zero := CoreRing.zero_mul _
  change CoreRing.mul (SkewPoly.const c : Poly Q) CoreRing.one =
         CoreRing.mul (CoreRing.zero : Poly Q) CoreRing.one at hrel
  rw [h1, h0] at hrel
  exact SkewPoly.const_ne_zero hc hrel

private theorem substScale_ofConst (c : Q) (hc : c ≠ Q.zero) (a : Q) :
    (RatFunc.substScale c hc).toFun (RatFunc.ofConst a) = RatFunc.ofConst a := by
  apply Quot.sound
  show CoreRing.mul (Poly.substScale c (SkewPoly.const a)) CoreRing.one =
       CoreRing.mul (SkewPoly.const a) (Poly.substScale c CoreRing.one)
  have h1 : Poly.substScale c (SkewPoly.const a) = SkewPoly.const a := by
    apply SkewPoly.ext
    show Poly.substScaleList c (SkewList.const a) = SkewList.const a
    unfold SkewList.const
    if ha : a = CoreRing.zero then simp [ha, Poly.substScaleList]
    else simp [ha, Poly.substScaleList, SkewList.smul_nil, SkewList.scons]
  have h2 : Poly.substScale c CoreRing.one = CoreRing.one := Poly.substScale_one c
  rw [h1, h2]

/-- Rational-function differential + `k`-dilation field context over `Q(x)`. -/
def ratFuncDilCtx {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CoreDDFieldCtx (RatFunc Q) k where
  δ := RatFunc.deriv
  σ := fun r => RatFunc.substScale (cs r) (hcs r)
  u := fun r => RatFunc.ofConst (cs r)
  hu_ne := fun r => ofConst_ne_zero (hcs r)
  σ_comm := fun r s x => RatFunc.substScale_comm (cs r) (cs s) (hcs r) (hcs s) x
  δ_σ := fun r x => RatFunc.deriv_substScale (cs r) (hcs r) x
  u_comm := fun r s => by
    rw [substScale_ofConst, substScale_ofConst]
    exact RatFunc.mul_comm _ _

/-- Concrete `LeftOreAlgebra` for `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩`. -/
def ratFuncDilLeftOre {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CorePushforward.LeftOreAlgebra (MultiOre (ratFuncDilCtx cs hcs)) :=
  MultiOre.toLeftOreAlgebra (ratFuncDilCtx cs hcs)

/-- `Q(x)` as a `CoreDDModuleCtx` for `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩`. -/
def ratFuncDilModule {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CoreDDModuleCtx (ratFuncDilCtx cs hcs) (RatFunc Q) where
  mzero := RatFunc.zero
  madd := RatFunc.add
  smul := RatFunc.mul
  D := RatFunc.deriv.toFun
  S := fun r => (RatFunc.substScale (cs r) (hcs r)).toFun
  madd_assoc := RatFunc.add_assoc
  mzero_add := RatFunc.zero_add
  madd_zero := RatFunc.add_zero
  madd_comm := RatFunc.add_comm
  smul_zero := fun a => CoreRing.mul_zero a
  zero_smul := fun x => CoreRing.zero_mul x
  one_smul := RatFunc.one_mul
  smul_add := RatFunc.left_distrib
  add_smul := RatFunc.right_distrib
  mul_smul := RatFunc.mul_assoc
  D_zero := RatFunc.deriv.map_zero
  D_add := RatFunc.deriv.map_add
  D_smul := RatFunc.deriv.map_mul
  S_zero := fun r => (RatFunc.substScale (cs r) (hcs r)).map_zero
  S_add := fun r => (RatFunc.substScale (cs r) (hcs r)).map_add
  S_smul := fun r => (RatFunc.substScale (cs r) (hcs r)).map_mul
  S_D := fun r x => by
    have h := RatFunc.deriv_substScale (cs r) (hcs r) x
    have hu : (RatFunc.ofConst (cs r) : RatFunc Q) ≠ RatFunc.zero := ofConst_ne_zero (hcs r)
    rw [h]
    show (RatFunc.substScale (cs r) (hcs r)).toFun (RatFunc.deriv.toFun x) =
         CoreRing.mul (CoreDivRing.inv (RatFunc.ofConst (cs r)))
           (CoreRing.mul (RatFunc.ofConst (cs r)) ((RatFunc.substScale (cs r) (hcs r)).toFun (RatFunc.deriv.toFun x)))
    rw [← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hu, CoreRing.one_mul]
  S_comm := fun r s x => RatFunc.substScale_comm (cs r) (cs s) (hcs r) (hcs s) x

/-- Concrete `CorePushforward.OreAction` of `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩` on `Q(x)`. -/
def ratFuncDilAction {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CorePushforward.OreAction (ratFuncDilLeftOre cs hcs) (RatFunc Q) :=
  (ratFuncDilModule cs hcs).toOreAction

-- ============================================================================
-- Section 3: Non-Constant-Twist Mahler+D Algebra Q(x)⟨D, S_m⟩ acting on Q(x)
-- ============================================================================

private theorem q_natCast_eq_ofNat (m : Nat) : (CoreRing.natCast m : Q) = Q.ofNat m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    show Q.add (CoreRing.natCast j) Q.one = Q.ofNat (j + 1)
    rw [ih]
    apply Q.eq_iff.mpr
    have hmul := Q.add_num_den (Q.ofNat j) Q.one
    change (Q.add (Q.ofNat j) Q.one).num * ((1 * 1 : Nat) : Int) =
           ((j : Int) * ((1 : Nat) : Int) + (1 : Int) * ((1 : Nat) : Int)) * ((Q.add (Q.ofNat j) Q.one).den : Int) at hmul
    change (Q.add (Q.ofNat j) Q.one).num * ((1 : Nat) : Int) =
           (((j + 1 : Nat) : Int)) * ((Q.add (Q.ofNat j) Q.one).den : Int)
    simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_add] at hmul ⊢
    exact hmul

private theorem q_natCast_ne_zero {m : Nat} (hm : 1 ≤ m) : (CoreRing.natCast m : Q) ≠ Q.zero := by
  rw [q_natCast_eq_ofNat]
  intro h
  have hnum := congrArg Q.num h
  cases m with
  | zero => cases hm
  | succ j => cases hnum

private theorem ofPoly_monomial_ne_zero (d : Nat) {c : Q} (hc : c ≠ Q.zero) :
    (RatFunc.ofPoly (SkewPoly.monomial d c) : RatFunc Q) ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul (SkewPoly.monomial d c : Poly Q) CoreRing.one =
         CoreRing.mul (CoreRing.zero : Poly Q) CoreRing.one at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  exact SkewPoly.ne_zero_iff.mpr (SkewList.monomial_ne_nil d hc) hrel

/-- Non-constant-twist Mahler+D field context `Q(x)⟨D, S_m⟩` with twist `u = m · x^{m-1}`. -/
def ratFuncMahler1Ctx (m : Nat) (hm : 1 ≤ m) : CoreDDFieldCtx (RatFunc Q) 1 where
  δ := RatFunc.deriv
  σ := fun _ => RatFunc.substPow m hm
  u := fun _ => RatFunc.ofPoly (SkewPoly.monomial (m - 1) (CoreRing.natCast m))
  hu_ne := fun _ => ofPoly_monomial_ne_zero (m - 1) (q_natCast_ne_zero hm)
  σ_comm := fun _ _ _ => rfl
  δ_σ := fun _ x => RatFunc.deriv_substPow m hm x
  u_comm := fun _ _ => rfl

/-- Concrete `LeftOreAlgebra` for non-constant-twist `Q(x)⟨D, S_m⟩`. -/
def ratFuncMahler1LeftOre (m : Nat) (hm : 1 ≤ m) :
    CorePushforward.LeftOreAlgebra (MultiOre (ratFuncMahler1Ctx m hm)) :=
  MultiOre.toLeftOreAlgebra (ratFuncMahler1Ctx m hm)

/-- `Q(x)` as a `CoreDDModuleCtx` for non-constant-twist `Q(x)⟨D, S_m⟩`. -/
def ratFuncMahler1Module (m : Nat) (hm : 1 ≤ m) :
    CoreDDModuleCtx (ratFuncMahler1Ctx m hm) (RatFunc Q) where
  mzero := RatFunc.zero
  madd := RatFunc.add
  smul := RatFunc.mul
  D := RatFunc.deriv.toFun
  S := fun _ => (RatFunc.substPow m hm).toFun
  madd_assoc := RatFunc.add_assoc
  mzero_add := RatFunc.zero_add
  madd_zero := RatFunc.add_zero
  madd_comm := RatFunc.add_comm
  smul_zero := fun a => CoreRing.mul_zero a
  zero_smul := fun x => CoreRing.zero_mul x
  one_smul := RatFunc.one_mul
  smul_add := RatFunc.left_distrib
  add_smul := RatFunc.right_distrib
  mul_smul := RatFunc.mul_assoc
  D_zero := RatFunc.deriv.map_zero
  D_add := RatFunc.deriv.map_add
  D_smul := RatFunc.deriv.map_mul
  S_zero := fun _ => (RatFunc.substPow m hm).map_zero
  S_add := fun _ => (RatFunc.substPow m hm).map_add
  S_smul := fun _ => (RatFunc.substPow m hm).map_mul
  S_D := fun _ x => by
    have h := RatFunc.deriv_substPow m hm x
    have hu : (RatFunc.ofPoly (SkewPoly.monomial (m - 1) (CoreRing.natCast m)) : RatFunc Q) ≠ RatFunc.zero :=
      ofPoly_monomial_ne_zero (m - 1) (q_natCast_ne_zero hm)
    rw [h]
    show (RatFunc.substPow m hm).toFun (RatFunc.deriv.toFun x) =
         CoreRing.mul (CoreDivRing.inv (RatFunc.ofPoly (SkewPoly.monomial (m - 1) (CoreRing.natCast m))))
           (CoreRing.mul (RatFunc.ofPoly (SkewPoly.monomial (m - 1) (CoreRing.natCast m)))
             ((RatFunc.substPow m hm).toFun (RatFunc.deriv.toFun x)))
    rw [← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hu, CoreRing.one_mul]
  S_comm := fun _ _ _ => rfl

/-- Concrete `CorePushforward.OreAction` of non-constant-twist `Q(x)⟨D, S_m⟩` on `Q(x)`. -/
def ratFuncMahler1Action (m : Nat) (hm : 1 ≤ m) :
    CorePushforward.OreAction (ratFuncMahler1LeftOre m hm) (RatFunc Q) :=
  (ratFuncMahler1Module m hm).toOreAction

-- ============================================================================
-- Section 4: Concrete Coupled Seeds from cgmp-proofs/seeds.c
-- ============================================================================

namespace CoupledSeeds

-- ---- Helper rational constants ----
def qHalf : Q := Q.mk' 1 2 (by decide)
def qThird : Q := Q.mk' 1 3 (by decide)
def qQuarter : Q := Q.mk' 1 4 (by decide)
def qEighth : Q := Q.mk' 1 8 (by decide)
def qNinth : Q := Q.mk' 1 9 (by decide)

theorem qHalf_ne : qHalf ≠ Q.zero := by decide
theorem qThird_ne : qThird ≠ Q.zero := by decide
theorem qQuarter_ne : qQuarter ≠ Q.zero := by decide
theorem qEighth_ne : qEighth ≠ Q.zero := by decide
theorem qNinth_ne : qNinth ≠ Q.zero := by decide

-- ---- Seed 1: A3_weierstrass_ps_analog in Q⟨D, S_{1/2}⟩ (on FPS) ----
-- From seeds.c: L_A3 = (D^2 + 1) - ((1/8) D^2 + 1/2) S_{1/2}

def scalesA3 : Fin 1 → Q := fun _ => qHalf
theorem scalesA3_ne : ∀ r : Fin 1, scalesA3 r ≠ Q.zero := fun _ => qHalf_ne

abbrev A3Alg := MultiOre (constDilCtx scalesA3 scalesA3_ne)
abbrev A3Base := SkewPoly Q (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q))

/-- `D^2 + 1 ∈ Q⟨D⟩`. -/
def A3_c0 : A3Base :=
  SkewPoly.add (SkewPoly.monomial 2 Q.one) SkewPoly.one

/-- `-((1/8) D^2 + 1/2) ∈ Q⟨D⟩`. -/
def A3_c1 : A3Base :=
  SkewPoly.neg (SkewPoly.add (SkewPoly.monomial 2 qEighth) (SkewPoly.const qHalf))

theorem A3_c1_ne_zero : A3_c1 ≠ SkewPoly.zero := by decide

/-- `L_A3 = (D^2 + 1) - ((1/8) D^2 + 1/2) S_{1/2} ∈ Q⟨D, S_{1/2}⟩`. -/
def L_A3 : A3Alg :=
  ⟨[A3_c0, A3_c1], A3_c1_ne_zero⟩

theorem L_A3_ne_zero : L_A3 ≠ (multiConstDilLeftOre scalesA3 scalesA3_ne).zero := by
  intro h
  have hc := congrArg SkewPoly.coeffs h
  cases hc

/-- All-words homogeneous pushforward for coupled seed `A3_weierstrass_ps_analog` on `FPS`. -/
theorem A3_weierstrass_fps_all_words_hom
    (f g : FPS)
    (hf : (multiConstDilFpsAction scalesA3 scalesA3_ne).eval L_A3 f = FPS.zero)
    (w : List (CorePushforward.Step (multiConstDilLeftOre scalesA3 scalesA3_ne)))
    (hw : CorePushforward.WordRel (multiConstDilFpsAction scalesA3 scalesA3_ne) w f g) :
    ∃ L' : A3Alg, L' ≠ (multiConstDilLeftOre scalesA3 scalesA3_ne).zero ∧
      (multiConstDilFpsAction scalesA3 scalesA3_ne).eval L' g = FPS.zero :=
  CorePushforward.pushforward_word_hom (multiConstDilFpsAction scalesA3 scalesA3_ne) FPS.zero
    (fun P => (constDilFpsModule scalesA3 scalesA3_ne).toOreAction_eval_zero P)
    L_A3_ne_zero hf hw

/-- Nontriviality witness: `(L_A3 · expFPS)(0) = 11/8 ≠ 0`. -/
theorem L_A3_eval_expFPS_zero :
    (multiConstDilFpsAction scalesA3 scalesA3_ne).eval L_A3 FPS.expFPS 0 = Q.mk' 47 32 (by decide) := by
  decide

-- ---- Seed 1b: A3_weierstrass_ps_analog in Q(x)⟨D, S_{1/2}⟩ (on Q(x)) ----

abbrev A3RatAlg := MultiOre (ratFuncDilCtx scalesA3 scalesA3_ne)
abbrev A3RatBase := SkewPoly (RatFunc Q) (InjRingEndo.id (RatFunc Q)) RatFunc.deriv

def A3Rat_c0 : A3RatBase :=
  SkewPoly.add (SkewPoly.monomial 2 RatFunc.one) SkewPoly.one

private theorem ratFunc_neg_ne_zero {x : RatFunc Q} (hx : x ≠ RatFunc.zero) :
    RatFunc.neg x ≠ RatFunc.zero := by
  intro hn
  have h0 : CoreRing.neg (CoreRing.neg x) = x := CoreRing.neg_neg x
  have hn' : CoreRing.neg x = CoreRing.zero := hn
  rw [hn', CoreRing.neg_zero] at h0
  exact hx h0.symm

def A3Rat_c1 : A3RatBase :=
  ⟨[RatFunc.neg (RatFunc.ofConst qHalf), RatFunc.zero, RatFunc.neg (RatFunc.ofConst qEighth)],
   ratFunc_neg_ne_zero (ofConst_ne_zero qEighth_ne)⟩

theorem A3Rat_c1_ne_zero : A3Rat_c1 ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

def L_A3_rat : A3RatAlg :=
  ⟨[A3Rat_c0, A3Rat_c1], A3Rat_c1_ne_zero⟩

theorem L_A3_rat_ne_zero : L_A3_rat ≠ (ratFuncDilLeftOre scalesA3 scalesA3_ne).zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

theorem A3_weierstrass_ratFunc_all_words_hom
    (f g : RatFunc Q)
    (hf : (ratFuncDilAction scalesA3 scalesA3_ne).eval L_A3_rat f = RatFunc.zero)
    (w : List (CorePushforward.Step (ratFuncDilLeftOre scalesA3 scalesA3_ne)))
    (hw : CorePushforward.WordRel (ratFuncDilAction scalesA3 scalesA3_ne) w f g) :
    ∃ L' : A3RatAlg, L' ≠ (ratFuncDilLeftOre scalesA3 scalesA3_ne).zero ∧
      (ratFuncDilAction scalesA3 scalesA3_ne).eval L' g = RatFunc.zero :=
  CorePushforward.pushforward_word_hom (ratFuncDilAction scalesA3 scalesA3_ne) RatFunc.zero
    (fun P => (ratFuncDilModule scalesA3 scalesA3_ne).toOreAction_eval_zero P)
    L_A3_rat_ne_zero hf hw

-- ---- Seed 2: E1a_smooth_2_3 in 3-generator Q⟨D, S_{1/2}, S_{1/3}⟩ (on FPS) ----
-- From seeds.c: L_E1a = (D - 1) (1 - (1/4) S_{1/2}) (1 - (1/9) S_{1/3})

def scalesE1a : Fin 2 → Q
  | ⟨0, _⟩ => qHalf
  | ⟨1, _⟩ => qThird

theorem scalesE1a_ne : ∀ r : Fin 2, scalesE1a r ≠ Q.zero
  | ⟨0, _⟩ => qHalf_ne
  | ⟨1, _⟩ => qThird_ne

abbrev E1aAlg := MultiOre (constDilCtx scalesE1a scalesE1a_ne)
abbrev E1aLayer0 := SkewPoly Q (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q))
abbrev E1aLayer1 := SkewPoly E1aLayer0
  ((constDilCtx scalesE1a scalesE1a_ne).toEndoFamily.endo ⟨0, by decide⟩)
  (SkewDeriv.zero _)

/-- Factor `D - 1 ∈ Q⟨D⟩`, lifted to `E1aAlg`. -/
def E1a_Dm1_0 : E1aLayer0 :=
  SkewPoly.add SkewPoly.X (SkewPoly.neg SkewPoly.one)

theorem E1a_Dm1_0_ne : E1a_Dm1_0 ≠ SkewPoly.zero := by decide

def E1a_Dm1 : E1aAlg := SkewPoly.const (SkewPoly.const E1a_Dm1_0)

theorem E1a_Dm1_ne : E1a_Dm1 ≠ (multiConstDilLeftOre scalesE1a scalesE1a_ne).zero :=
  SkewPoly.const_ne_zero (SkewPoly.const_ne_zero E1a_Dm1_0_ne)

/-- Factor `1 - (1/4) S_{1/2} ∈ Q⟨D, S_{1/2}⟩`, lifted to `E1aAlg`. -/
def E1a_fac2_1 : E1aLayer1 :=
  ⟨[SkewPoly.one, SkewPoly.const (Q.neg qQuarter)],
   SkewPoly.const_ne_zero (by decide : Q.neg qQuarter ≠ Q.zero)⟩

theorem E1a_fac2_1_ne : E1a_fac2_1 ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

def E1a_fac2 : E1aAlg := SkewPoly.const E1a_fac2_1

theorem E1a_fac2_ne : E1a_fac2 ≠ (multiConstDilLeftOre scalesE1a scalesE1a_ne).zero :=
  SkewPoly.const_ne_zero E1a_fac2_1_ne

/-- Factor `1 - (1/9) S_{1/3} ∈ Q⟨D, S_{1/2}, S_{1/3}⟩`. -/
def E1a_fac3 : E1aAlg :=
  ⟨[SkewPoly.one, SkewPoly.const (SkewPoly.const (Q.neg qNinth))],
   SkewPoly.const_ne_zero (SkewPoly.const_ne_zero (by decide : Q.neg qNinth ≠ Q.zero))⟩

theorem E1a_fac3_ne : E1a_fac3 ≠ (multiConstDilLeftOre scalesE1a scalesE1a_ne).zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- `L_E1a = (D - 1) (1 - (1/4) S_{1/2}) (1 - (1/9) S_{1/3}) ∈ Q⟨D, S_{1/2}, S_{1/3}⟩`. -/
def L_E1a : E1aAlg :=
  CoreRing.mul E1a_Dm1 (CoreRing.mul E1a_fac2 E1a_fac3)

theorem L_E1a_ne_zero : L_E1a ≠ (multiConstDilLeftOre scalesE1a scalesE1a_ne).zero :=
  LeftOreDomain.mul_ne_zero E1a_Dm1_ne (LeftOreDomain.mul_ne_zero E1a_fac2_ne E1a_fac3_ne)

/-- Exact denominator factors `1 - (1/4)(1/2)^n` and `1 - (1/9)(1/3)^n` are nonzero for all `n`. -/
def e1aFactor2 (n : Nat) : Q :=
  CoreRing.sub Q.one (Q.mul qQuarter (CoreRing.npow qHalf n))

def e1aFactor3 (n : Nat) : Q :=
  CoreRing.sub Q.one (Q.mul qNinth (CoreRing.npow qThird n))

/-- Actually simpler: `1 - (1/b^2) * (1/b)^n ≠ 0` directly via `Q.num < Q.den`! -/
private theorem q_sub_ne_zero_of_lt {x : Q} (hlt : x.num < (x.den : Int)) :
    CoreRing.sub Q.one x ≠ Q.zero := by
  intro h
  have heq : Q.one = x := CoreRing.eq_of_sub_eq_zero h
  rw [← heq] at hlt
  exact (by decide : ¬((1 : Int) < (1 : Int))) hlt

private theorem q_mul_lt_one {a b : Q} (ha0 : 0 ≤ a.num) (hb0 : 0 ≤ b.num)
    (ha : a.num < (a.den : Int)) (hb : b.num ≤ (b.den : Int)) :
    0 ≤ (Q.mul a b).num ∧ (Q.mul a b).num < ((Q.mul a b).den : Int) := by
  have hm := Q.mul_num_den a b
  have hd_pos : (0 : Int) < ((a.den * b.den : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos a.den_pos b.den_pos)
  have hmd_pos : (0 : Int) < ((Q.mul a b).den : Int) := Int.natCast_pos.mpr (Q.mul a b).den_pos
  have hprod_nonneg : 0 ≤ a.num * b.num * ((Q.mul a b).den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg ha0 hb0) (Int.le_of_lt hmd_pos)
  have h1 : 0 ≤ (Q.mul a b).num := by
    refine Decidable.byCases (p := 0 ≤ (Q.mul a b).num) (fun h => h) (fun h => ?_)
    have hneg : (Q.mul a b).num < 0 := Int.lt_of_not_ge h
    have hlt0 : (Q.mul a b).num * ((a.den * b.den : Nat) : Int) < 0 :=
      Int.mul_neg_of_neg_of_pos hneg hd_pos
    rw [hm] at hlt0
    exact False.elim (Int.not_le_of_gt hlt0 hprod_nonneg)
  have hprod_lt : a.num * b.num < ((a.den * b.den : Nat) : Int) := by
    rw [Int.natCast_mul]
    have h1' : a.num * b.num ≤ a.num * (b.den : Int) := Int.mul_le_mul_of_nonneg_left hb ha0
    have h2' : a.num * (b.den : Int) < (a.den : Int) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right ha (Int.natCast_pos.mpr b.den_pos)
    exact Int.lt_of_le_of_lt h1' h2'
  have h2 : (Q.mul a b).num < ((Q.mul a b).den : Int) := by
    refine Decidable.byCases (p := (Q.mul a b).num < ((Q.mul a b).den : Int)) (fun h => h) (fun h => ?_)
    have hge : ((Q.mul a b).den : Int) ≤ (Q.mul a b).num := Int.not_lt.mp h
    have hge2 : ((Q.mul a b).den : Int) * ((a.den * b.den : Nat) : Int) ≤
                (Q.mul a b).num * ((a.den * b.den : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hd_pos)
    rw [hm] at hge2
    have hlt2 : a.num * b.num * ((Q.mul a b).den : Int) <
                ((a.den * b.den : Nat) : Int) * ((Q.mul a b).den : Int) :=
      Int.mul_lt_mul_of_pos_right hprod_lt hmd_pos
    rw [Int.mul_comm ((Q.mul a b).den : Int)] at hge2
    exact False.elim (Int.not_le_of_gt hlt2 hge2)
  exact ⟨h1, h2⟩

private theorem q_npow_le_one {c : Q} (hc0 : 0 ≤ c.num) (hc : c.num < (c.den : Int)) (n : Nat) :
    0 ≤ (CoreRing.npow c n).num ∧ (CoreRing.npow c n).num ≤ ((CoreRing.npow c n).den : Int) := by
  induction n with
  | zero => exact ⟨by show (0 : Int) ≤ (Q.one).num; decide, by show (Q.one).num ≤ ((Q.one).den : Int); decide⟩
  | succ k ih =>
    have ⟨h0, hlt⟩ := q_mul_lt_one hc0 ih.1 hc ih.2
    exact ⟨h0, Int.le_of_lt hlt⟩

theorem e1aFactor2_ne_zero (n : Nat) : e1aFactor2 n ≠ Q.zero := by
  have ⟨h0, hle⟩ := q_npow_le_one (c := qHalf) (by decide) (by decide) n
  have ⟨_, hlt⟩ := q_mul_lt_one (a := qQuarter) (b := CoreRing.npow qHalf n) (by decide) h0 (by decide) hle
  exact q_sub_ne_zero_of_lt hlt

theorem e1aFactor3_ne_zero (n : Nat) : e1aFactor3 n ≠ Q.zero := by
  have ⟨h0, hle⟩ := q_npow_le_one (c := qThird) (by decide) (by decide) n
  have ⟨_, hlt⟩ := q_mul_lt_one (a := qNinth) (b := CoreRing.npow qThird n) (by decide) h0 (by decide) hle
  exact q_sub_ne_zero_of_lt hlt

/-- Exact formal power series solution `smooth23FPS` of `E1a_smooth_2_3`:
    `(1 - (1/4) S_{1/2})(1 - (1/9) S_{1/3}) smooth23FPS = expFPS`, so `L_E1a · smooth23FPS = 0`. -/
def smooth23FPS : FPS :=
  fun n => Q.mul (Q.inv (e1aFactor3 n)) (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))

theorem smooth23FPS_ne_zero : smooth23FPS ≠ FPS.zero := by
  intro h
  have h0 : smooth23FPS 0 = Q.zero := congrFun h 0
  exact (by decide : smooth23FPS 0 ≠ Q.zero) h0

/-- Exact formal proof that `L_E1a` annihilates the nonzero series `smooth23FPS` in `FPS`. -/
theorem L_E1a_annihilates_smooth23FPS :
    (multiConstDilFpsAction scalesE1a scalesE1a_ne).eval L_E1a smooth23FPS = FPS.zero := by
  let act := multiConstDilFpsAction scalesE1a scalesE1a_ne
  change act.eval ((multiConstDilLeftOre scalesE1a scalesE1a_ne).mul E1a_Dm1 ((multiConstDilLeftOre scalesE1a scalesE1a_ne).mul E1a_fac2 E1a_fac3)) smooth23FPS = FPS.zero
  rw [act.eval_mul, act.eval_mul]
  -- Step 1: eval E1a_fac3 smooth23FPS = fun n => Q.inv (e1aFactor2 n) * expFPS n
  have hstep3 : act.eval E1a_fac3 smooth23FPS =
      fun n => Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n) := by
    funext n
    have hev : act.eval E1a_fac3 smooth23FPS n =
        Q.mul (e1aFactor3 n) (smooth23FPS n) := by
      show Q.add (Q.add (Q.add (Q.mul Q.one (smooth23FPS n)) Q.zero) Q.zero)
             (Q.add (Q.add (Q.add (Q.mul (Q.neg qNinth) (Q.mul (CoreRing.npow qThird n) (smooth23FPS n))) Q.zero) Q.zero) Q.zero) =
           Q.mul (CoreRing.sub Q.one (Q.mul qNinth (CoreRing.npow qThird n))) (smooth23FPS n)
      simp only [Q.add_zero, Q.one_mul]
      have hnm : ∀ a b : Q, Q.mul (Q.neg a) b = Q.neg (Q.mul a b) := CoreRing.neg_mul
      rw [← Q.mul_assoc, hnm]
      unfold CoreRing.sub
      show Q.add (smooth23FPS n) (Q.mul (Q.neg (Q.mul qNinth (CoreRing.npow qThird n))) (smooth23FPS n)) =
           Q.mul (Q.add Q.one (Q.neg (Q.mul qNinth (CoreRing.npow qThird n)))) (smooth23FPS n)
      rw [Q.right_distrib, Q.one_mul]
    rw [hev]
    show Q.mul (e1aFactor3 n) (Q.mul (Q.inv (e1aFactor3 n)) (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))) = _
    rw [← Q.mul_assoc, Q.mul_inv_cancel (e1aFactor3_ne_zero n), Q.one_mul]
  rw [hstep3]
  -- Step 2: eval E1a_fac2 (fun n => inv(e1aFactor2 n) * expFPS n) = expFPS
  have hstep2 : act.eval E1a_fac2 (fun n => Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n)) = FPS.expFPS := by
    funext n
    have hev : act.eval E1a_fac2 (fun k => Q.mul (Q.inv (e1aFactor2 k)) (FPS.expFPS k)) n =
        Q.mul (e1aFactor2 n) (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n)) := by
      show Q.add
             (Q.add (Q.add (Q.mul Q.one (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))) Q.zero)
               (Q.add (Q.add (Q.mul (Q.neg qQuarter) (Q.mul (CoreRing.npow qHalf n) (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n)))) Q.zero) Q.zero))
             Q.zero =
           Q.mul (CoreRing.sub Q.one (Q.mul qQuarter (CoreRing.npow qHalf n)))
             (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))
      simp only [Q.add_zero, Q.one_mul]
      have hnm : ∀ a b : Q, Q.mul (Q.neg a) b = Q.neg (Q.mul a b) := CoreRing.neg_mul
      rw [← Q.mul_assoc, hnm]
      unfold CoreRing.sub
      show Q.add (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))
             (Q.mul (Q.neg (Q.mul qQuarter (CoreRing.npow qHalf n))) (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))) =
           Q.mul (Q.add Q.one (Q.neg (Q.mul qQuarter (CoreRing.npow qHalf n))))
             (Q.mul (Q.inv (e1aFactor2 n)) (FPS.expFPS n))
      rw [Q.right_distrib, Q.one_mul]
    rw [hev, ← Q.mul_assoc, Q.mul_inv_cancel (e1aFactor2_ne_zero n), Q.one_mul]
  rw [hstep2]
  -- Step 3: eval E1a_Dm1 expFPS = 0
  funext n
  show Q.add (Q.add (Q.add (Q.mul (Q.neg Q.one) (FPS.expFPS n))
               (Q.add (Q.mul Q.one (FPS.deriv FPS.expFPS n)) Q.zero)) Q.zero) Q.zero = Q.zero
  have hnm : ∀ a b : Q, Q.mul (Q.neg a) b = Q.neg (Q.mul a b) := CoreRing.neg_mul
  rw [Q.add_zero, Q.add_zero, Q.add_zero, Q.one_mul, hnm, Q.one_mul, FPS.deriv_expFPS]
  exact Q.add_left_neg (FPS.expFPS n)

/-- All-words homogeneous pushforward for the 3-generator coupled seed `E1a_smooth_2_3`
    starting from its exact nonzero analytic solution `smooth23FPS`. -/
theorem E1a_smooth_2_3_fps_all_words_hom
    (g : FPS)
    (w : List (CorePushforward.Step (multiConstDilLeftOre scalesE1a scalesE1a_ne)))
    (hw : CorePushforward.WordRel (multiConstDilFpsAction scalesE1a scalesE1a_ne) w smooth23FPS g) :
    ∃ L' : E1aAlg, L' ≠ (multiConstDilLeftOre scalesE1a scalesE1a_ne).zero ∧
      (multiConstDilFpsAction scalesE1a scalesE1a_ne).eval L' g = FPS.zero :=
  CorePushforward.pushforward_word_hom (multiConstDilFpsAction scalesE1a scalesE1a_ne) FPS.zero
    (fun P => (constDilFpsModule scalesE1a scalesE1a_ne).toOreAction_eval_zero P)
    L_E1a_ne_zero L_E1a_annihilates_smooth23FPS hw

-- ---- Seed 3: Non-Constant-Twist Coupled Mahler+D Operator in Q(x)⟨D, S_2⟩ ----
-- L_mahler2_D = D · S_2 - 1  (with non-constant twist u = 2x in Q(x)ˣ)

abbrev Mahler2DAlg := MultiOre (ratFuncMahler1Ctx 2 (by decide))
abbrev Mahler2DBase := SkewPoly (RatFunc Q) (InjRingEndo.id (RatFunc Q)) RatFunc.deriv

theorem D_base_ne_zero : (SkewPoly.X : Mahler2DBase) ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

def L_mahler2_D : Mahler2DAlg :=
  ⟨[SkewPoly.neg SkewPoly.one, SkewPoly.X], D_base_ne_zero⟩

theorem L_mahler2_D_ne_zero : L_mahler2_D ≠ (ratFuncMahler1LeftOre 2 (by decide)).zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- All-words homogeneous pushforward for coupled non-constant-twist `D · S_2 - 1 ∈ Q(x)⟨D, S_2⟩`. -/
theorem mahler2_D_ratFunc_all_words_hom
    (f g : RatFunc Q)
    (hf : (ratFuncMahler1Action 2 (by decide)).eval L_mahler2_D f = RatFunc.zero)
    (w : List (CorePushforward.Step (ratFuncMahler1LeftOre 2 (by decide))))
    (hw : CorePushforward.WordRel (ratFuncMahler1Action 2 (by decide)) w f g) :
    ∃ L' : Mahler2DAlg, L' ≠ (ratFuncMahler1LeftOre 2 (by decide)).zero ∧
      (ratFuncMahler1Action 2 (by decide)).eval L' g = RatFunc.zero :=
  CorePushforward.pushforward_word_hom (ratFuncMahler1Action 2 (by decide)) RatFunc.zero
    (fun P => (ratFuncMahler1Module 2 (by decide)).toOreAction_eval_zero P)
    L_mahler2_D_ne_zero hf hw

end CoupledSeeds

end CoreConcrete
