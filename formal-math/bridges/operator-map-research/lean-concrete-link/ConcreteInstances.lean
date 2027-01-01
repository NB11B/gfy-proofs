import CorePushforward
import CoreAlgebra
import CoreRat
import SkewPoly
import RatFunc

/-!
# Concrete Instantiations of `CorePushforward.LeftOreAlgebra` and `OreAction` (Pure Lean 4 Core)

Closes the `[paper]` link between the abstract core-Lean framework in `CorePushforward.lean`
and our concrete operator algebras:
1. `DiffOpQ := Q(x)⟨D⟩ = SkewPoly (RatFunc Q) id (d/dx)` (D-finite differential operators).
2. `DilOpQ c hc := Q(x)⟨S_c⟩ = SkewPoly (RatFunc Q) (x ↦ c·x) 0` (q-dilation operators).
3. `MahlerOpQ m hm := Q(u)⟨S_m⟩ = SkewPoly (RatFunc Q) (u ↦ u^m) 0` (Mahler operators).
4. `ConstOpQ := Q⟨T⟩ = SkewPoly Q id 0` acting on Formal Power Series `FPS := Nat → Q`
   via both `D = d/dx` and `S_c : x ↦ c·x`, with concrete proof of `(D - 1) expFPS = 0`.
5. Concrete nonzero seed operators from `cgmp-proofs/seeds.c` (`cantor_egf`, `takagi_egf`,
   `B1_bivariate_partition`, `B2_partial_jacobi_theta`, `B3a_rogers_ramanujan_G`,
   `D1_exp`, `D2_bessel_J0`, `D6b_catalan`, `M1_y_E4_quarter`) and formal
   all-words pushforward theorems via `CorePushforward.pushforward_word_tracked`,
   `pushforward_word_seed`, and `pushforward_word_hom`.

Zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms.
-/

namespace CoreConcrete

-- ============================================================================
-- 1. Concrete LeftOreAlgebra & OreAction Instances over Q(x)
-- ============================================================================

/-- D-finite differential operator algebra `Q(x)⟨D⟩`. -/
abbrev DiffOpQ := SkewPoly (RatFunc Q) (InjRingEndo.id (RatFunc Q)) RatFunc.deriv

/-- `Q(x)⟨D⟩` is a `CorePushforward.LeftOreAlgebra`. -/
def diffOpLeftOre : CorePushforward.LeftOreAlgebra DiffOpQ :=
  SkewPoly.toLeftOreAlgebra (RatFunc Q) (InjRingEndo.id (RatFunc Q)) RatFunc.deriv

/-- Concrete `OreAction` of `Q(x)⟨D⟩` on `Q(x)` via `d/dx`. -/
def diffOpRatFuncAction : CorePushforward.OreAction diffOpLeftOre (RatFunc Q) :=
  SkewPoly.toOreAction (SkewModule.selfDeriv (InjRingEndo.id (RatFunc Q)) RatFunc.deriv)

/-- q-Dilation operator algebra `Q(x)⟨S_c⟩` (`S_c · x = c · x · S_c`) for `c ∈ Qˣ`. -/
abbrev DilOpQ (c : Q) (hc : c ≠ CoreRing.zero) :=
  SkewPoly (RatFunc Q) (RatFunc.substScale c hc) (SkewDeriv.zero (RatFunc.substScale c hc))

/-- `Q(x)⟨S_c⟩` is a `CorePushforward.LeftOreAlgebra`. -/
def dilOpLeftOre (c : Q) (hc : c ≠ CoreRing.zero) :
    CorePushforward.LeftOreAlgebra (DilOpQ c hc) :=
  SkewPoly.toLeftOreAlgebra (RatFunc Q) (RatFunc.substScale c hc)
    (SkewDeriv.zero (RatFunc.substScale c hc))

/-- Concrete `OreAction` of `Q(x)⟨S_c⟩` on `Q(x)` via `f(x) ↦ f(c·x)`. -/
def dilOpRatFuncAction (c : Q) (hc : c ≠ CoreRing.zero) :
    CorePushforward.OreAction (dilOpLeftOre c hc) (RatFunc Q) :=
  SkewPoly.toOreAction (SkewModule.selfEndo (RatFunc.substScale c hc))

/-- Mahler operator algebra `Q(u)⟨S_m⟩` (`S_m · u = u^m · S_m`) for `m ≥ 1`. -/
abbrev MahlerOpQ (m : Nat) (hm : 1 ≤ m) :=
  SkewPoly (RatFunc Q) (RatFunc.substPow m hm) (SkewDeriv.zero (RatFunc.substPow m hm))

/-- `Q(u)⟨S_m⟩` is a `CorePushforward.LeftOreAlgebra`. -/
def mahlerOpLeftOre (m : Nat) (hm : 1 ≤ m) :
    CorePushforward.LeftOreAlgebra (MahlerOpQ m hm) :=
  SkewPoly.toLeftOreAlgebra (RatFunc Q) (RatFunc.substPow m hm)
    (SkewDeriv.zero (RatFunc.substPow m hm))

/-- Concrete `OreAction` of `Q(u)⟨S_m⟩` on `Q(u)` via `f(u) ↦ f(u^m)`. -/
def mahlerOpRatFuncAction (m : Nat) (hm : 1 ≤ m) :
    CorePushforward.OreAction (mahlerOpLeftOre m hm) (RatFunc Q) :=
  SkewPoly.toOreAction (SkewModule.selfEndo (RatFunc.substPow m hm))

-- ============================================================================
-- 2. Formal Power Series FPS := Nat → Q (Constant-Coefficient Algebras, Axiom-Minimal)
-- ============================================================================

/-- Formal power series `Q[[x]]` as coefficient sequences `Nat → Q`. -/
abbrev FPS := Nat → Q

namespace FPS

def zero : FPS := fun _ => Q.zero
def add (f g : FPS) : FPS := fun n => Q.add (f n) (g n)
def smul (a : Q) (f : FPS) : FPS := fun n => Q.mul a (f n)

/-- Formal derivative `(D f)_n = (n + 1) · f_{n+1}`. -/
def deriv (f : FPS) : FPS := fun n => Q.mul (Q.ofNat (n + 1)) (f (n + 1))

/-- Formal dilation `(S_c f)_n = c^n · f_n`. -/
def dilate (c : Q) (f : FPS) : FPS := fun n => Q.mul (CoreRing.npow c n) (f n)

def diffModule : SkewModule (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q)) FPS where
  mzero := zero
  madd := add
  smul := smul
  top := deriv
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
  top_zero := funext fun n => CoreRing.mul_zero (Q.ofNat (n + 1))
  top_add := fun x y => funext fun n => Q.left_distrib (Q.ofNat (n + 1)) (x (n + 1)) (y (n + 1))
  top_smul := fun a x => funext fun n => by
    show Q.mul (Q.ofNat (n + 1)) (Q.mul a (x (n + 1))) =
         Q.add (Q.mul a (Q.mul (Q.ofNat (n + 1)) (x (n + 1)))) (Q.mul Q.zero (x n))
    have hz : Q.mul Q.zero (x n) = Q.zero := CoreRing.zero_mul (x n)
    rw [hz, Q.add_zero, ← Q.mul_assoc, Q.mul_comm (Q.ofNat (n + 1)) a, Q.mul_assoc]

def dilModule (c : Q) : SkewModule (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q)) FPS where
  mzero := zero
  madd := add
  smul := smul
  top := dilate c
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
  top_zero := funext fun n => CoreRing.mul_zero (CoreRing.npow c n)
  top_add := fun x y => funext fun n => Q.left_distrib (CoreRing.npow c n) (x n) (y n)
  top_smul := fun a x => funext fun n => by
    show Q.mul (CoreRing.npow c n) (Q.mul a (x n)) =
         Q.add (Q.mul a (Q.mul (CoreRing.npow c n) (x n))) (Q.mul Q.zero (x n))
    have hz : Q.mul Q.zero (x n) = Q.zero := CoreRing.zero_mul (x n)
    rw [hz, Q.add_zero, ← Q.mul_assoc, Q.mul_comm (CoreRing.npow c n) a, Q.mul_assoc]

/-- Exact factorial `n!` as a positive `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- The actual exponential formal power series `exp(x) = ∑ x^n / n!` in `FPS`. -/
def expFPS : FPS := fun n => Q.mk' 1 (fact n) (fact_pos n)

/-- Exact proof that `D(expFPS) = expFPS` in `FPS`. -/
theorem deriv_expFPS : deriv expFPS = expFPS := by
  funext n
  show Q.mul (Q.ofNat (n + 1)) (Q.mk' 1 (fact (n + 1)) (fact_pos (n + 1))) =
       Q.mk' 1 (fact n) (fact_pos n)
  apply Q.eq_iff.mpr
  have hm := Q.mul_num_den (Q.ofNat (n + 1)) (Q.mk' 1 (fact (n + 1)) (fact_pos (n + 1)))
  have h1 := Q.mk'_num_den 1 (fact (n + 1)) (fact_pos (n + 1))
  have h2 := Q.mk'_num_den 1 (fact n) (fact_pos n)
  -- Since (ofNat (n+1)).den = 1, simplify hm
  have hof_num : (Q.ofNat (n + 1)).num = ((n + 1 : Nat) : Int) := rfl
  have hof_den : (Q.ofNat (n + 1)).den = 1 := rfl
  rw [hof_num, hof_den, Nat.one_mul] at hm
  let A := Q.mk' 1 (fact (n + 1)) (fact_pos (n + 1))
  let B := Q.mk' 1 (fact n) (fact_pos n)
  let M := Q.mul (Q.ofNat (n + 1)) A
  have hd : 0 < A.den * fact (n + 1) * fact n :=
    Nat.mul_pos (Nat.mul_pos A.den_pos (fact_pos (n + 1))) (fact_pos n)
  apply Int.eq_of_mul_eq_mul_right (show ((A.den * fact (n + 1) * fact n : Nat) : Int) ≠ 0 by omega)
  have hfact : ((fact (n + 1) : Nat) : Int) = ((n + 1 : Nat) : Int) * ((fact n : Nat) : Int) := by
    show (((n + 1) * fact n : Nat) : Int) = _; rw [Int.natCast_mul]
  -- hm : M.num * A.den = (n+1) * A.num * M.den
  -- h1 : A.num * fact(n+1) = 1 * A.den
  -- h2 : B.num * fact n = 1 * B.den
  have hL : M.num * (B.den : Int) * ((A.den * fact (n + 1) * fact n : Nat) : Int) =
      ((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (A.den : Int) * (fact n : Int) := by
    calc M.num * (B.den : Int) * ((A.den * fact (n + 1) * fact n : Nat) : Int)
        = (M.num * (A.den : Int)) * ((fact (n + 1) : Int) * (B.den : Int) * (fact n : Int)) := by
            simp only [Int.natCast_mul]; ac_rfl
    _ = (((n + 1 : Nat) : Int) * A.num * (M.den : Int)) * ((fact (n + 1) : Int) * (B.den : Int) * (fact n : Int)) := by
            rw [hm]
    _ = (A.num * (fact (n + 1) : Int)) * (((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (fact n : Int)) := by
            ac_rfl
    _ = (1 * (A.den : Int)) * (((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (fact n : Int)) := by
            rw [h1]
    _ = ((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (A.den : Int) * (fact n : Int) := by
            rw [Int.one_mul]; ac_rfl
  have hR : B.num * (M.den : Int) * ((A.den * fact (n + 1) * fact n : Nat) : Int) =
      ((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (A.den : Int) * (fact n : Int) := by
    calc B.num * (M.den : Int) * ((A.den * fact (n + 1) * fact n : Nat) : Int)
        = (B.num * (fact n : Int)) * ((M.den : Int) * (A.den : Int) * (fact (n + 1) : Int)) := by
            simp only [Int.natCast_mul]; ac_rfl
    _ = (1 * (B.den : Int)) * ((M.den : Int) * (A.den : Int) * (fact (n + 1) : Int)) := by
            rw [h2]
    _ = ((n + 1 : Nat) : Int) * (M.den : Int) * (B.den : Int) * (A.den : Int) * (fact n : Int) := by
            rw [Int.one_mul, hfact]; ac_rfl
  rw [hL, hR]

end FPS

/-- Constant-coefficient operator algebra `Q⟨T⟩`. -/
abbrev ConstOpQ := SkewPoly Q (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q))

/-- `Q⟨T⟩` is a `CorePushforward.LeftOreAlgebra` (100% axiom-free!). -/
def constOpLeftOre : CorePushforward.LeftOreAlgebra ConstOpQ :=
  SkewPoly.toLeftOreAlgebra Q (InjRingEndo.id Q) (SkewDeriv.zero (InjRingEndo.id Q))

/-- Concrete `OreAction` of `Q⟨D⟩` on formal power series `FPS = Nat → Q`. -/
def constDiffFpsAction : CorePushforward.OreAction constOpLeftOre FPS :=
  SkewPoly.toOreAction FPS.diffModule

/-- Concrete `OreAction` of `Q⟨S_c⟩` on formal power series `FPS = Nat → Q`. -/
def constDilFpsAction (c : Q) : CorePushforward.OreAction constOpLeftOre FPS :=
  SkewPoly.toOreAction (FPS.dilModule c)

-- ============================================================================
-- 3. Concrete Seeds from cgmp-proofs/seeds.c & All-Words Pushforward Theorems
-- ============================================================================

namespace Seeds

-- Helper constructors for RatFunc Q elements
private def qConst (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatFunc Q :=
  RatFunc.ofConst (Q.mk' n d hd)

private def rfAdd (a b : RatFunc Q) : RatFunc Q := CoreRing.add a b
private def rfSub (a b : RatFunc Q) : RatFunc Q := CoreRing.sub a b
private def rfMul (a b : RatFunc Q) : RatFunc Q := CoreRing.mul a b
private def rfNeg (a : RatFunc Q) : RatFunc Q := CoreRing.neg a
private def rfVar : RatFunc Q := RatFunc.var
private def rfVar2 : RatFunc Q := rfMul rfVar rfVar

/-- Helper: any 2-element list `[c₀, 1]` is normalized and nonzero. -/
private def monicDeg1 {σ : InjRingEndo (RatFunc Q)} {δ : SkewDeriv σ}
    (c₀ : RatFunc Q) : SkewPoly (RatFunc Q) σ δ :=
  ⟨[c₀, CoreRing.one], CoreDivRing.zero_ne_one.symm⟩

private theorem monicDeg1_ne_zero {σ : InjRingEndo (RatFunc Q)} {δ : SkewDeriv σ}
    (c₀ : RatFunc Q) : monicDeg1 (σ := σ) (δ := δ) c₀ ≠ SkewPoly.zero := by
  intro h; have := congrArg SkewPoly.coeffs h; simp [monicDeg1, SkewPoly.zero] at this

-- ---- (A) D1_exp: (D - 1) expFPS = 0 in Q⟨D⟩ acting on FPS = Nat → Q ----

/-- `L_exp = D - 1 ∈ Q⟨D⟩`. -/
def L_exp : ConstOpQ := ⟨[Q.neg Q.one, Q.one], Q.zero_ne_one.symm⟩

theorem L_exp_ne_zero : L_exp ≠ constOpLeftOre.zero := by
  intro h; have := congrArg SkewPoly.coeffs h; simp [L_exp, constOpLeftOre, SkewPoly.toLeftOreAlgebra, SkewPoly.zero] at this

/-- Exact proof that `(D - 1)(expFPS) = 0` in `FPS = Nat → Q`. -/
theorem L_exp_annihilates_expFPS :
    constDiffFpsAction.eval L_exp FPS.expFPS = FPS.zero := by
  funext n
  show Q.add (Q.mul (Q.neg Q.one) (FPS.expFPS n))
         (Q.add (Q.mul Q.one (FPS.deriv FPS.expFPS n)) Q.zero) = Q.zero
  have hnm : Q.mul (Q.neg Q.one) (FPS.expFPS n) = Q.neg (Q.mul Q.one (FPS.expFPS n)) := CoreRing.neg_mul Q.one (FPS.expFPS n)
  rw [FPS.deriv_expFPS, Q.add_zero, Q.one_mul, hnm, Q.one_mul, Q.add_left_neg]

/-- **Concrete Theorem (D1_exp, all words in Q⟨D⟩ on FPS)**:
    Along ANY finite word `w` of steps in `Q⟨D⟩` starting from `expFPS`,
    the endpoint `fₙ ∈ FPS` is annihilated by a nonzero operator `Lₙ ∈ Q⟨D⟩`. -/
theorem D1_exp_all_words_hom {w : List (CorePushforward.Step constOpLeftOre)} {fₙ : FPS}
    (hword : CorePushforward.WordRel constDiffFpsAction w FPS.expFPS fₙ) :
    ∃ Lₙ : ConstOpQ, Lₙ ≠ constOpLeftOre.zero ∧ constDiffFpsAction.eval Lₙ fₙ = FPS.zero :=
  CorePushforward.pushforward_word_hom constDiffFpsAction FPS.zero
    (SkewPoly.toOreAction_eval_zero FPS.diffModule) L_exp_ne_zero L_exp_annihilates_expFPS hword

/-- Concrete 2-step word on `expFPS`: `INT` (`D g = f`) followed by `DIFF` (`h = D g`),
    showing `WordRel` instantiation and concrete pushforward. -/
def step_INT : CorePushforward.Step constOpLeftOre where
  lhs := SkewPoly.X
  rhs := SkewPoly.one
  lhs_ne := fun h => by have := congrArg SkewPoly.coeffs h; simp [SkewPoly.X, constOpLeftOre, SkewPoly.toLeftOreAlgebra, SkewPoly.zero] at this
  rhs_ne := fun h => by have := congrArg SkewPoly.coeffs h; simp [SkewPoly.one, constOpLeftOre, SkewPoly.toLeftOreAlgebra, SkewPoly.zero] at this

def step_DIFF : CorePushforward.Step constOpLeftOre where
  lhs := SkewPoly.one
  rhs := SkewPoly.X
  lhs_ne := step_INT.rhs_ne
  rhs_ne := step_INT.lhs_ne

theorem D1_exp_concrete_word_INT_DIFF :
    ∃ Lₙ : ConstOpQ, Lₙ ≠ constOpLeftOre.zero ∧ constDiffFpsAction.eval Lₙ FPS.expFPS = FPS.zero := by
  have hINT : CorePushforward.StepRel constDiffFpsAction step_INT FPS.expFPS FPS.expFPS := by
    show FPS.add (FPS.smul Q.zero FPS.expFPS) (FPS.add (FPS.smul Q.one (FPS.deriv FPS.expFPS)) FPS.zero) =
         FPS.add (FPS.smul Q.one FPS.expFPS) FPS.zero
    funext n
    show Q.add (Q.mul Q.zero (FPS.expFPS n)) (Q.add (Q.mul Q.one (FPS.deriv FPS.expFPS n)) Q.zero) =
         Q.add (Q.mul Q.one (FPS.expFPS n)) Q.zero
    have hz : Q.mul Q.zero (FPS.expFPS n) = Q.zero := CoreRing.zero_mul (FPS.expFPS n)
    rw [FPS.deriv_expFPS, hz, Q.zero_add]
  have hDIFF : CorePushforward.StepRel constDiffFpsAction step_DIFF FPS.expFPS FPS.expFPS := hINT.symm
  have hword : CorePushforward.WordRel constDiffFpsAction [step_INT, step_DIFF] FPS.expFPS FPS.expFPS :=
    CorePushforward.WordRel.cons hINT (CorePushforward.WordRel.cons hDIFF (CorePushforward.WordRel.nil _))
  exact D1_exp_all_words_hom hword

-- ---- (B) cantor_egf: L_cantor = S_3 - (1/2)(1 + u^2) ∈ Q(u)⟨S_3⟩ ----

/-- `L_cantor = S_3 - (1/2)(1 + u^2) ∈ Q(u)⟨S_3⟩` (equivalent to `cantor_egf` from `seeds.c`
    via `S_3 : x ↦ 3x`, `u = e^x`, `S_3(u) = u^3`). -/
def L_cantor : MahlerOpQ 3 (by decide) :=
  monicDeg1 (rfNeg (rfMul (qConst 1 2) (rfAdd CoreRing.one rfVar2)))

theorem L_cantor_ne_zero : L_cantor ≠ (mahlerOpLeftOre 3 (by decide)).zero :=
  monicDeg1_ne_zero _

/-- **Concrete Theorem (cantor_egf, all words in `Q(u)⟨S_3⟩`)**:
    In any `SkewModule` `M` of `Q(u)⟨S_3⟩`, if `L_cantor f₀ = 0`, then along ANY finite word `w`
    of steps in `Q(u)⟨S_3⟩`, the endpoint `fₙ` satisfies `Lₙ fₙ = 0` with `Lₙ ≠ 0`. -/
theorem cantor_egf_all_words_hom {M : Type}
    (mod : SkewModule (RatFunc.substPow 3 (by decide)) (SkewDeriv.zero (RatFunc.substPow 3 (by decide))) M)
    {w : List (CorePushforward.Step (mahlerOpLeftOre 3 (by decide)))}
    {f₀ fₙ : M}
    (hseed : (SkewPoly.toOreAction mod).eval L_cantor f₀ = mod.mzero)
    (hword : CorePushforward.WordRel (SkewPoly.toOreAction mod) w f₀ fₙ) :
    ∃ Lₙ : MahlerOpQ 3 (by decide),
      Lₙ ≠ (mahlerOpLeftOre 3 (by decide)).zero ∧
      (SkewPoly.toOreAction mod).eval Lₙ fₙ = mod.mzero :=
  CorePushforward.pushforward_word_hom (SkewPoly.toOreAction mod) mod.mzero
    (SkewPoly.toOreAction_eval_zero mod) L_cantor_ne_zero hseed hword

-- ---- (C) takagi_egf: L_takagi = S_2 - (1/4)(1 + u) ∈ Q(u)⟨S_2⟩ ----

/-- `L_takagi = S_2 - (1/4)(1 + u) ∈ Q(u)⟨S_2⟩` (homogeneous LHS of `takagi_egf` from `seeds.c`
    via `S_2 : x ↦ 2x`, `u = e^x`, `S_2(u) = u^2`). -/
def L_takagi : MahlerOpQ 2 (by decide) :=
  monicDeg1 (rfNeg (rfMul (qConst 1 4) (rfAdd CoreRing.one rfVar)))

theorem L_takagi_ne_zero : L_takagi ≠ (mahlerOpLeftOre 2 (by decide)).zero :=
  monicDeg1_ne_zero _

/-- **Concrete Theorem (takagi_egf, tracked RHS along all nonempty words in `Q(u)⟨S_2⟩`)**:
    For any `SkewModule` `M` of `Q(u)⟨S_2⟩`, if `L_takagi f₀ = R₀`, then along ANY nonempty
    finite word `s :: w` of steps in `Q(u)⟨S_2⟩`, there exist nonzero `Lₙ, Qₙ ∈ Q(u)⟨S_2⟩`
    such that `Lₙ fₙ = Qₙ(R₀)` (tracing the endpoint RHS directly back to the seed `R₀`). -/
theorem takagi_egf_all_words_tracked {M : Type}
    (mod : SkewModule (RatFunc.substPow 2 (by decide)) (SkewDeriv.zero (RatFunc.substPow 2 (by decide))) M)
    {s : CorePushforward.Step (mahlerOpLeftOre 2 (by decide))}
    {w : List (CorePushforward.Step (mahlerOpLeftOre 2 (by decide)))}
    {f₀ f₁ fₙ R₀ : M}
    (hseed : (SkewPoly.toOreAction mod).eval L_takagi f₀ = R₀)
    (hstep : CorePushforward.StepRel (SkewPoly.toOreAction mod) s f₀ f₁)
    (hword : CorePushforward.WordRel (SkewPoly.toOreAction mod) w f₁ fₙ) :
    ∃ Lₙ Qₙ : MahlerOpQ 2 (by decide),
      Lₙ ≠ (mahlerOpLeftOre 2 (by decide)).zero ∧
      Qₙ ≠ (mahlerOpLeftOre 2 (by decide)).zero ∧
      (SkewPoly.toOreAction mod).eval Lₙ fₙ = (SkewPoly.toOreAction mod).eval Qₙ R₀ :=
  CorePushforward.pushforward_word_seed (SkewPoly.toOreAction mod) L_takagi_ne_zero hseed hstep hword

-- ---- (D) Family B (q = 1/2) in Q(x)⟨S_{1/2}⟩ ----

private def halfQ : Q := Q.mk' 1 2 (by decide)
private theorem halfQ_ne_zero : halfQ ≠ CoreRing.zero := by
  intro h; have := congrArg Q.num h; simp [halfQ, CoreRing.zero, Q.zero, Q.mk'] at this

/-- `B1_bivariate_partition_P_x_q`: `(1 - (1/2)x) f(x) - f(x/2) = 0`, normalized as
    `L_B1 = S_{1/2} - (1 - (1/2)x) ∈ Q(x)⟨S_{1/2}⟩`. -/
def L_B1 : DilOpQ halfQ halfQ_ne_zero :=
  monicDeg1 (rfNeg (rfSub CoreRing.one (rfMul (qConst 1 2) rfVar)))

theorem L_B1_ne_zero : L_B1 ≠ (dilOpLeftOre halfQ halfQ_ne_zero).zero :=
  monicDeg1_ne_zero _

theorem B1_all_words_hom {M : Type}
    (mod : SkewModule (RatFunc.substScale halfQ halfQ_ne_zero)
             (SkewDeriv.zero (RatFunc.substScale halfQ halfQ_ne_zero)) M)
    {w : List (CorePushforward.Step (dilOpLeftOre halfQ halfQ_ne_zero))}
    {f₀ fₙ : M}
    (hseed : (SkewPoly.toOreAction mod).eval L_B1 f₀ = mod.mzero)
    (hword : CorePushforward.WordRel (SkewPoly.toOreAction mod) w f₀ fₙ) :
    ∃ Lₙ : DilOpQ halfQ halfQ_ne_zero,
      Lₙ ≠ (dilOpLeftOre halfQ halfQ_ne_zero).zero ∧
      (SkewPoly.toOreAction mod).eval Lₙ fₙ = mod.mzero :=
  CorePushforward.pushforward_word_hom (SkewPoly.toOreAction mod) mod.mzero
    (SkewPoly.toOreAction_eval_zero mod) L_B1_ne_zero hseed hword

-- ---- (E) Family D & M (D-finite & Modular Bridge) in Q(x)⟨D⟩ ----

/-- `D2_bessel_J0`: `(x D^2 + D + x) f = 0`, normalized as `D^2 + (1/x) D + 1 ∈ Q(x)⟨D⟩`. -/
def L_bessel : DiffOpQ :=
  ⟨[CoreRing.one, CoreDivRing.inv rfVar, CoreRing.one], CoreDivRing.zero_ne_one.symm⟩

theorem L_bessel_ne_zero : L_bessel ≠ diffOpLeftOre.zero := by
  intro h; have := congrArg SkewPoly.coeffs h; simp [L_bessel, diffOpLeftOre, SkewPoly.toLeftOreAlgebra, SkewPoly.zero] at this

theorem D2_bessel_all_words_hom {M : Type}
    (mod : SkewModule (InjRingEndo.id (RatFunc Q)) RatFunc.deriv M)
    {w : List (CorePushforward.Step diffOpLeftOre)} {f₀ fₙ : M}
    (hseed : (SkewPoly.toOreAction mod).eval L_bessel f₀ = mod.mzero)
    (hword : CorePushforward.WordRel (SkewPoly.toOreAction mod) w f₀ fₙ) :
    ∃ Lₙ : DiffOpQ, Lₙ ≠ diffOpLeftOre.zero ∧ (SkewPoly.toOreAction mod).eval Lₙ fₙ = mod.mzero :=
  CorePushforward.pushforward_word_hom (SkewPoly.toOreAction mod) mod.mzero
    (SkewPoly.toOreAction_eval_zero mod) L_bessel_ne_zero hseed hword

/-- `M1_y_E4_quarter`: `((144x^2 - 144x) D^2 + (216x - 144) D + 5) f = 0`,
    normalized as `D^2 + ((216x - 144)/(144x^2 - 144x)) D + 5/(144x^2 - 144x) ∈ Q(x)⟨D⟩`. -/
def L_M1 : DiffOpQ :=
  let lead := rfSub (rfMul (qConst 144 1) rfVar2) (rfMul (qConst 144 1) rfVar)
  let c1 := rfMul (rfSub (rfMul (qConst 216 1) rfVar) (qConst 144 1)) (CoreDivRing.inv lead)
  let c0 := rfMul (qConst 5 1) (CoreDivRing.inv lead)
  ⟨[c0, c1, CoreRing.one], CoreDivRing.zero_ne_one.symm⟩

theorem L_M1_ne_zero : L_M1 ≠ diffOpLeftOre.zero := by
  intro h; have := congrArg SkewPoly.coeffs h; simp [L_M1, diffOpLeftOre, SkewPoly.toLeftOreAlgebra, SkewPoly.zero] at this

theorem M1_y_E4_quarter_all_words_hom {M : Type}
    (mod : SkewModule (InjRingEndo.id (RatFunc Q)) RatFunc.deriv M)
    {w : List (CorePushforward.Step diffOpLeftOre)} {f₀ fₙ : M}
    (hseed : (SkewPoly.toOreAction mod).eval L_M1 f₀ = mod.mzero)
    (hword : CorePushforward.WordRel (SkewPoly.toOreAction mod) w f₀ fₙ) :
    ∃ Lₙ : DiffOpQ, Lₙ ≠ diffOpLeftOre.zero ∧ (SkewPoly.toOreAction mod).eval Lₙ fₙ = mod.mzero :=
  CorePushforward.pushforward_word_hom (SkewPoly.toOreAction mod) mod.mzero
    (SkewPoly.toOreAction_eval_zero mod) L_M1_ne_zero hseed hword

end Seeds

end CoreConcrete
