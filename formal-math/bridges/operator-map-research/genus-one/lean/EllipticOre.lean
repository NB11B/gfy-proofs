import CorePushforward
import CoreAlgebra
import CoreRat
import SkewPoly
import RatFunc

/-!
# Genus-1 Elliptic Function Field K = Q(x)[Y]/(Y² - Q(x)) and Left Ore Algebra K⟨δ_E⟩
(Pure Lean 4 Core — Zero Mathlib, Zero Std/Batteries, Zero sorry)

Constructs:
1. Quadratic field extension `QuadExt F d` = F[Y]/(Y² - d) for any `CoreField F` and any
   non-square `d : F`, proving `CoreField (QuadExt F d)`.
2. Invariant holomorphic derivation `deltaE = Y · ∂` on `QuadExt F d` from any derivation
   `∂ : SkewDeriv (InjRingEndo.id F)` (when 2 is invertible in F), proving `SkewDeriv`.
3. Non-square theorem `cubic_not_square_ratFunc` for any cubic polynomial Q(x) ∈ Q[x]
   (by length/degree parity: odd vs even in `Poly Q`).
4. Concrete Left Ore algebras `EllipticOp11` = K₁₁⟨δ_E⟩ for X₀(11)
   (Q₁₁(x) = 4x³ - 4x² - 40x - 79) and `EllipticOp15` = K₁₅⟨δ_E⟩ for X₀(15)
   (Q₁₅(x) = 4x³ + 5x² - 38x - 39), proving `CorePushforward.LeftOreAlgebra` and
   instantiating the all-words pushforward theorem `CorePushforward.pushforward_word_seed`.
-/

namespace CoreConcrete

universe u

-- ============================================================================
-- 1. Quadratic Field Extension F[Y]/(Y² - d)
-- ============================================================================

structure QuadExt (F : Type u) (d : F) where
  re : F
  im : F

namespace QuadExt

section Basic
variable {F : Type u} {d : F}

@[ext]
theorem ext {u v : QuadExt F d} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp at h1 h2; rw [h1, h2]
end Basic

variable {F : Type u} [CoreField F] {d : F}

instance : DecidableEq (QuadExt F d) := fun u v =>
  match CoreDivRing.decEq u.re v.re, CoreDivRing.decEq u.im v.im with
  | isTrue h1, isTrue h2 => isTrue (ext h1 h2)
  | isFalse h1, _ => isFalse (fun h => h1 (congrArg QuadExt.re h))
  | _, isFalse h2 => isFalse (fun h => h2 (congrArg QuadExt.im h))

def zero : QuadExt F d := ⟨CoreRing.zero, CoreRing.zero⟩
def one  : QuadExt F d := ⟨CoreRing.one, CoreRing.zero⟩
def add (u v : QuadExt F d) : QuadExt F d := ⟨CoreRing.add u.re v.re, CoreRing.add u.im v.im⟩
def neg (u : QuadExt F d) : QuadExt F d := ⟨CoreRing.neg u.re, CoreRing.neg u.im⟩
def mul (u v : QuadExt F d) : QuadExt F d :=
  ⟨CoreRing.add (CoreRing.mul u.re v.re) (CoreRing.mul d (CoreRing.mul u.im v.im)),
   CoreRing.add (CoreRing.mul u.re v.im) (CoreRing.mul u.im v.re)⟩

def norm (u : QuadExt F d) : F :=
  CoreRing.sub (CoreRing.mul u.re u.re) (CoreRing.mul d (CoreRing.mul u.im u.im))

def inv (u : QuadExt F d) : QuadExt F d :=
  let n := norm u
  let ni := CoreDivRing.inv n
  ⟨CoreRing.mul u.re ni, CoreRing.mul (CoreRing.neg u.im) ni⟩

private theorem add_ac1 (a b c e : F) :
    CoreRing.add (CoreRing.add a b) (CoreRing.add c e) =
    CoreRing.add (CoreRing.add a c) (CoreRing.add b e) := by
  rw [CoreRing.add_assoc, ← CoreRing.add_assoc b c e, CoreRing.add_comm b c,
      CoreRing.add_assoc c b e, ← CoreRing.add_assoc]

private theorem mul_comm_left (a b c : F) :
    CoreRing.mul a (CoreRing.mul b c) = CoreRing.mul b (CoreRing.mul a c) := by
  rw [← CoreRing.mul_assoc, CoreField.mul_comm a b, CoreRing.mul_assoc]

instance instCoreRing : CoreRing (QuadExt F d) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := by apply ext <;> exact CoreRing.add_assoc _ _ _
  zero_add a := by apply ext <;> exact CoreRing.zero_add _
  add_zero a := by apply ext <;> exact CoreRing.add_zero _
  add_comm a b := by apply ext <;> exact CoreRing.add_comm _ _
  add_left_neg a := by apply ext <;> exact CoreRing.add_left_neg _
  one_mul a := by
    apply ext
    · show CoreRing.add (CoreRing.mul CoreRing.one a.re) (CoreRing.mul d (CoreRing.mul CoreRing.zero a.im)) = a.re
      rw [CoreRing.one_mul, CoreRing.zero_mul, CoreRing.mul_zero, CoreRing.add_zero]
    · show CoreRing.add (CoreRing.mul CoreRing.one a.im) (CoreRing.mul CoreRing.zero a.re) = a.im
      rw [CoreRing.one_mul, CoreRing.zero_mul, CoreRing.add_zero]
  mul_one a := by
    apply ext
    · show CoreRing.add (CoreRing.mul a.re CoreRing.one) (CoreRing.mul d (CoreRing.mul a.im CoreRing.zero)) = a.re
      rw [CoreRing.mul_one, CoreRing.mul_zero, CoreRing.mul_zero, CoreRing.add_zero]
    · show CoreRing.add (CoreRing.mul a.re CoreRing.zero) (CoreRing.mul a.im CoreRing.one) = a.im
      rw [CoreRing.mul_zero, CoreRing.mul_one, CoreRing.zero_add]
  mul_assoc a b c := by
    apply ext
    · show CoreRing.add
             (CoreRing.mul (CoreRing.add (CoreRing.mul a.re b.re) (CoreRing.mul d (CoreRing.mul a.im b.im))) c.re)
             (CoreRing.mul d (CoreRing.mul (CoreRing.add (CoreRing.mul a.re b.im) (CoreRing.mul a.im b.re)) c.im)) =
           CoreRing.add
             (CoreRing.mul a.re (CoreRing.add (CoreRing.mul b.re c.re) (CoreRing.mul d (CoreRing.mul b.im c.im))))
             (CoreRing.mul d (CoreRing.mul a.im (CoreRing.add (CoreRing.mul b.re c.im) (CoreRing.mul b.im c.re))))
      rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.left_distrib,
          CoreRing.left_distrib, CoreRing.left_distrib, CoreRing.left_distrib]
      -- LHS: ((a.re*b.re)*c.re + (d*(a.im*b.im))*c.re) + (d*((a.re*b.im)*c.im) + d*((a.im*b.re)*c.im))
      -- RHS: (a.re*(b.re*c.re) + a.re*(d*(b.im*c.im))) + (d*(a.im*(b.re*c.im)) + d*(a.im*(b.im*c.re)))
      have h1 : CoreRing.mul (CoreRing.mul a.re b.re) c.re = CoreRing.mul a.re (CoreRing.mul b.re c.re) :=
        CoreRing.mul_assoc _ _ _
      have h2 : CoreRing.mul (CoreRing.mul d (CoreRing.mul a.im b.im)) c.re =
                CoreRing.mul d (CoreRing.mul a.im (CoreRing.mul b.im c.re)) := by
        rw [CoreRing.mul_assoc, CoreRing.mul_assoc]
      have h3 : CoreRing.mul d (CoreRing.mul (CoreRing.mul a.re b.im) c.im) =
                CoreRing.mul a.re (CoreRing.mul d (CoreRing.mul b.im c.im)) := by
        rw [CoreRing.mul_assoc a.re b.im c.im, mul_comm_left d a.re]
      have h4 : CoreRing.mul d (CoreRing.mul (CoreRing.mul a.im b.re) c.im) =
                CoreRing.mul d (CoreRing.mul a.im (CoreRing.mul b.re c.im)) := by
        rw [CoreRing.mul_assoc a.im b.re c.im]
      rw [h1, h2, h3, h4, add_ac1]
      congr 1
      exact CoreRing.add_comm _ _
    · show CoreRing.add
             (CoreRing.mul (CoreRing.add (CoreRing.mul a.re b.re) (CoreRing.mul d (CoreRing.mul a.im b.im))) c.im)
             (CoreRing.mul (CoreRing.add (CoreRing.mul a.re b.im) (CoreRing.mul a.im b.re)) c.re) =
           CoreRing.add
             (CoreRing.mul a.re (CoreRing.add (CoreRing.mul b.re c.im) (CoreRing.mul b.im c.re)))
             (CoreRing.mul a.im (CoreRing.add (CoreRing.mul b.re c.re) (CoreRing.mul d (CoreRing.mul b.im c.im))))
      rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.left_distrib, CoreRing.left_distrib]
      have h1 : CoreRing.mul (CoreRing.mul a.re b.re) c.im = CoreRing.mul a.re (CoreRing.mul b.re c.im) :=
        CoreRing.mul_assoc _ _ _
      have h2 : CoreRing.mul (CoreRing.mul d (CoreRing.mul a.im b.im)) c.im =
                CoreRing.mul a.im (CoreRing.mul d (CoreRing.mul b.im c.im)) := by
        rw [CoreRing.mul_assoc, CoreRing.mul_assoc, mul_comm_left d a.im]
      have h3 : CoreRing.mul (CoreRing.mul a.re b.im) c.re = CoreRing.mul a.re (CoreRing.mul b.im c.re) :=
        CoreRing.mul_assoc _ _ _
      have h4 : CoreRing.mul (CoreRing.mul a.im b.re) c.re = CoreRing.mul a.im (CoreRing.mul b.re c.re) :=
        CoreRing.mul_assoc _ _ _
      rw [h1, h2, h3, h4, add_ac1]
      congr 1
      exact CoreRing.add_comm _ _
  left_distrib a b c := by
    apply ext
    · show CoreRing.add (CoreRing.mul a.re (CoreRing.add b.re c.re))
                        (CoreRing.mul d (CoreRing.mul a.im (CoreRing.add b.im c.im))) =
           CoreRing.add (CoreRing.add (CoreRing.mul a.re b.re) (CoreRing.mul d (CoreRing.mul a.im b.im)))
                        (CoreRing.add (CoreRing.mul a.re c.re) (CoreRing.mul d (CoreRing.mul a.im c.im)))
      rw [CoreRing.left_distrib, CoreRing.left_distrib, CoreRing.left_distrib, add_ac1]
    · show CoreRing.add (CoreRing.mul a.re (CoreRing.add b.im c.im))
                        (CoreRing.mul a.im (CoreRing.add b.re c.re)) =
           CoreRing.add (CoreRing.add (CoreRing.mul a.re b.im) (CoreRing.mul a.im b.re))
                        (CoreRing.add (CoreRing.mul a.re c.im) (CoreRing.mul a.im c.re))
      rw [CoreRing.left_distrib, CoreRing.left_distrib, add_ac1]
  right_distrib a b c := by
    apply ext
    · show CoreRing.add (CoreRing.mul (CoreRing.add a.re b.re) c.re)
                        (CoreRing.mul d (CoreRing.mul (CoreRing.add a.im b.im) c.im)) =
           CoreRing.add (CoreRing.add (CoreRing.mul a.re c.re) (CoreRing.mul d (CoreRing.mul a.im c.im)))
                        (CoreRing.add (CoreRing.mul b.re c.re) (CoreRing.mul d (CoreRing.mul b.im c.im)))
      rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.left_distrib, add_ac1]
    · show CoreRing.add (CoreRing.mul (CoreRing.add a.re b.re) c.im)
                        (CoreRing.mul (CoreRing.add a.im b.im) c.re) =
           CoreRing.add (CoreRing.add (CoreRing.mul a.re c.im) (CoreRing.mul a.im c.re))
                        (CoreRing.add (CoreRing.mul b.re c.im) (CoreRing.mul b.im c.re))
      rw [CoreRing.right_distrib, CoreRing.right_distrib, add_ac1]

theorem mul_comm (a b : QuadExt F d) : mul a b = mul b a := by
  apply ext
  · show CoreRing.add (CoreRing.mul a.re b.re) (CoreRing.mul d (CoreRing.mul a.im b.im)) =
         CoreRing.add (CoreRing.mul b.re a.re) (CoreRing.mul d (CoreRing.mul b.im a.im))
    rw [CoreField.mul_comm a.re b.re, CoreField.mul_comm a.im b.im]
  · show CoreRing.add (CoreRing.mul a.re b.im) (CoreRing.mul a.im b.re) =
         CoreRing.add (CoreRing.mul b.re a.im) (CoreRing.mul b.im a.re)
    rw [CoreRing.add_comm, CoreField.mul_comm a.im b.re, CoreField.mul_comm a.re b.im]

theorem norm_ne_zero (hns : ∀ a b : F, CoreRing.mul a a = CoreRing.mul d (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero)
    {u : QuadExt F d} (hu : u ≠ zero) : norm u ≠ CoreRing.zero := by
  intro h0
  have heq : CoreRing.mul u.re u.re = CoreRing.mul d (CoreRing.mul u.im u.im) := by
    have h1 : CoreRing.add (norm u) (CoreRing.mul d (CoreRing.mul u.im u.im)) =
              CoreRing.add CoreRing.zero (CoreRing.mul d (CoreRing.mul u.im u.im)) := congrArg (fun z => CoreRing.add z _) h0
    unfold norm CoreRing.sub at h1
    rw [CoreRing.add_assoc, CoreRing.add_left_neg, CoreRing.add_zero, CoreRing.zero_add] at h1
    exact h1
  have ⟨hre, him⟩ := hns u.re u.im heq
  exact hu (ext hre him)

private theorem mul_inv_cancel_aux
    (hns : ∀ a b : F, CoreRing.mul a a = CoreRing.mul d (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero)
    {u : QuadExt F d} (hu : u ≠ zero) : mul u (inv u) = one := by
  have hn : norm u ≠ CoreRing.zero := norm_ne_zero hns hu
  apply ext
  · show CoreRing.add (CoreRing.mul u.re (CoreRing.mul u.re (CoreDivRing.inv (norm u))))
                      (CoreRing.mul d (CoreRing.mul u.im (CoreRing.mul (CoreRing.neg u.im) (CoreDivRing.inv (norm u))))) = CoreRing.one
    have hneg : CoreRing.mul d (CoreRing.mul u.im (CoreRing.mul (CoreRing.neg u.im) (CoreDivRing.inv (norm u)))) =
                CoreRing.mul (CoreRing.neg (CoreRing.mul d (CoreRing.mul u.im u.im))) (CoreDivRing.inv (norm u)) := by
      rw [← CoreRing.mul_assoc u.im, CoreRing.mul_neg, CoreRing.neg_mul,
          CoreRing.mul_neg, ← CoreRing.mul_assoc d, CoreRing.neg_mul]
    rw [← CoreRing.mul_assoc u.re, hneg, ← CoreRing.right_distrib]
    exact CoreDivRing.mul_inv_cancel hn
  · show CoreRing.add (CoreRing.mul u.re (CoreRing.mul (CoreRing.neg u.im) (CoreDivRing.inv (norm u))))
                      (CoreRing.mul u.im (CoreRing.mul u.re (CoreDivRing.inv (norm u)))) = CoreRing.zero
    rw [← CoreRing.mul_assoc u.re, CoreRing.mul_neg, CoreRing.neg_mul,
        ← CoreRing.mul_assoc u.im, CoreField.mul_comm u.im u.re, CoreRing.add_left_neg]

@[instance_reducible]
def toCoreField (hns : ∀ a b : F, CoreRing.mul a a = CoreRing.mul d (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero) :
    CoreField (QuadExt F d) where
  inv := inv
  zero_ne_one := fun h => CoreDivRing.zero_ne_one (congrArg QuadExt.re h)
  inv_zero := by
    apply ext
    · show CoreRing.mul CoreRing.zero (CoreDivRing.inv (norm (zero : QuadExt F d))) = CoreRing.zero
      exact CoreRing.zero_mul _
    · show CoreRing.mul (CoreRing.neg CoreRing.zero) (CoreDivRing.inv (norm (zero : QuadExt F d))) = CoreRing.zero
      rw [CoreRing.neg_zero, CoreRing.zero_mul]
  mul_inv_cancel := fun hu => mul_inv_cancel_aux hns hu
  inv_mul_cancel := fun hu => by
    rw [show CoreRing.mul (inv _) _ = mul (inv _) _ from rfl, mul_comm]
    exact mul_inv_cancel_aux hns hu
  decEq := inferInstance
  mul_comm := mul_comm

-- ============================================================================
-- 2. Invariant Holomorphic Derivation δ_E = Y · ∂ on QuadExt F d
-- ============================================================================

def deltaEFun (dF : SkewDeriv (InjRingEndo.id F)) (inv2 : F) (u : QuadExt F d) : QuadExt F d :=
  ⟨CoreRing.add (CoreRing.mul (dF.toFun u.im) d)
                (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))),
   dF.toFun u.re⟩

private theorem add6_re (a b c e f g : F) :
    CoreRing.add (CoreRing.add (CoreRing.add a b) (CoreRing.add c e)) (CoreRing.add f g) =
    CoreRing.add (CoreRing.add (CoreRing.add a f) c) (CoreRing.add (CoreRing.add e g) b) := by
  calc CoreRing.add (CoreRing.add (CoreRing.add a b) (CoreRing.add c e)) (CoreRing.add f g)
      = CoreRing.add (CoreRing.add (CoreRing.add a c) (CoreRing.add b e)) (CoreRing.add f g) := by
          rw [add_ac1 a b c e]
    _ = CoreRing.add (CoreRing.add (CoreRing.add a c) f) (CoreRing.add (CoreRing.add b e) g) := by
          rw [add_ac1]
    _ = CoreRing.add (CoreRing.add (CoreRing.add a f) c) (CoreRing.add (CoreRing.add e g) b) := by
          congr 1
          · rw [CoreRing.add_assoc, CoreRing.add_comm c f, ← CoreRing.add_assoc]
          · rw [CoreRing.add_comm b e, CoreRing.add_assoc, CoreRing.add_comm b g, ← CoreRing.add_assoc]

private theorem add6_im (a b c e f g : F) :
    CoreRing.add (CoreRing.add a b) (CoreRing.add (CoreRing.add c e) (CoreRing.add f g)) =
    CoreRing.add (CoreRing.add a (CoreRing.add c f)) (CoreRing.add b (CoreRing.add e g)) := by
  calc CoreRing.add (CoreRing.add a b) (CoreRing.add (CoreRing.add c e) (CoreRing.add f g))
      = CoreRing.add (CoreRing.add a b) (CoreRing.add (CoreRing.add c f) (CoreRing.add e g)) := by
          rw [add_ac1 c e f g]
    _ = CoreRing.add (CoreRing.add a (CoreRing.add c f)) (CoreRing.add b (CoreRing.add e g)) := by
          rw [add_ac1]

def deltaE (dF : SkewDeriv (InjRingEndo.id F)) (inv2 : F)
    (h2 : CoreRing.mul (CoreRing.add CoreRing.one CoreRing.one) inv2 = CoreRing.one) :
    SkewDeriv (InjRingEndo.id (QuadExt F d)) where
  toFun := deltaEFun dF inv2
  map_add u v := by
    apply ext
    · unfold deltaEFun
      show CoreRing.add (CoreRing.mul (dF.toFun (CoreRing.add u.im v.im)) d)
                        (CoreRing.mul inv2 (CoreRing.mul (CoreRing.add u.im v.im) (dF.toFun d))) =
           CoreRing.add (CoreRing.add (CoreRing.mul (dF.toFun u.im) d) (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))))
                        (CoreRing.add (CoreRing.mul (dF.toFun v.im) d) (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d))))
      rw [dF.map_add, CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.left_distrib, add_ac1]
    · unfold deltaEFun
      exact dF.map_add u.re v.re
  map_mul u v := by
    have h2id : ∀ x : F, CoreRing.add (CoreRing.mul inv2 x) (CoreRing.mul inv2 x) = x := fun x => by
      rw [← CoreRing.right_distrib,
          show CoreRing.add inv2 inv2 = CoreRing.mul (CoreRing.add CoreRing.one CoreRing.one) inv2 by
            rw [CoreRing.right_distrib, CoreRing.one_mul], h2, CoreRing.one_mul]
    apply ext
    · unfold deltaEFun
      change CoreRing.add
               (CoreRing.mul (dF.toFun (CoreRing.add (CoreRing.mul u.re v.im) (CoreRing.mul u.im v.re))) d)
               (CoreRing.mul inv2 (CoreRing.mul (CoreRing.add (CoreRing.mul u.re v.im) (CoreRing.mul u.im v.re)) (dF.toFun d))) =
             CoreRing.add
               (CoreRing.add
                 (CoreRing.mul u.re (CoreRing.add (CoreRing.mul (dF.toFun v.im) d) (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d)))))
                 (CoreRing.mul d (CoreRing.mul u.im (dF.toFun v.re))))
               (CoreRing.add
                 (CoreRing.mul (CoreRing.add (CoreRing.mul (dF.toFun u.im) d) (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d)))) v.re)
                 (CoreRing.mul d (CoreRing.mul (dF.toFun u.re) v.im)))
      rw [dF.map_add, dF.map_mul, dF.map_mul]
      change CoreRing.add
               (CoreRing.mul (CoreRing.add
                 (CoreRing.add (CoreRing.mul u.re (dF.toFun v.im)) (CoreRing.mul (dF.toFun u.re) v.im))
                 (CoreRing.add (CoreRing.mul u.im (dF.toFun v.re)) (CoreRing.mul (dF.toFun u.im) v.re))) d)
               (CoreRing.mul inv2 (CoreRing.mul (CoreRing.add (CoreRing.mul u.re v.im) (CoreRing.mul u.im v.re)) (dF.toFun d))) = _
      rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.right_distrib,
          CoreRing.right_distrib, CoreRing.left_distrib,
          CoreRing.left_distrib u.re, CoreRing.right_distrib _ _ v.re]
      have t1 : CoreRing.mul (CoreRing.mul u.re (dF.toFun v.im)) d =
                CoreRing.mul u.re (CoreRing.mul (dF.toFun v.im) d) := CoreRing.mul_assoc _ _ _
      have t2 : CoreRing.mul (CoreRing.mul (dF.toFun u.re) v.im) d =
                CoreRing.mul d (CoreRing.mul (dF.toFun u.re) v.im) := CoreField.mul_comm _ d
      have t3 : CoreRing.mul (CoreRing.mul u.im (dF.toFun v.re)) d =
                CoreRing.mul d (CoreRing.mul u.im (dF.toFun v.re)) := CoreField.mul_comm _ d
      have t4 : CoreRing.mul (CoreRing.mul (dF.toFun u.im) v.re) d =
                CoreRing.mul (CoreRing.mul (dF.toFun u.im) d) v.re := by
        rw [CoreRing.mul_assoc, CoreField.mul_comm v.re d, ← CoreRing.mul_assoc]
      have t5 : CoreRing.mul inv2 (CoreRing.mul (CoreRing.mul u.re v.im) (dF.toFun d)) =
                CoreRing.mul u.re (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d))) := by
        rw [CoreRing.mul_assoc u.re, mul_comm_left inv2 u.re]
      have t6 : CoreRing.mul inv2 (CoreRing.mul (CoreRing.mul u.im v.re) (dF.toFun d)) =
                CoreRing.mul (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))) v.re := by
        rw [CoreRing.mul_assoc inv2, CoreRing.mul_assoc u.im, CoreField.mul_comm v.re (dF.toFun d),
            ← CoreRing.mul_assoc u.im, ← CoreRing.mul_assoc inv2]
      rw [t1, t2, t3, t4, t5, t6]
      exact add6_re _ _ _ _ _ _
    · unfold deltaEFun
      change dF.toFun (CoreRing.add (CoreRing.mul u.re v.re) (CoreRing.mul d (CoreRing.mul u.im v.im))) =
             CoreRing.add
               (CoreRing.add (CoreRing.mul u.re (dF.toFun v.re))
                             (CoreRing.mul u.im (CoreRing.add (CoreRing.mul (dF.toFun v.im) d) (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d))))))
               (CoreRing.add (CoreRing.mul (CoreRing.add (CoreRing.mul (dF.toFun u.im) d) (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d)))) v.im)
                             (CoreRing.mul (dF.toFun u.re) v.re))
      rw [dF.map_add, dF.map_mul, dF.map_mul, dF.map_mul]
      change CoreRing.add
               (CoreRing.add (CoreRing.mul u.re (dF.toFun v.re)) (CoreRing.mul (dF.toFun u.re) v.re))
               (CoreRing.add
                 (CoreRing.mul d (CoreRing.add (CoreRing.mul u.im (dF.toFun v.im)) (CoreRing.mul (dF.toFun u.im) v.im)))
                 (CoreRing.mul (dF.toFun d) (CoreRing.mul u.im v.im))) = _
      rw [CoreRing.left_distrib d, CoreRing.left_distrib u.im, CoreRing.right_distrib _ _ v.im]
      have s1 : CoreRing.mul d (CoreRing.mul u.im (dF.toFun v.im)) =
                CoreRing.mul u.im (CoreRing.mul (dF.toFun v.im) d) := by
        rw [mul_comm_left d u.im, CoreField.mul_comm d (dF.toFun v.im)]
      have s2 : CoreRing.mul d (CoreRing.mul (dF.toFun u.im) v.im) =
                CoreRing.mul (CoreRing.mul (dF.toFun u.im) d) v.im := by
        rw [← CoreRing.mul_assoc, CoreField.mul_comm d (dF.toFun u.im)]
      have s3 : CoreRing.mul inv2 (CoreRing.mul (dF.toFun d) (CoreRing.mul u.im v.im)) =
                CoreRing.mul u.im (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d))) := by
        rw [mul_comm_left (dF.toFun d) u.im, mul_comm_left inv2 u.im, CoreField.mul_comm (dF.toFun d) v.im]
      have s4 : CoreRing.mul inv2 (CoreRing.mul (dF.toFun d) (CoreRing.mul u.im v.im)) =
                CoreRing.mul (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))) v.im := by
        rw [← CoreRing.mul_assoc (dF.toFun d) u.im v.im, CoreField.mul_comm (dF.toFun d) u.im,
            ← CoreRing.mul_assoc inv2]
      have hsplit : CoreRing.mul (dF.toFun d) (CoreRing.mul u.im v.im) =
                    CoreRing.add (CoreRing.mul u.im (CoreRing.mul inv2 (CoreRing.mul v.im (dF.toFun d))))
                                 (CoreRing.mul (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))) v.im) := by
        rw [← s3, ← s4, h2id]
      rw [s1, s2, hsplit]
      rw [CoreRing.add_comm (CoreRing.add (CoreRing.mul (CoreRing.mul (dF.toFun u.im) d) v.im)
                                          (CoreRing.mul (CoreRing.mul inv2 (CoreRing.mul u.im (dF.toFun d))) v.im))
                            (CoreRing.mul (dF.toFun u.re) v.re)]
      exact add6_im _ _ _ _ _ _

end QuadExt

-- ============================================================================
-- 3. Cubic Polynomials Are Never Squares in Q(x) (Degree Parity)
-- ============================================================================

private theorem poly_mul_len {p q : Poly Q} (hp : p ≠ SkewPoly.zero) (hq : q ≠ SkewPoly.zero) :
    (SkewPoly.mul p q).coeffs.length = p.coeffs.length + q.coeffs.length - 1 := by
  have hpne : p.coeffs ≠ [] := fun h => hp (SkewPoly.ext h)
  have hqne : q.coeffs ≠ [] := fun h => hq (SkewPoly.ext h)
  exact (SkewList.mul_spec _ _ p.norm q.norm hpne hqne).1

theorem cubic_not_square_poly (P : Poly Q) (hdeg : P.coeffs.length = 4) :
    ∀ (p q : Poly Q), SkewPoly.mul p p = SkewPoly.mul P (SkewPoly.mul q q) →
      p = SkewPoly.zero ∧ q = SkewPoly.zero := by
  intro p q heq
  have hPne : P ≠ SkewPoly.zero := by
    intro h0; have : P.coeffs.length = 0 := congrArg (fun x => x.coeffs.length) h0; omega
  by_cases hq : q = SkewPoly.zero
  · rw [hq] at heq
    have hz : SkewPoly.mul (SkewPoly.zero : Poly Q) SkewPoly.zero = SkewPoly.zero := CoreRing.mul_zero _
    have hz2 : SkewPoly.mul P (SkewPoly.zero : Poly Q) = SkewPoly.zero := CoreRing.mul_zero _
    rw [hz, hz2] at heq
    have hp : p = SkewPoly.zero := by
      by_cases h : p = SkewPoly.zero
      · exact h
      · exact absurd heq (SkewPoly.mul_ne_zero h h)
    exact ⟨hp, hq⟩
  · have hq2ne : SkewPoly.mul q q ≠ SkewPoly.zero := SkewPoly.mul_ne_zero hq hq
    have hpne : p ≠ SkewPoly.zero := by
      intro hp0
      rw [hp0] at heq
      have hz : SkewPoly.mul (SkewPoly.zero : Poly Q) SkewPoly.zero = SkewPoly.zero := CoreRing.zero_mul _
      rw [hz] at heq
      exact SkewPoly.mul_ne_zero hPne hq2ne heq.symm
    have hlhs : (SkewPoly.mul p p).coeffs.length = p.coeffs.length + p.coeffs.length - 1 :=
      poly_mul_len hpne hpne
    have hrhs1 : (SkewPoly.mul P (SkewPoly.mul q q)).coeffs.length =
                 P.coeffs.length + (SkewPoly.mul q q).coeffs.length - 1 :=
      poly_mul_len hPne hq2ne
    have hrhs2 : (SkewPoly.mul q q).coeffs.length = q.coeffs.length + q.coeffs.length - 1 :=
      poly_mul_len hq hq
    have hlen : (SkewPoly.mul p p).coeffs.length = (SkewPoly.mul P (SkewPoly.mul q q)).coeffs.length :=
      congrArg (fun x => x.coeffs.length) heq
    have hp_pos : p.coeffs.length ≥ 1 := by
      cases hc : p.coeffs with
      | nil => exact absurd (SkewPoly.ext hc) hpne
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hq_pos : q.coeffs.length ≥ 1 := by
      cases hc : q.coeffs with
      | nil => exact absurd (SkewPoly.ext hc) hq
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    omega

theorem cubic_not_square_ratFunc (P : Poly Q) (hdeg : P.coeffs.length = 4) :
    ∀ (a b : RatFunc Q),
      CoreRing.mul a a = CoreRing.mul (RatFunc.ofPoly P) (CoreRing.mul b b) →
      a = CoreRing.zero ∧ b = CoreRing.zero := by
  intro a b
  induction a using Quot.ind with | _ fa =>
  induction b using Quot.ind with | _ fb =>
  intro heq
  have hrel : CoreRing.mul (SkewPoly.mul fa.num fa.num) (SkewPoly.mul SkewPoly.one (SkewPoly.mul fb.den fb.den)) =
              CoreRing.mul (SkewPoly.mul P (SkewPoly.mul fb.num fb.num)) (SkewPoly.mul fa.den fa.den) :=
    RatFunc.mk_eq_iff.mp heq
  have hl : SkewPoly.mul (SkewPoly.mul fa.num fb.den) (SkewPoly.mul fa.num fb.den) =
            CoreRing.mul (SkewPoly.mul fa.num fa.num) (SkewPoly.mul SkewPoly.one (SkewPoly.mul fb.den fb.den)) := by
    change CoreRing.mul (CoreRing.mul fa.num fb.den) (CoreRing.mul fa.num fb.den) =
           CoreRing.mul (CoreRing.mul fa.num fa.num) (CoreRing.mul CoreRing.one (CoreRing.mul fb.den fb.den))
    rw [CoreRing.one_mul]
    show CoreRing.mul (CoreRing.mul fa.num fb.den) (CoreRing.mul fa.num fb.den) =
         CoreRing.mul (CoreRing.mul fa.num fa.num) (CoreRing.mul fb.den fb.den)
    rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc fb.den fa.num fb.den,
        CoreCommRing.mul_comm fb.den fa.num, CoreRing.mul_assoc fa.num fb.den fb.den,
        ← CoreRing.mul_assoc]
  have hr : SkewPoly.mul P (SkewPoly.mul (SkewPoly.mul fb.num fa.den) (SkewPoly.mul fb.num fa.den)) =
            CoreRing.mul (SkewPoly.mul P (SkewPoly.mul fb.num fb.num)) (SkewPoly.mul fa.den fa.den) := by
    show CoreRing.mul P (CoreRing.mul (CoreRing.mul fb.num fa.den) (CoreRing.mul fb.num fa.den)) =
         CoreRing.mul (CoreRing.mul P (CoreRing.mul fb.num fb.num)) (CoreRing.mul fa.den fa.den)
    rw [CoreRing.mul_assoc P, CoreRing.mul_assoc fb.num fa.den,
        ← CoreRing.mul_assoc fa.den fb.num fa.den, CoreCommRing.mul_comm fa.den fb.num,
        CoreRing.mul_assoc fb.num fa.den fa.den, ← CoreRing.mul_assoc fb.num fb.num]
  have hsq : SkewPoly.mul (SkewPoly.mul fa.num fb.den) (SkewPoly.mul fa.num fb.den) =
             SkewPoly.mul P (SkewPoly.mul (SkewPoly.mul fb.num fa.den) (SkewPoly.mul fb.num fa.den)) := by
    rw [hl, hrel, ← hr]
  have ⟨h1, h2⟩ := cubic_not_square_poly P hdeg _ _ hsq
  have hfa : fa.num = SkewPoly.zero := by
    by_cases h : fa.num = SkewPoly.zero
    · exact h
    · exact absurd h1 (SkewPoly.mul_ne_zero h fb.den_ne)
  have hfb : fb.num = SkewPoly.zero := by
    by_cases h : fb.num = SkewPoly.zero
    · exact h
    · exact absurd h2 (SkewPoly.mul_ne_zero h fa.den_ne)
  constructor
  · exact RatFunc.mk_eq_iff.mpr (by
      show CoreRing.mul fa.num CoreRing.one = CoreRing.mul CoreRing.zero fa.den
      rw [hfa]; change CoreRing.mul CoreRing.zero CoreRing.one = CoreRing.mul CoreRing.zero fa.den
      rw [CoreRing.zero_mul, CoreRing.zero_mul])
  · exact RatFunc.mk_eq_iff.mpr (by
      show CoreRing.mul fb.num CoreRing.one = CoreRing.mul CoreRing.zero fb.den
      rw [hfb]; change CoreRing.mul CoreRing.zero CoreRing.one = CoreRing.mul CoreRing.zero fb.den
      rw [CoreRing.zero_mul, CoreRing.zero_mul])

-- ============================================================================
-- 4. Concrete Genus-1 Instantiations: X₀(11) and X₀(15)
-- ============================================================================

private def qInt (n : Int) : Q := Q.ofInt n

private def cubicPoly (c0 c1 c2 c3 : Int) (hc3 : qInt c3 ≠ CoreRing.zero) : Poly Q :=
  ⟨[qInt c0, qInt c1, qInt c2, qInt c3], hc3⟩

/-- X₀(11) cubic: `Q₁₁(x) = 4x³ - 4x² - 40x - 79` (from `y² + y = x³ - x² - 10x - 20`, `Y = 2y+1`). -/
def Q11_poly : Poly Q := cubicPoly (-79) (-40) (-4) 4 (by decide)
def Q11 : RatFunc Q := RatFunc.ofPoly Q11_poly

/-- X₀(15) cubic: `Q₁₅(x) = 4x³ + 5x² - 38x - 39` (from `y² + xy + y = x³ + x² - 10x - 10`, `Y = 2y+x+1`). -/
def Q15_poly : Poly Q := cubicPoly (-39) (-38) 5 4 (by decide)
def Q15 : RatFunc Q := RatFunc.ofPoly Q15_poly

theorem Q11_not_square : ∀ a b : RatFunc Q,
    CoreRing.mul a a = CoreRing.mul Q11 (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero :=
  cubic_not_square_ratFunc Q11_poly rfl

theorem Q15_not_square : ∀ a b : RatFunc Q,
    CoreRing.mul a a = CoreRing.mul Q15 (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero :=
  cubic_not_square_ratFunc Q15_poly rfl

/-- Elliptic function fields `K₁₁ = Q(X₀(11))` and `K₁₅ = Q(X₀(15))`. -/
abbrev EllipticField11 := QuadExt (RatFunc Q) Q11
abbrev EllipticField15 := QuadExt (RatFunc Q) Q15

instance instField11 : CoreField EllipticField11 := QuadExt.toCoreField Q11_not_square
instance instField15 : CoreField EllipticField15 := QuadExt.toCoreField Q15_not_square

/-- `1/2` in `RatFunc Q`. -/
def inv2RatFunc : RatFunc Q := RatFunc.ofPoly ⟨[Q.mk' 1 2 (by decide)], show Q.mk' 1 2 (by decide) ≠ Q.zero by decide⟩

theorem two_mul_inv2RatFunc :
    CoreRing.mul (CoreRing.add (CoreRing.one : RatFunc Q) CoreRing.one) inv2RatFunc = CoreRing.one := by
  apply RatFunc.mk_eq_iff.mpr
  show CoreRing.mul _ _ = CoreRing.mul _ _
  decide

/-- Invariant holomorphic derivation `δ_E = Y · d/dx` on `K₁₁` and `K₁₅`. -/
def deltaE11 : SkewDeriv (InjRingEndo.id EllipticField11) :=
  QuadExt.deltaE RatFunc.deriv inv2RatFunc two_mul_inv2RatFunc

def deltaE15 : SkewDeriv (InjRingEndo.id EllipticField15) :=
  QuadExt.deltaE RatFunc.deriv inv2RatFunc two_mul_inv2RatFunc

/-- Genus-1 Ore operator algebras `K₁₁⟨δ_E⟩` and `K₁₅⟨δ_E⟩`. -/
abbrev EllipticOp11 := SkewPoly EllipticField11 (InjRingEndo.id EllipticField11) deltaE11
abbrev EllipticOp15 := SkewPoly EllipticField15 (InjRingEndo.id EllipticField15) deltaE15

/-- **Main Genus-1 Theorem (X₀(11)):** `K₁₁⟨δ_E⟩` is a `CorePushforward.LeftOreAlgebra`. -/
def ellipticOp11LeftOre : CorePushforward.LeftOreAlgebra EllipticOp11 :=
  SkewPoly.toLeftOreAlgebra EllipticField11 (InjRingEndo.id EllipticField11) deltaE11

/-- **Main Genus-1 Theorem (X₀(15)):** `K₁₅⟨δ_E⟩` is a `CorePushforward.LeftOreAlgebra`. -/
def ellipticOp15LeftOre : CorePushforward.LeftOreAlgebra EllipticOp15 :=
  SkewPoly.toLeftOreAlgebra EllipticField15 (InjRingEndo.id EllipticField15) deltaE15

/-- **All-Words Pushforward Theorem on X₀(11):** Every nonzero operator `L₀ ∈ K₁₁⟨δ_E⟩`
    (in particular the Lamé-type seed `L₀ = δ_E² - (1/2) R₁₁(x, Y)`) pushes forward under
    every finite word of pushforward steps in `K₁₁⟨δ_E⟩`. -/
theorem pushforward_all_words_X0_11
    {Elem : Type} (act : CorePushforward.OreAction ellipticOp11LeftOre Elem)
    {s : CorePushforward.Step ellipticOp11LeftOre}
    {w : List (CorePushforward.Step ellipticOp11LeftOre)}
    {f₀ f₁ fₙ R₀ : Elem} {L₀ : EllipticOp11}
    (hL₀ : L₀ ≠ ellipticOp11LeftOre.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hstep : CorePushforward.StepRel act s f₀ f₁)
    (hword : CorePushforward.WordRel act w f₁ fₙ) :
    ∃ (Lₙ Qₙ : EllipticOp11),
      Lₙ ≠ ellipticOp11LeftOre.zero ∧ Qₙ ≠ ellipticOp11LeftOre.zero ∧
      act.eval Lₙ fₙ = act.eval Qₙ R₀ :=
  CorePushforward.pushforward_word_seed act hL₀ hseed hstep hword

/-- **All-Words Pushforward Theorem on X₀(15):** Same for `K₁₅⟨δ_E⟩`. -/
theorem pushforward_all_words_X0_15
    {Elem : Type} (act : CorePushforward.OreAction ellipticOp15LeftOre Elem)
    {s : CorePushforward.Step ellipticOp15LeftOre}
    {w : List (CorePushforward.Step ellipticOp15LeftOre)}
    {f₀ f₁ fₙ R₀ : Elem} {L₀ : EllipticOp15}
    (hL₀ : L₀ ≠ ellipticOp15LeftOre.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hstep : CorePushforward.StepRel act s f₀ f₁)
    (hword : CorePushforward.WordRel act w f₁ fₙ) :
    ∃ (Lₙ Qₙ : EllipticOp15),
      Lₙ ≠ ellipticOp15LeftOre.zero ∧ Qₙ ≠ ellipticOp15LeftOre.zero ∧
      act.eval Lₙ fₙ = act.eval Qₙ R₀ :=
  CorePushforward.pushforward_word_seed act hL₀ hseed hstep hword

end CoreConcrete
