/-!
# Core Algebraic Structures (Pure Lean 4 Core, Zero Mathlib)

Minimal ring, division ring, field, injective ring endomorphism, and skew-derivation
structures for constructing concrete Left Ore algebras in pure Lean 4 core.
-/

namespace CoreConcrete

universe u v

class CoreRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

def CoreRing.sub {R : Type u} [CoreRing R] (a b : R) : R :=
  CoreRing.add a (CoreRing.neg b)

class CoreCommRing (R : Type u) extends CoreRing R where
  mul_comm : ∀ a b : R, mul a b = mul b a

class CoreDivRing (D : Type u) extends CoreRing D where
  inv : D → D
  zero_ne_one : zero ≠ one
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ {a : D}, a ≠ zero → mul a (inv a) = one
  inv_mul_cancel : ∀ {a : D}, a ≠ zero → mul (inv a) a = one
  decEq : DecidableEq D

class CoreField (K : Type u) extends CoreDivRing K where
  mul_comm : ∀ a b : K, mul a b = mul b a

instance (D : Type u) [CoreDivRing D] : DecidableEq D := CoreDivRing.decEq

namespace CoreRing

variable {R : Type u} [CoreRing R]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem neg_zero : neg (zero : R) = zero := by
  have h : add (zero : R) (neg zero) = add zero zero := by
    rw [add_right_neg, add_zero]
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem eq_of_sub_eq_zero {a b : R} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  unfold sub at h1
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_iff {a b : R} : sub a b = zero ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

theorem left_distrib_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem right_distrib_sub (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

def npow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul a (npow a n)

def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one

end CoreRing

namespace CoreDivRing

variable {D : Type u} [CoreDivRing D]

theorem mul_ne_zero {a b : D} (ha : a ≠ CoreRing.zero) (hb : b ≠ CoreRing.zero) :
    CoreRing.mul a b ≠ CoreRing.zero := by
  intro hab
  have h1 : CoreRing.mul (CoreDivRing.inv a) (CoreRing.mul a b) = CoreRing.zero := by
    rw [hab, CoreRing.mul_zero]
  rw [← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel ha, CoreRing.one_mul] at h1
  exact hb h1

theorem mul_eq_zero {a b : D} (h : CoreRing.mul a b = CoreRing.zero) :
    a = CoreRing.zero ∨ b = CoreRing.zero := by
  refine Decidable.byCases (p := a = CoreRing.zero) (fun ha => ?_) (fun ha => ?_)
  · exact Or.inl ha
  · refine Decidable.byCases (p := b = CoreRing.zero) (fun hb => ?_) (fun hb => ?_)
    · exact Or.inr hb
    · exact False.elim (mul_ne_zero ha hb h)

theorem inv_ne_zero {a : D} (ha : a ≠ CoreRing.zero) : CoreDivRing.inv a ≠ CoreRing.zero := by
  intro hinv
  have h1 : CoreRing.mul a (CoreDivRing.inv a) = CoreRing.one := CoreDivRing.mul_inv_cancel ha
  rw [hinv, CoreRing.mul_zero] at h1
  exact CoreDivRing.zero_ne_one h1

end CoreDivRing

/-- A ring without zero divisors, with decidable equality and a constructive Left Ore witness.
    Every division ring is a `LeftOreDomain`, and every Ore extension `D[T; σ, δ]` over a
    `LeftOreDomain` is again a `LeftOreDomain`, enabling arbitrary iterated Ore extensions
    `K⟨D, S₁, …, S_k⟩` without quotients or `Classical.choice`. -/
class LeftOreDomain (D : Type u) extends CoreRing D where
  zero_ne_one : zero ≠ one
  mul_ne_zero : ∀ {a b : D}, a ≠ zero → b ≠ zero → mul a b ≠ zero
  decEq : DecidableEq D
  leftOre : ∀ (a b : D), a ≠ zero → b ≠ zero →
    { qr : D × D // qr.1 ≠ zero ∧ mul qr.1 a = mul qr.2 b }

instance (D : Type u) [LeftOreDomain D] : DecidableEq D := LeftOreDomain.decEq

instance (D : Type u) [CoreDivRing D] : LeftOreDomain D where
  zero_ne_one := CoreDivRing.zero_ne_one
  mul_ne_zero := fun ha hb => CoreDivRing.mul_ne_zero ha hb
  decEq := CoreDivRing.decEq
  leftOre := fun a b ha hb =>
    ⟨(CoreDivRing.inv a, CoreDivRing.inv b),
      CoreDivRing.inv_ne_zero ha,
      by rw [CoreDivRing.inv_mul_cancel ha, CoreDivRing.inv_mul_cancel hb]⟩

namespace LeftOreDomain

variable {D : Type u} [LeftOreDomain D]

theorem mul_eq_zero {a b : D} (h : CoreRing.mul a b = CoreRing.zero) :
    a = CoreRing.zero ∨ b = CoreRing.zero := by
  refine Decidable.byCases (p := a = CoreRing.zero) (fun ha => ?_) (fun ha => ?_)
  · exact Or.inl ha
  · refine Decidable.byCases (p := b = CoreRing.zero) (fun hb => ?_) (fun hb => ?_)
    · exact Or.inr hb
    · exact False.elim (LeftOreDomain.mul_ne_zero ha hb h)

theorem mul_left_cancel {c a b : D} (hc : c ≠ CoreRing.zero)
    (h : CoreRing.mul c a = CoreRing.mul c b) : a = b := by
  apply CoreRing.eq_of_sub_eq_zero
  have h1 : CoreRing.mul c (CoreRing.sub a b) = CoreRing.zero := by
    rw [CoreRing.left_distrib_sub, h, CoreRing.sub_self]
  refine Decidable.byCases (p := CoreRing.sub a b = CoreRing.zero) (fun hab => hab) (fun hab => ?_)
  exact False.elim (LeftOreDomain.mul_ne_zero hc hab h1)

theorem mul_right_cancel {c a b : D} (hc : c ≠ CoreRing.zero)
    (h : CoreRing.mul a c = CoreRing.mul b c) : a = b := by
  apply CoreRing.eq_of_sub_eq_zero
  have h1 : CoreRing.mul (CoreRing.sub a b) c = CoreRing.zero := by
    rw [CoreRing.right_distrib_sub, h, CoreRing.sub_self]
  refine Decidable.byCases (p := CoreRing.sub a b = CoreRing.zero) (fun hab => hab) (fun hab => ?_)
  exact False.elim (LeftOreDomain.mul_ne_zero hab hc h1)

end LeftOreDomain

/-- An injective ring endomorphism `σ : R → R`. -/
structure InjRingEndo (R : Type u) [CoreRing R] where
  toFun : R → R
  map_zero : toFun CoreRing.zero = CoreRing.zero
  map_one : toFun CoreRing.one = CoreRing.one
  map_add : ∀ a b : R, toFun (CoreRing.add a b) = CoreRing.add (toFun a) (toFun b)
  map_mul : ∀ a b : R, toFun (CoreRing.mul a b) = CoreRing.mul (toFun a) (toFun b)
  injective : ∀ {a b : R}, toFun a = toFun b → a = b

namespace InjRingEndo

variable {R : Type u} [CoreRing R]

def id (R : Type u) [CoreRing R] : InjRingEndo R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  injective := fun h => h

theorem map_neg (σ : InjRingEndo R) (a : R) :
    σ.toFun (CoreRing.neg a) = CoreRing.neg (σ.toFun a) := by
  symm
  apply CoreRing.neg_eq_of_add_eq_zero
  rw [← σ.map_add, CoreRing.add_right_neg, σ.map_zero]

theorem map_sub (σ : InjRingEndo R) (a b : R) :
    σ.toFun (CoreRing.sub a b) = CoreRing.sub (σ.toFun a) (σ.toFun b) := by
  unfold CoreRing.sub
  rw [σ.map_add, σ.map_neg]

theorem map_ne_zero (σ : InjRingEndo R) {a : R} (ha : a ≠ CoreRing.zero) :
    σ.toFun a ≠ CoreRing.zero := by
  intro h
  rw [← σ.map_zero] at h
  exact ha (σ.injective h)

def iter (σ : InjRingEndo R) : Nat → R → R
  | 0, a => a
  | n + 1, a => σ.toFun (iter σ n a)

theorem iter_ne_zero (σ : InjRingEndo R) (n : Nat) {a : R} (ha : a ≠ CoreRing.zero) :
    σ.iter n a ≠ CoreRing.zero := by
  induction n with
  | zero => exact ha
  | succ k ih => exact σ.map_ne_zero ih

end InjRingEndo

/-- A `σ`-derivation `δ : R → R` satisfying `δ(a + b) = δ(a) + δ(b)` and
    `δ(a · b) = σ(a) · δ(b) + δ(a) · b`. -/
structure SkewDeriv {R : Type u} [CoreRing R] (σ : InjRingEndo R) where
  toFun : R → R
  map_add : ∀ a b : R, toFun (CoreRing.add a b) = CoreRing.add (toFun a) (toFun b)
  map_mul : ∀ a b : R,
    toFun (CoreRing.mul a b) =
      CoreRing.add (CoreRing.mul (σ.toFun a) (toFun b)) (CoreRing.mul (toFun a) b)

namespace SkewDeriv

variable {R : Type u} [CoreRing R] {σ : InjRingEndo R}

def zero (σ : InjRingEndo R) : SkewDeriv σ where
  toFun := fun _ => CoreRing.zero
  map_add := fun _ _ => (CoreRing.zero_add CoreRing.zero).symm
  map_mul := fun a b => by
    rw [CoreRing.mul_zero, CoreRing.zero_mul, CoreRing.zero_add]

theorem map_zero (δ : SkewDeriv σ) : δ.toFun CoreRing.zero = CoreRing.zero := by
  have h := δ.map_add CoreRing.zero CoreRing.zero
  rw [CoreRing.zero_add] at h
  have h2 : CoreRing.add (δ.toFun CoreRing.zero) CoreRing.zero =
            CoreRing.add (δ.toFun CoreRing.zero) (δ.toFun CoreRing.zero) := by
    rw [CoreRing.add_zero]; exact h
  exact (CoreRing.add_left_cancel h2).symm

theorem map_one (δ : SkewDeriv σ) : δ.toFun CoreRing.one = CoreRing.zero := by
  have h := δ.map_mul CoreRing.one CoreRing.one
  rw [CoreRing.one_mul, σ.map_one, CoreRing.one_mul, CoreRing.mul_one] at h
  have h2 : CoreRing.add (δ.toFun CoreRing.one) CoreRing.zero =
            CoreRing.add (δ.toFun CoreRing.one) (δ.toFun CoreRing.one) := by
    rw [CoreRing.add_zero]; exact h
  exact (CoreRing.add_left_cancel h2).symm

theorem map_neg (δ : SkewDeriv σ) (a : R) :
    δ.toFun (CoreRing.neg a) = CoreRing.neg (δ.toFun a) := by
  symm
  apply CoreRing.neg_eq_of_add_eq_zero
  rw [← δ.map_add, CoreRing.add_right_neg, δ.map_zero]

theorem map_sub (δ : SkewDeriv σ) (a b : R) :
    δ.toFun (CoreRing.sub a b) = CoreRing.sub (δ.toFun a) (δ.toFun b) := by
  unfold CoreRing.sub
  rw [δ.map_add, δ.map_neg]

end SkewDeriv

/-- A left `R`-module equipped with an additive skew operator `T` satisfying
    `T(a • m) = σ(a) • T(m) + δ(a) • m`. -/
structure SkewModule {R : Type u} [CoreRing R]
    (σ : InjRingEndo R) (δ : SkewDeriv σ) (M : Type v) where
  mzero : M
  madd : M → M → M
  smul : R → M → M
  top : M → M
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
  top_zero : top mzero = mzero
  top_add : ∀ x y : M, top (madd x y) = madd (top x) (top y)
  top_smul : ∀ (a : R) (x : M),
    top (smul a x) = madd (smul (σ.toFun a) (top x)) (smul (δ.toFun a) x)

/-- Every ring `R` with `(σ, δ)` is canonically a `SkewModule` over itself via `T(x) = δ(x)`?
    Wait: `δ(a · x) = σ(a) · δ(x) + δ(a) · x` — YES!
    And when `δ = 0`, `T(x) = σ(x)` also satisfies `σ(a · x) = σ(a) · σ(x) + 0 · x`! -/
def SkewModule.selfDeriv {R : Type u} [CoreRing R]
    (σ : InjRingEndo R) (δ : SkewDeriv σ) : SkewModule σ δ R where
  mzero := CoreRing.zero
  madd := CoreRing.add
  smul := CoreRing.mul
  top := δ.toFun
  madd_assoc := CoreRing.add_assoc
  mzero_add := CoreRing.zero_add
  madd_zero := CoreRing.add_zero
  madd_comm := CoreRing.add_comm
  smul_zero := CoreRing.mul_zero
  zero_smul := CoreRing.zero_mul
  one_smul := CoreRing.one_mul
  smul_add := CoreRing.left_distrib
  add_smul := CoreRing.right_distrib
  mul_smul := CoreRing.mul_assoc
  top_zero := δ.map_zero
  top_add := δ.map_add
  top_smul := δ.map_mul

def SkewModule.selfEndo {R : Type u} [CoreRing R]
    (σ : InjRingEndo R) : SkewModule σ (SkewDeriv.zero σ) R where
  mzero := CoreRing.zero
  madd := CoreRing.add
  smul := CoreRing.mul
  top := σ.toFun
  madd_assoc := CoreRing.add_assoc
  mzero_add := CoreRing.zero_add
  madd_zero := CoreRing.add_zero
  madd_comm := CoreRing.add_comm
  smul_zero := CoreRing.mul_zero
  zero_smul := CoreRing.zero_mul
  one_smul := CoreRing.one_mul
  smul_add := CoreRing.left_distrib
  add_smul := CoreRing.right_distrib
  mul_smul := CoreRing.mul_assoc
  top_zero := σ.map_zero
  top_add := σ.map_add
  top_smul := fun a x => by
    show σ.toFun (CoreRing.mul a x) = CoreRing.add (CoreRing.mul (σ.toFun a) (σ.toFun x)) (CoreRing.mul CoreRing.zero x)
    rw [CoreRing.zero_mul, CoreRing.add_zero, σ.map_mul]

end CoreConcrete
