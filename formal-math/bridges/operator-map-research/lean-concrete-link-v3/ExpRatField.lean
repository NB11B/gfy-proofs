import RatFunc
import MultiGenOre
import CoupledInstances

/-!
# Concrete Exponential Coefficient Field Q(c)(x)(E) with Additive Shift S_h (Pure Core Lean 4.34.1)

Constructs the concrete differential-difference field `K = Q(c)(x)(E)` as a 3-stage
tower of `RatFunc` fields:
  - `ConstField := RatFunc Q`      = `Q(c)`, where `c = RatFunc.var` models the
    transcendental constant `e^{rh}` (for nonzero rational `r, h`, `e^{rh}` is
    transcendental over `Q` by Lindemann–Weierstrass, so `Q(e^{rh}) ≅ Q(c)` as a field).
  - `BaseXField := RatFunc ConstField` = `Q(c)(x)`, with `D(x) = 1` and additive
    shift `τ_h : x ↦ x + h` (`D ∘ τ_h = τ_h ∘ D`, twist `u = 1`).
  - `ExpField   := RatFunc BaseXField` = `Q(c)(x)(E)`, where `E = RatFunc.var` models
    `e^{rx}` (transcendental over `Q(c)(x)`), with:
      * derivation `D`: `D(c) = 0`, `D(x) = 1`, `D(E) = r · E`,
      * additive shift `S_h`: `S_h(c) = c`, `S_h(x) = x + h`, `S_h(E) = c · E`,
      * exact commutation `D ∘ S_h = 1 · S_h ∘ D`.

Instantiates `CoreDDFieldCtx ExpField 1`, `MultiOre` (giving a concrete `LeftOreAlgebra`
for `Q(c)(x, E)⟨D, S_h⟩`), a concrete `CoreDDModuleCtx` / `OreAction` on `ExpField`,
and proves all-words homogeneous pushforward theorems for two genuinely coupled
additive-shift seeds with both `D` and `S_1`:
  1. `L_fermi = (1 + c E) S_1 + (1 + E) D - 1`, annihilating `1/(1 + E) ≠ 0`, with `L_fermi(1) ≠ 0`.
  2. `L_xexp  = (x + 1) S_1 + c x D - c (2x - 1)`, annihilating `E/x ≠ 0`, with `L_xexp(1) ≠ 0`.

Zero Mathlib, zero Std/Batteries, zero `Classical.choice`, zero `sorry`.
-/

namespace CoreConcrete

-- ============================================================================
-- Section 1: Generic Poly K helpers (polyOfList, poly_decomp)
-- ============================================================================

section GenericPolyHelpers

variable {K : Type u} [CoreField K]

private instance : Std.Associative (CoreRing.add (R := Poly K)) where
  assoc := CoreRing.add_assoc

private instance : Std.Commutative (CoreRing.add (R := Poly K)) where
  comm := CoreRing.add_comm

private instance : Std.Associative (CoreRing.mul (R := Poly K)) where
  assoc := CoreRing.mul_assoc

private instance : Std.Commutative (CoreRing.mul (R := Poly K)) where
  comm := Poly.mul_comm

/-- Convert any raw coefficient list into a `Poly K` via Horner form `a + X · p`. -/
def polyOfList : List K → Poly K
  | [] => SkewPoly.zero
  | a :: ps => CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps))

theorem smul_cons_ne {c : K} (hc : c ≠ CoreRing.zero) (a : K) (ps : List K) :
    SkewList.smul c (a :: ps) = CoreRing.mul c a :: SkewList.smul c ps := by
  unfold SkewList.smul
  simp [hc]

theorem polyOfList_scons (a : K) (ps : List K) :
    polyOfList (SkewList.scons a ps) =
      CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha
      have hconst0 : (SkewPoly.const (CoreRing.zero : K) : Poly K) = SkewPoly.zero := by
        apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, SkewPoly.zero]
      simp only [↓reduceIte, polyOfList, hconst0]
      change CoreRing.zero = CoreRing.add CoreRing.zero (CoreRing.mul SkewPoly.X CoreRing.zero)
      rw [CoreRing.mul_zero, CoreRing.add_zero]
    else
      simp only [ha, ↓reduceIte, polyOfList]
  | cons _ _ => rfl

theorem polyOfList_eq_self (p : Poly K) : polyOfList p.coeffs = p := by
  cases p with
  | mk coeffs norm =>
    induction coeffs with
    | nil => rfl
    | cons a ps ih =>
      have hps := SkewList.normalized_tail norm
      have hih : polyOfList ps = ⟨ps, hps⟩ := ih hps
      show CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps)) = ⟨a :: ps, norm⟩
      rw [hih]
      apply SkewPoly.ext
      show SkewList.add (SkewList.const a)
             (SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) [CoreRing.zero, CoreRing.one] ps) =
           a :: ps
      have hXmul : SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) [CoreRing.zero, CoreRing.one] ps =
                   SkewList.scons CoreRing.zero ps := by
        show SkewList.add (SkewList.smul CoreRing.zero ps)
               (SkewList.add (SkewList.smul CoreRing.one (SkewList.mulT (InjRingEndo.id K) (SkewDeriv.zero _) ps)) []) =
             SkewList.scons CoreRing.zero ps
        rw [SkewList.smul_zero_coeff, SkewList.add_nil_left, SkewList.add_nil_right,
            SkewList.smul_one, Poly.mulT_eq_scons_zero hps]
      rw [hXmul]
      have hscons_a : SkewList.const a = SkewList.scons a [] := by
        unfold SkewList.const SkewList.scons
        if ha : a = CoreRing.zero then simp [ha] else simp [ha]
      rw [hscons_a, SkewList.add_scons_scons, CoreRing.add_zero, SkewList.add_nil_left]
      exact SkewList.scons_eq_cons_of_norm norm

theorem poly_const_add (a b : K) :
    CoreRing.add (SkewPoly.const a : Poly K) (SkewPoly.const b) = SkewPoly.const (CoreRing.add a b) := by
  apply SkewPoly.ext
  show SkewList.add (SkewList.const a) (SkewList.const b) = SkewList.const (CoreRing.add a b)
  unfold SkewList.const
  if ha : a = CoreRing.zero then
    subst ha; rw [CoreRing.zero_add]; simp [SkewList.add]
  else if hb : b = CoreRing.zero then
    subst hb; rw [CoreRing.add_zero]; simp [ha, SkewList.add_nil_right]
  else
    simp only [ha, hb, ↓reduceIte, SkewList.add]
    unfold SkewList.scons
    if hab : CoreRing.add a b = CoreRing.zero then simp [hab] else simp [hab]

theorem poly_const_mul (a b : K) :
    CoreRing.mul (SkewPoly.const a : Poly K) (SkewPoly.const b) = SkewPoly.const (CoreRing.mul a b) := by
  apply SkewPoly.ext
  show SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) (SkewList.const a) (SkewList.const b) =
       SkewList.const (CoreRing.mul a b)
  unfold SkewList.const
  if ha : a = CoreRing.zero then
    subst ha; rw [CoreRing.zero_mul]; simp [SkewList.mul]
  else if hb : b = CoreRing.zero then
    subst hb; rw [CoreRing.mul_zero]; simp [ha, SkewList.mul, SkewList.smul_nil, SkewList.add]
  else
    have hab : CoreRing.mul a b ≠ CoreRing.zero := CoreDivRing.mul_ne_zero ha hb
    simp [ha, hb, hab, SkewList.mul, SkewList.smul, SkewList.add_nil_right]

theorem poly_const_zero : (SkewPoly.const (CoreRing.zero : K) : Poly K) = SkewPoly.zero := by
  apply SkewPoly.ext; simp [SkewPoly.const, SkewList.const, SkewPoly.zero]

theorem poly_const_one : (SkewPoly.const (CoreRing.one : K) : Poly K) = SkewPoly.one := by
  apply SkewPoly.ext
  have h1 : (CoreRing.one : K) ≠ CoreRing.zero := CoreDivRing.zero_ne_one.symm
  simp [SkewPoly.const, SkewPoly.one, SkewList.const, h1]

theorem poly_deriv_const (a : K) : Poly.deriv (SkewPoly.const a : Poly K) = SkewPoly.zero := by
  apply SkewPoly.ext
  show Poly.derivList (SkewList.const a) = []
  unfold SkewList.const
  if ha : a = CoreRing.zero then simp [ha, Poly.derivList]
  else simp [ha, Poly.derivList, SkewList.scons, SkewList.add]

theorem poly_deriv_X : Poly.deriv (SkewPoly.X : Poly K) = SkewPoly.one := by
  apply SkewPoly.ext
  show Poly.derivList [CoreRing.zero, CoreRing.one] = [CoreRing.one]
  simp [Poly.derivList, SkewList.scons, SkewList.add]

end GenericPolyHelpers

-- ============================================================================
-- Section 2: Generic Quotient-Rule Lifting of Any Derivation on Poly K to RatFunc K
-- ============================================================================

namespace RatFunc

section LiftDeriv

variable {K : Type u} [CoreField K]

private instance : Std.Associative (CoreRing.add (R := Poly K)) where
  assoc := CoreRing.add_assoc

private instance : Std.Commutative (CoreRing.add (R := Poly K)) where
  comm := CoreRing.add_comm

private instance : Std.Associative (CoreRing.mul (R := Poly K)) where
  assoc := CoreRing.mul_assoc

private instance : Std.Commutative (CoreRing.mul (R := Poly K)) where
  comm := Poly.mul_comm

private theorem sub_eq_sub_of_add_eq_add_gen {R : Type u} [CoreRing R] {x y z w : R}
    (h : CoreRing.add x w = CoreRing.add z y) : CoreRing.sub x y = CoreRing.sub z w := by
  apply CoreRing.eq_of_sub_eq_zero
  unfold CoreRing.sub
  rw [CoreRing.neg_add, CoreRing.neg_neg]
  have h1 : CoreRing.add (CoreRing.add x (CoreRing.neg y)) (CoreRing.add (CoreRing.neg z) w) =
            CoreRing.add (CoreRing.add x w) (CoreRing.neg (CoreRing.add z y)) := by
    rw [CoreRing.neg_add, CoreRing.add_comm (CoreRing.neg z) w,
        CoreRing.add_assoc, ← CoreRing.add_assoc (CoreRing.neg y) w,
        CoreRing.add_comm (CoreRing.neg y) w,
        CoreRing.add_assoc w (CoreRing.neg y), ← CoreRing.add_assoc,
        CoreRing.add_comm (CoreRing.neg y) (CoreRing.neg z)]
  rw [h1, h, CoreRing.add_right_neg]

private def liftDerivPair (d : SkewDeriv (InjRingEndo.id (Poly K))) (a : FracPair K) : FracPair K :=
  ⟨CoreRing.sub (SkewPoly.mul (d.toFun a.num) a.den) (SkewPoly.mul a.num (d.toFun a.den)),
   SkewPoly.mul a.den a.den,
   SkewPoly.mul_ne_zero a.den_ne a.den_ne⟩

private theorem liftDerivPair_wd (d : SkewDeriv (InjRingEndo.id (Poly K)))
    {a b : FracPair K} (hab : FracRel a b) :
    FracRel (liftDerivPair d a) (liftDerivPair d b) := by
  have hd : CoreRing.add (CoreRing.mul a.num (d.toFun b.den)) (CoreRing.mul (d.toFun a.num) b.den) =
            CoreRing.add (CoreRing.mul b.num (d.toFun a.den)) (CoreRing.mul (d.toFun b.num) a.den) := by
    have h : d.toFun (CoreRing.mul a.num b.den) = d.toFun (CoreRing.mul b.num a.den) := congrArg d.toFun hab
    rw [d.map_mul, d.map_mul] at h; dsimp only [InjRingEndo.id] at h
    exact h
  have hab' : CoreRing.mul a.num b.den = CoreRing.mul b.num a.den := hab
  show CoreRing.mul (CoreRing.sub (CoreRing.mul (d.toFun a.num) a.den) (CoreRing.mul a.num (d.toFun a.den)))
                    (CoreRing.mul b.den b.den) =
       CoreRing.mul (CoreRing.sub (CoreRing.mul (d.toFun b.num) b.den) (CoreRing.mul b.num (d.toFun b.den)))
                    (CoreRing.mul a.den a.den)
  rw [CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
  apply sub_eq_sub_of_add_eq_add_gen
  have h1 : CoreRing.mul (CoreRing.mul (d.toFun a.num) a.den) (CoreRing.mul b.den b.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul (d.toFun a.num) b.den) := by ac_rfl
  have h2 : CoreRing.mul (CoreRing.mul b.num (d.toFun b.den)) (CoreRing.mul a.den a.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.num (d.toFun b.den)) := by
    calc CoreRing.mul (CoreRing.mul b.num (d.toFun b.den)) (CoreRing.mul a.den a.den)
        = CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul a.den (d.toFun b.den)) := by ac_rfl
    _ = CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul a.den (d.toFun b.den)) := by rw [← hab']
    _ = CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.num (d.toFun b.den)) := by ac_rfl
  have h3 : CoreRing.mul (CoreRing.mul (d.toFun b.num) b.den) (CoreRing.mul a.den a.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul (d.toFun b.num) a.den) := by ac_rfl
  have h4 : CoreRing.mul (CoreRing.mul a.num (d.toFun a.den)) (CoreRing.mul b.den b.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul b.num (d.toFun a.den)) := by
    calc CoreRing.mul (CoreRing.mul a.num (d.toFun a.den)) (CoreRing.mul b.den b.den)
        = CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul b.den (d.toFun a.den)) := by ac_rfl
    _ = CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul b.den (d.toFun a.den)) := by rw [hab']
    _ = CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul b.num (d.toFun a.den)) := by ac_rfl
  rw [h1, h2, h3, h4, ← CoreRing.left_distrib, ← CoreRing.left_distrib]
  congr 1
  rw [CoreRing.add_comm (CoreRing.mul (d.toFun a.num) b.den),
      CoreRing.add_comm (CoreRing.mul (d.toFun b.num) a.den)]
  exact hd

private def liftDerivFun (d : SkewDeriv (InjRingEndo.id (Poly K))) : RatFunc K → RatFunc K :=
  Quot.lift (fun a => Quot.mk FracRel (liftDerivPair d a))
    (fun _ _ hab => Quot.sound (liftDerivPair_wd d hab))

private theorem liftDerivFun_add (d : SkewDeriv (InjRingEndo.id (Poly K))) (x y : RatFunc K) :
    liftDerivFun d (add x y) = add (liftDerivFun d x) (liftDerivFun d y) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub
             (CoreRing.mul (d.toFun (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den)))
                           (CoreRing.mul a.den b.den))
             (CoreRing.mul (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den))
                           (d.toFun (CoreRing.mul a.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den a.den) (CoreRing.mul b.den b.den)) =
         CoreRing.mul
           (CoreRing.add
             (CoreRing.mul (CoreRing.sub (CoreRing.mul (d.toFun a.num) a.den) (CoreRing.mul a.num (d.toFun a.den)))
                           (CoreRing.mul b.den b.den))
             (CoreRing.mul (CoreRing.sub (CoreRing.mul (d.toFun b.num) b.den) (CoreRing.mul b.num (d.toFun b.den)))
                           (CoreRing.mul a.den a.den)))
           (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den))
    have hden : CoreRing.mul (CoreRing.mul a.den a.den) (CoreRing.mul b.den b.den) =
                CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den) := by ac_rfl
    rw [hden]
    congr 1
    rw [d.map_add, d.map_mul, d.map_mul, d.map_mul]; dsimp only [InjRingEndo.id]
    rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.left_distrib, CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
    have hsub_add : ∀ x1 y1 x2 y2 : Poly K,
        CoreRing.add (CoreRing.sub x1 y1) (CoreRing.sub x2 y2) =
          CoreRing.sub (CoreRing.add x1 x2) (CoreRing.add y1 y2) := by
      intro x1 y1 x2 y2
      unfold CoreRing.sub; rw [CoreRing.neg_add]; ac_rfl
    rw [hsub_add]
    apply sub_eq_sub_of_add_eq_add_gen
    have t1 : CoreRing.mul (CoreRing.mul a.num (d.toFun b.den)) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul a.den (d.toFun b.den)) := by ac_rfl
    have t2 : CoreRing.mul (CoreRing.mul (d.toFun a.num) b.den) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul (d.toFun a.num) a.den) (CoreRing.mul b.den b.den) := by ac_rfl
    have t3 : CoreRing.mul (CoreRing.mul b.num (d.toFun a.den)) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul (d.toFun a.den) b.den) := by ac_rfl
    have t4 : CoreRing.mul (CoreRing.mul (d.toFun b.num) a.den) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul (d.toFun b.num) b.den) (CoreRing.mul a.den a.den) := by ac_rfl
    have t5 : CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul (d.toFun a.den) b.den) =
              CoreRing.mul (CoreRing.mul a.num (d.toFun a.den)) (CoreRing.mul b.den b.den) := by ac_rfl
    have t6 : CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul a.den (d.toFun b.den)) =
              CoreRing.mul (CoreRing.mul b.num (d.toFun b.den)) (CoreRing.mul a.den a.den) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
    ac_rfl)

private theorem liftDerivFun_mul (d : SkewDeriv (InjRingEndo.id (Poly K))) (x y : RatFunc K) :
    liftDerivFun d (mul x y) = add (mul x (liftDerivFun d y)) (mul (liftDerivFun d x) y) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub
             (CoreRing.mul (d.toFun (CoreRing.mul a.num b.num)) (CoreRing.mul a.den b.den))
             (CoreRing.mul (CoreRing.mul a.num b.num) (d.toFun (CoreRing.mul a.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den (CoreRing.mul b.den b.den))
                         (CoreRing.mul (CoreRing.mul a.den a.den) b.den)) =
         CoreRing.mul
           (CoreRing.add
             (CoreRing.mul (CoreRing.mul a.num (CoreRing.sub (CoreRing.mul (d.toFun b.num) b.den) (CoreRing.mul b.num (d.toFun b.den))))
                           (CoreRing.mul (CoreRing.mul a.den a.den) b.den))
             (CoreRing.mul (CoreRing.mul (CoreRing.sub (CoreRing.mul (d.toFun a.num) a.den) (CoreRing.mul a.num (d.toFun a.den))) b.num)
                           (CoreRing.mul a.den (CoreRing.mul b.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den))
    have hden : CoreRing.mul (CoreRing.mul a.den (CoreRing.mul b.den b.den))
                             (CoreRing.mul (CoreRing.mul a.den a.den) b.den) =
                CoreRing.mul (CoreRing.mul a.den b.den)
                             (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den)) := by ac_rfl
    rw [hden, ← CoreRing.mul_assoc]
    congr 1
    rw [d.map_mul, d.map_mul]; dsimp only [InjRingEndo.id]
    rw [CoreRing.right_distrib_sub, CoreRing.right_distrib, CoreRing.left_distrib,
        CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.left_distrib_sub, CoreRing.right_distrib_sub,
        CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
    have hsub_add : ∀ x1 y1 x2 y2 : Poly K,
        CoreRing.add (CoreRing.sub x1 y1) (CoreRing.sub x2 y2) =
          CoreRing.sub (CoreRing.add x1 x2) (CoreRing.add y1 y2) := by
      intro x1 y1 x2 y2
      unfold CoreRing.sub; rw [CoreRing.neg_add]; ac_rfl
    rw [hsub_add]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1 <;> ac_rfl)

/-- Lift any derivation `d` on `Poly K` to `RatFunc K` via the quotient rule. -/
def liftDeriv (d : SkewDeriv (InjRingEndo.id (Poly K))) : SkewDeriv (InjRingEndo.id (RatFunc K)) where
  toFun := liftDerivFun d
  map_add := liftDerivFun_add d
  map_mul := liftDerivFun_mul d

/-- If `d (φ p) = u · φ (d p)` on `Poly K`, then `liftDeriv d (liftEndo φ x) = ofPoly u · liftEndo φ (liftDeriv d x)` on `RatFunc K`. -/
theorem liftDeriv_liftEndo (d : SkewDeriv (InjRingEndo.id (Poly K)))
    (φ : InjRingEndo (Poly K)) (u : Poly K)
    (hcomm : ∀ p : Poly K, d.toFun (φ.toFun p) = CoreRing.mul u (φ.toFun (d.toFun p)))
    (x : RatFunc K) :
    (liftDeriv d).toFun ((liftEndo φ).toFun x) =
      CoreRing.mul (ofPoly u) ((liftEndo φ).toFun ((liftDeriv d).toFun x)) :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub (CoreRing.mul (d.toFun (φ.toFun a.num)) (φ.toFun a.den))
                         (CoreRing.mul (φ.toFun a.num) (d.toFun (φ.toFun a.den))))
           (CoreRing.mul SkewPoly.one (φ.toFun (CoreRing.mul a.den a.den))) =
         CoreRing.mul
           (CoreRing.mul u (φ.toFun (CoreRing.sub (CoreRing.mul (d.toFun a.num) a.den)
                                                  (CoreRing.mul a.num (d.toFun a.den)))))
           (CoreRing.mul (φ.toFun a.den) (φ.toFun a.den))
    change CoreRing.mul
             (CoreRing.sub (CoreRing.mul (d.toFun (φ.toFun a.num)) (φ.toFun a.den))
                           (CoreRing.mul (φ.toFun a.num) (d.toFun (φ.toFun a.den))))
             (CoreRing.mul CoreRing.one (φ.toFun (CoreRing.mul a.den a.den))) =
           CoreRing.mul
             (CoreRing.mul u (φ.toFun (CoreRing.sub (CoreRing.mul (d.toFun a.num) a.den)
                                                    (CoreRing.mul a.num (d.toFun a.den)))))
             (CoreRing.mul (φ.toFun a.den) (φ.toFun a.den))
    rw [hcomm a.num, hcomm a.den, φ.map_mul, φ.map_sub, φ.map_mul, φ.map_mul,
        CoreRing.one_mul, CoreRing.left_distrib_sub]
    congr 1
    ac_rfl)

end LiftDeriv

end RatFunc

-- ============================================================================
-- Section 3: Additive Shift Endomorphism x ↦ x + h on Poly K and RatFunc K
-- ============================================================================

section AdditiveShift

variable {K : Type u} [CoreField K]

private instance : Std.Associative (CoreRing.add (R := Poly K)) where
  assoc := CoreRing.add_assoc

private instance : Std.Commutative (CoreRing.add (R := Poly K)) where
  comm := CoreRing.add_comm

private instance : Std.Associative (CoreRing.mul (R := Poly K)) where
  assoc := CoreRing.mul_assoc

private instance : Std.Commutative (CoreRing.mul (R := Poly K)) where
  comm := Poly.mul_comm

/-- The linear polynomial `X + h ∈ Poly K`. -/
def xPlusH (h : K) : Poly K :=
  CoreRing.add SkewPoly.X (SkewPoly.const h)

/-- Horner-form additive shift `p(X) ↦ p(X + h)` on coefficient lists. -/
def substShiftAux (h : K) : List K → Poly K
  | [] => SkewPoly.zero
  | a :: ps => CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps))

theorem substShiftAux_scons (h a : K) (ps : List K) :
    substShiftAux h (SkewList.scons a ps) =
      CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha
      simp only [↓reduceIte, substShiftAux, poly_const_zero]
      change CoreRing.zero = CoreRing.add CoreRing.zero (CoreRing.mul (xPlusH h) CoreRing.zero)
      rw [CoreRing.mul_zero, CoreRing.add_zero]
    else
      simp only [ha, ↓reduceIte, substShiftAux]
  | cons _ _ => rfl

theorem substShiftAux_add (h : K) (p q : List K) :
    substShiftAux h (SkewList.add p q) = CoreRing.add (substShiftAux h p) (substShiftAux h q) := by
  induction p generalizing q with
  | nil =>
    show substShiftAux h q = CoreRing.add CoreRing.zero (substShiftAux h q)
    rw [CoreRing.zero_add]
  | cons a ps ih =>
    cases q with
    | nil =>
      simp only [SkewList.add_nil_right, substShiftAux]
      show _ = CoreRing.add _ CoreRing.zero
      rw [CoreRing.add_zero]
    | cons b qs =>
      show substShiftAux h (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) = _
      rw [substShiftAux_scons, ih qs, ← poly_const_add, CoreRing.left_distrib]
      show CoreRing.add (CoreRing.add (SkewPoly.const a) (SkewPoly.const b))
             (CoreRing.add (CoreRing.mul (xPlusH h) (substShiftAux h ps)) (CoreRing.mul (xPlusH h) (substShiftAux h qs))) =
           CoreRing.add (CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps)))
             (CoreRing.add (SkewPoly.const b) (CoreRing.mul (xPlusH h) (substShiftAux h qs)))
      ac_rfl

theorem substShiftAux_smul (h c : K) (p : List K) :
    substShiftAux h (SkewList.smul c p) = CoreRing.mul (SkewPoly.const c) (substShiftAux h p) := by
  induction p with
  | nil =>
    simp only [SkewList.smul_nil, substShiftAux]
    change CoreRing.zero = CoreRing.mul (SkewPoly.const c) CoreRing.zero
    rw [CoreRing.mul_zero]
  | cons a ps ih =>
    if hc : c = CoreRing.zero then
      subst hc
      rw [SkewList.smul_zero_coeff, poly_const_zero]
      change CoreRing.zero = CoreRing.mul CoreRing.zero _
      rw [CoreRing.zero_mul]
    else
      rw [smul_cons_ne hc]
      show CoreRing.add (SkewPoly.const (CoreRing.mul c a)) (CoreRing.mul (xPlusH h) (substShiftAux h (SkewList.smul c ps))) = _
      rw [ih, ← poly_const_mul]
      show CoreRing.add (CoreRing.mul (SkewPoly.const c) (SkewPoly.const a))
             (CoreRing.mul (xPlusH h) (CoreRing.mul (SkewPoly.const c) (substShiftAux h ps))) =
           CoreRing.mul (SkewPoly.const c)
             (CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps)))
      rw [CoreRing.left_distrib]
      congr 1; ac_rfl

theorem substShiftAux_mul (h : K) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    substShiftAux h (SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) p q) =
      CoreRing.mul (substShiftAux h p) (substShiftAux h q) := by
  induction p generalizing q with
  | nil =>
    show CoreRing.zero = CoreRing.mul CoreRing.zero (substShiftAux h q)
    rw [CoreRing.zero_mul]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have h1 : SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) (a :: ps) q =
        SkewList.add (SkewList.smul a q)
          (SkewList.scons CoreRing.zero (SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) ps q)) := by
      show SkewList.add (SkewList.smul a q)
             (SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) ps (SkewList.mulT (InjRingEndo.id K) (SkewDeriv.zero _) q)) = _
      rw [Poly.mulT_eq_scons_zero hq, Poly.mul_scons_zero_right hps hq]
    rw [h1, substShiftAux_add, substShiftAux_smul, substShiftAux_scons, poly_const_zero, ih hps hq]
    show CoreRing.add (CoreRing.mul (SkewPoly.const a) (substShiftAux h q))
           (CoreRing.add CoreRing.zero (CoreRing.mul (xPlusH h) (CoreRing.mul (substShiftAux h ps) (substShiftAux h q)))) =
         CoreRing.mul (CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps))) (substShiftAux h q)
    rw [CoreRing.zero_add, CoreRing.right_distrib, CoreRing.mul_assoc]

/-- Additive shift `p(X) ↦ p(X + h)` on `Poly K`. -/
def Poly.substShift (h : K) (p : Poly K) : Poly K :=
  substShiftAux h p.coeffs

theorem Poly.substShift_zero (h : K) : Poly.substShift h SkewPoly.zero = SkewPoly.zero := rfl

theorem Poly.substShift_const (h a : K) : Poly.substShift h (SkewPoly.const a) = SkewPoly.const a := by
  unfold Poly.substShift
  change substShiftAux h (SkewList.const a) = SkewPoly.const a
  unfold SkewList.const
  if ha : a = CoreRing.zero then
    subst ha; simp [substShiftAux, poly_const_zero]
  else
    simp only [ha, ↓reduceIte, substShiftAux]
    change CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) CoreRing.zero) = SkewPoly.const a
    rw [CoreRing.mul_zero, CoreRing.add_zero]

theorem Poly.substShift_one (h : K) : Poly.substShift h SkewPoly.one = SkewPoly.one := by
  rw [← poly_const_one, Poly.substShift_const]

theorem Poly.substShift_X (h : K) : Poly.substShift h SkewPoly.X = xPlusH h := by
  unfold Poly.substShift
  change substShiftAux h [CoreRing.zero, CoreRing.one] = xPlusH h
  simp only [substShiftAux, poly_const_zero, poly_const_one]
  change CoreRing.add CoreRing.zero (CoreRing.mul (xPlusH h) (CoreRing.add CoreRing.one (CoreRing.mul (xPlusH h) CoreRing.zero))) = xPlusH h
  rw [CoreRing.mul_zero, CoreRing.add_zero, CoreRing.mul_one, CoreRing.zero_add]

theorem Poly.substShift_add (h : K) (p q : Poly K) :
    Poly.substShift h (CoreRing.add p q) = CoreRing.add (Poly.substShift h p) (Poly.substShift h q) :=
  substShiftAux_add h p.coeffs q.coeffs

theorem Poly.substShift_mul (h : K) (p q : Poly K) :
    Poly.substShift h (CoreRing.mul p q) = CoreRing.mul (Poly.substShift h p) (Poly.substShift h q) :=
  substShiftAux_mul h p.norm q.norm

theorem Poly.substShift_zero_shift (p : Poly K) : Poly.substShift CoreRing.zero p = p := by
  have hx0 : xPlusH (CoreRing.zero : K) = SkewPoly.X := by
    unfold xPlusH; rw [poly_const_zero]; exact CoreRing.add_zero _
  have haux : ∀ l : List K, substShiftAux CoreRing.zero l = polyOfList l := by
    intro l
    induction l with
    | nil => rfl
    | cons a ps ih =>
      show CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH CoreRing.zero) (substShiftAux CoreRing.zero ps)) =
           CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps))
      rw [hx0, ih]
  unfold Poly.substShift
  rw [haux, polyOfList_eq_self]

theorem Poly.substShift_comp (h₁ h₂ : K) (p : Poly K) :
    Poly.substShift h₁ (Poly.substShift h₂ p) = Poly.substShift (CoreRing.add h₁ h₂) p := by
  have hx : Poly.substShift h₁ (xPlusH h₂) = xPlusH (CoreRing.add h₁ h₂) := by
    unfold xPlusH
    rw [Poly.substShift_add, Poly.substShift_X, Poly.substShift_const]
    unfold xPlusH
    rw [CoreRing.add_assoc, poly_const_add]
  have haux : ∀ l : List K, Poly.substShift h₁ (substShiftAux h₂ l) = substShiftAux (CoreRing.add h₁ h₂) l := by
    intro l
    induction l with
    | nil => rfl
    | cons a ps ih =>
      show Poly.substShift h₁ (CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h₂) (substShiftAux h₂ ps))) = _
      rw [Poly.substShift_add, Poly.substShift_const, Poly.substShift_mul, hx, ih]
      rfl
  exact haux p.coeffs

theorem Poly.substShift_injective (h : K) {p q : Poly K}
    (heq : Poly.substShift h p = Poly.substShift h q) : p = q := by
  have h1 := congrArg (Poly.substShift (CoreRing.neg h)) heq
  rw [Poly.substShift_comp, Poly.substShift_comp, CoreRing.add_left_neg,
      Poly.substShift_zero_shift, Poly.substShift_zero_shift] at h1
  exact h1

theorem Poly.substShift_comm (h₁ h₂ : K) (p : Poly K) :
    Poly.substShift h₁ (Poly.substShift h₂ p) = Poly.substShift h₂ (Poly.substShift h₁ p) := by
  rw [Poly.substShift_comp, Poly.substShift_comp, CoreRing.add_comm]

/-- Additive shift `p(X) ↦ p(X + h)` as an `InjRingEndo (Poly K)`. -/
def Poly.substShiftEndo (h : K) : InjRingEndo (Poly K) where
  toFun := Poly.substShift h
  map_zero := Poly.substShift_zero h
  map_one := Poly.substShift_one h
  map_add := Poly.substShift_add h
  map_mul := Poly.substShift_mul h
  injective := fun heq => Poly.substShift_injective h heq

/-- `d/dx (p(x + h)) = (p')(x + h)` on `Poly K` (twist `u = 1`). -/
theorem Poly.deriv_substShift (h : K) (p : Poly K) :
    Poly.deriv (Poly.substShift h p) = Poly.substShift h (Poly.deriv p) := by
  have hdxh : Poly.deriv (xPlusH h) = SkewPoly.one := by
    unfold xPlusH
    rw [Poly.deriv_add, poly_deriv_X, poly_deriv_const]
    exact CoreRing.add_zero _
  have haux : ∀ l : List K,
      Poly.deriv (substShiftAux h l) = Poly.substShift h (Poly.deriv (polyOfList l)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a ps ih =>
      show Poly.deriv (CoreRing.add (SkewPoly.const a) (CoreRing.mul (xPlusH h) (substShiftAux h ps))) =
           Poly.substShift h (Poly.deriv (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps))))
      rw [Poly.deriv_add, poly_deriv_const,
          Poly.deriv_add, poly_deriv_const]
      change CoreRing.add CoreRing.zero (Poly.deriv (CoreRing.mul (xPlusH h) (substShiftAux h ps))) =
             Poly.substShift h (CoreRing.add CoreRing.zero (Poly.deriv (CoreRing.mul SkewPoly.X (polyOfList ps))))
      rw [CoreRing.zero_add, CoreRing.zero_add,
          Poly.deriv_mul, hdxh, Poly.deriv_mul, poly_deriv_X]
      change CoreRing.add (CoreRing.mul (xPlusH h) (Poly.deriv (substShiftAux h ps))) (CoreRing.mul CoreRing.one (substShiftAux h ps)) =
             Poly.substShift h (CoreRing.add (CoreRing.mul SkewPoly.X (Poly.deriv (polyOfList ps))) (CoreRing.mul CoreRing.one (polyOfList ps)))
      rw [CoreRing.one_mul, CoreRing.one_mul,
          Poly.substShift_add, Poly.substShift_mul, Poly.substShift_X, ← ih]
      congr 1
      have hss : Poly.substShift h (polyOfList ps) = substShiftAux h ps := by
        have hcomp : ∀ r : List K, Poly.substShift h (polyOfList r) = substShiftAux h r := by
          intro r
          induction r with
          | nil => rfl
          | cons b rs ihr =>
            show Poly.substShift h (CoreRing.add (SkewPoly.const b) (CoreRing.mul SkewPoly.X (polyOfList rs))) = _
            rw [Poly.substShift_add, Poly.substShift_const, Poly.substShift_mul, Poly.substShift_X, ihr]
            rfl
        exact hcomp ps
      rw [hss]
  calc Poly.deriv (Poly.substShift h p)
      = Poly.deriv (substShiftAux h p.coeffs) := rfl
  _ = Poly.substShift h (Poly.deriv (polyOfList p.coeffs)) := haux p.coeffs
  _ = Poly.substShift h (Poly.deriv p) := by rw [polyOfList_eq_self]

/-- Additive shift `x ↦ x + h` lifted to `RatFunc K`. -/
def RatFunc.substShift (h : K) : InjRingEndo (RatFunc K) :=
  RatFunc.liftEndo (Poly.substShiftEndo h)

theorem RatFunc.deriv_substShift (h : K) (x : RatFunc K) :
    RatFunc.deriv.toFun ((RatFunc.substShift h).toFun x) =
      (RatFunc.substShift h).toFun (RatFunc.deriv.toFun x) := by
  have h1 := RatFunc.deriv_liftEndo (Poly.substShiftEndo h) SkewPoly.one (fun p => by
    show Poly.deriv (Poly.substShift h p) = CoreRing.mul CoreRing.one (Poly.substShift h (Poly.deriv p))
    rw [CoreRing.one_mul]
    exact Poly.deriv_substShift h p) x
  have hone : (RatFunc.ofPoly (SkewPoly.one : Poly K) : RatFunc K) = CoreRing.one := rfl
  rw [hone, CoreRing.one_mul] at h1
  exact h1

theorem RatFunc.substShift_comm (h₁ h₂ : K) (x : RatFunc K) :
    (RatFunc.substShift h₁).toFun ((RatFunc.substShift h₂).toFun x) =
    (RatFunc.substShift h₂).toFun ((RatFunc.substShift h₁).toFun x) :=
  RatFunc.liftEndo_comm (Poly.substShiftEndo h₁) (Poly.substShiftEndo h₂)
    (fun p => Poly.substShift_comm h₁ h₂ p) x

theorem RatFunc.substShift_ofConst (h a : K) :
    (RatFunc.substShift h).toFun (RatFunc.ofConst a) = RatFunc.ofConst a := by
  apply RatFunc.mk_eq_iff.mpr
  show SkewPoly.mul (Poly.substShift h (SkewPoly.const a)) SkewPoly.one =
       SkewPoly.mul (SkewPoly.const a) (Poly.substShift h SkewPoly.one)
  rw [Poly.substShift_const, Poly.substShift_one]

theorem RatFunc.deriv_ofConst (a : K) :
    RatFunc.deriv.toFun (RatFunc.ofConst a) = RatFunc.zero := by
  apply RatFunc.mk_eq_iff.mpr
  show SkewPoly.mul
         (CoreRing.sub (SkewPoly.mul (Poly.deriv (SkewPoly.const a)) SkewPoly.one)
                       (SkewPoly.mul (SkewPoly.const a) (Poly.deriv SkewPoly.one)))
         SkewPoly.one =
       SkewPoly.mul SkewPoly.zero (SkewPoly.mul SkewPoly.one SkewPoly.one)
  have hd1 : Poly.deriv (SkewPoly.one : Poly K) = SkewPoly.zero := by
    rw [← poly_const_one]; exact poly_deriv_const CoreRing.one
  rw [poly_deriv_const, hd1]
  change CoreRing.mul (CoreRing.sub (CoreRing.mul CoreRing.zero CoreRing.one)
                                    (CoreRing.mul (SkewPoly.const a) CoreRing.zero)) CoreRing.one =
         CoreRing.mul CoreRing.zero (CoreRing.mul CoreRing.one CoreRing.one)
  rw [CoreRing.zero_mul, CoreRing.mul_zero, CoreRing.sub_self, CoreRing.zero_mul, CoreRing.zero_mul]

end AdditiveShift

-- ============================================================================
-- Section 4: Exponential Polynomial Derivation (D(E) = r·E) and Shift (S(E) = c·E)
-- ============================================================================

section ExpPolyOps

variable {K₁ : Type u} [CoreField K₁]

private instance : Std.Associative (CoreRing.add (R := Poly K₁)) where
  assoc := CoreRing.add_assoc

private instance : Std.Commutative (CoreRing.add (R := Poly K₁)) where
  comm := CoreRing.add_comm

private instance : Std.Associative (CoreRing.mul (R := Poly K₁)) where
  assoc := CoreRing.mul_assoc

private instance : Std.Commutative (CoreRing.mul (R := Poly K₁)) where
  comm := Poly.mul_comm

/-- Derivation `D` on `K₁[E]` extending `δ₁` on `K₁` with `D(E) = r · E`:
    `D(a + E · Q) = δ₁(a) + E · (r · Q + D(Q))`. -/
def expDerivAux (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r : K₁) : List K₁ → Poly K₁
  | [] => SkewPoly.zero
  | a :: ps =>
    CoreRing.add (SkewPoly.const (δ₁.toFun a))
      (CoreRing.mul SkewPoly.X
        (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList ps))
                      (expDerivAux δ₁ r ps)))

theorem expDerivAux_scons (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r a : K₁) (ps : List K₁) :
    expDerivAux δ₁ r (SkewList.scons a ps) =
      CoreRing.add (SkewPoly.const (δ₁.toFun a))
        (CoreRing.mul SkewPoly.X
          (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList ps))
                        (expDerivAux δ₁ r ps))) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha
      simp only [↓reduceIte, expDerivAux, polyOfList, δ₁.map_zero, poly_const_zero]
      change CoreRing.zero =
             CoreRing.add CoreRing.zero
               (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) CoreRing.zero) CoreRing.zero))
      rw [CoreRing.mul_zero, CoreRing.add_zero, CoreRing.mul_zero, CoreRing.add_zero]
    else
      simp only [ha, ↓reduceIte, expDerivAux]
  | cons _ _ => rfl

theorem expDerivAux_add (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r : K₁) (p q : List K₁) :
    expDerivAux δ₁ r (SkewList.add p q) = CoreRing.add (expDerivAux δ₁ r p) (expDerivAux δ₁ r q) := by
  have hpoly_add : ∀ x y : List K₁,
      polyOfList (SkewList.add x y) = CoreRing.add (polyOfList x) (polyOfList y) := by
    intro x
    induction x with
    | nil => intro y; show polyOfList y = CoreRing.add CoreRing.zero (polyOfList y); rw [CoreRing.zero_add]
    | cons a xs ihx =>
      intro y
      cases y with
      | nil =>
        simp only [SkewList.add_nil_right, polyOfList]
        show _ = CoreRing.add _ CoreRing.zero; rw [CoreRing.add_zero]
      | cons b ys =>
        show polyOfList (SkewList.scons (CoreRing.add a b) (SkewList.add xs ys)) = _
        rw [polyOfList_scons, ihx ys, ← poly_const_add, CoreRing.left_distrib]
        show CoreRing.add (CoreRing.add (SkewPoly.const a) (SkewPoly.const b))
               (CoreRing.add (CoreRing.mul SkewPoly.X (polyOfList xs)) (CoreRing.mul SkewPoly.X (polyOfList ys))) =
             CoreRing.add (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList xs)))
               (CoreRing.add (SkewPoly.const b) (CoreRing.mul SkewPoly.X (polyOfList ys)))
        ac_rfl
  induction p generalizing q with
  | nil =>
    show expDerivAux δ₁ r q = CoreRing.add CoreRing.zero (expDerivAux δ₁ r q)
    rw [CoreRing.zero_add]
  | cons a ps ih =>
    cases q with
    | nil =>
      simp only [SkewList.add_nil_right, expDerivAux]
      show _ = CoreRing.add _ CoreRing.zero; rw [CoreRing.add_zero]
    | cons b qs =>
      show expDerivAux δ₁ r (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) = _
      rw [expDerivAux_scons, δ₁.map_add, ← poly_const_add, hpoly_add, ih qs]
      show CoreRing.add (CoreRing.add (SkewPoly.const (δ₁.toFun a)) (SkewPoly.const (δ₁.toFun b)))
             (CoreRing.mul SkewPoly.X
               (CoreRing.add (CoreRing.mul (SkewPoly.const r) (CoreRing.add (polyOfList ps) (polyOfList qs)))
                             (CoreRing.add (expDerivAux δ₁ r ps) (expDerivAux δ₁ r qs)))) =
           CoreRing.add
             (CoreRing.add (SkewPoly.const (δ₁.toFun a))
               (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList ps))
                                                      (expDerivAux δ₁ r ps))))
             (CoreRing.add (SkewPoly.const (δ₁.toFun b))
               (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList qs))
                                                      (expDerivAux δ₁ r qs))))
      rw [CoreRing.left_distrib (SkewPoly.const r),
          CoreRing.left_distrib SkewPoly.X,
          CoreRing.left_distrib SkewPoly.X,
          CoreRing.left_distrib SkewPoly.X,
          CoreRing.left_distrib SkewPoly.X,
          CoreRing.left_distrib SkewPoly.X]
      show CoreRing.add (CoreRing.add (SkewPoly.const (δ₁.toFun a)) (SkewPoly.const (δ₁.toFun b)))
             (CoreRing.add
               (CoreRing.add (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList ps)))
                             (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList qs))))
               (CoreRing.add (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r ps))
                             (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r qs)))) =
           CoreRing.add
             (CoreRing.add (SkewPoly.const (δ₁.toFun a))
               (CoreRing.add (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList ps)))
                             (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r ps))))
             (CoreRing.add (SkewPoly.const (δ₁.toFun b))
               (CoreRing.add (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList qs)))
                             (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r qs))))
      ac_rfl

theorem polyOfList_smul (c : K₁) (p : List K₁) :
    polyOfList (SkewList.smul c p) = CoreRing.mul (SkewPoly.const c) (polyOfList p) := by
  induction p with
  | nil =>
    simp only [SkewList.smul_nil, polyOfList]
    change CoreRing.zero = CoreRing.mul (SkewPoly.const c) CoreRing.zero
    rw [CoreRing.mul_zero]
  | cons a ps ih =>
    if hc : c = CoreRing.zero then
      subst hc
      rw [SkewList.smul_zero_coeff, poly_const_zero]
      change CoreRing.zero = CoreRing.mul CoreRing.zero _
      rw [CoreRing.zero_mul]
    else
      rw [smul_cons_ne hc]
      show CoreRing.add (SkewPoly.const (CoreRing.mul c a)) (CoreRing.mul SkewPoly.X (polyOfList (SkewList.smul c ps))) = _
      rw [ih, ← poly_const_mul]
      show CoreRing.add (CoreRing.mul (SkewPoly.const c) (SkewPoly.const a))
             (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const c) (polyOfList ps))) =
           CoreRing.mul (SkewPoly.const c) (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps)))
      rw [CoreRing.left_distrib]; congr 1; ac_rfl

theorem expDerivAux_smul (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r c : K₁) (p : List K₁) :
    expDerivAux δ₁ r (SkewList.smul c p) =
      CoreRing.add (CoreRing.mul (SkewPoly.const c) (expDerivAux δ₁ r p))
                   (CoreRing.mul (SkewPoly.const (δ₁.toFun c)) (polyOfList p)) := by
  induction p with
  | nil =>
    simp only [SkewList.smul_nil, expDerivAux, polyOfList]
    change CoreRing.zero =
           CoreRing.add (CoreRing.mul (SkewPoly.const c) CoreRing.zero)
                        (CoreRing.mul (SkewPoly.const (δ₁.toFun c)) CoreRing.zero)
    rw [CoreRing.mul_zero, CoreRing.mul_zero, CoreRing.add_zero]
  | cons a ps ih =>
    if hc : c = CoreRing.zero then
      subst hc
      rw [SkewList.smul_zero_coeff, δ₁.map_zero, poly_const_zero]
      change CoreRing.zero = CoreRing.add (CoreRing.mul CoreRing.zero _) (CoreRing.mul CoreRing.zero _)
      rw [CoreRing.zero_mul, CoreRing.zero_mul, CoreRing.add_zero]
    else
      rw [smul_cons_ne hc]
      have hmul : δ₁.toFun (CoreRing.mul c a) =
                  CoreRing.add (CoreRing.mul c (δ₁.toFun a)) (CoreRing.mul (δ₁.toFun c) a) :=
        δ₁.map_mul c a
      show CoreRing.add (SkewPoly.const (δ₁.toFun (CoreRing.mul c a)))
             (CoreRing.mul SkewPoly.X
               (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList (SkewList.smul c ps)))
                             (expDerivAux δ₁ r (SkewList.smul c ps)))) = _
      rw [hmul, ← poly_const_add, ← poly_const_mul, ← poly_const_mul, polyOfList_smul, ih]
      show CoreRing.add
             (CoreRing.add (CoreRing.mul (SkewPoly.const c) (SkewPoly.const (δ₁.toFun a)))
                           (CoreRing.mul (SkewPoly.const (δ₁.toFun c)) (SkewPoly.const a)))
             (CoreRing.mul SkewPoly.X
               (CoreRing.add (CoreRing.mul (SkewPoly.const r) (CoreRing.mul (SkewPoly.const c) (polyOfList ps)))
                             (CoreRing.add (CoreRing.mul (SkewPoly.const c) (expDerivAux δ₁ r ps))
                                           (CoreRing.mul (SkewPoly.const (δ₁.toFun c)) (polyOfList ps))))) =
           CoreRing.add
             (CoreRing.mul (SkewPoly.const c)
               (CoreRing.add (SkewPoly.const (δ₁.toFun a))
                 (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList ps))
                                                        (expDerivAux δ₁ r ps)))))
             (CoreRing.mul (SkewPoly.const (δ₁.toFun c))
               (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps))))
      rw [CoreRing.left_distrib, CoreRing.left_distrib, CoreRing.left_distrib,
          CoreRing.left_distrib, CoreRing.left_distrib, CoreRing.left_distrib]
      have t1 : CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (CoreRing.mul (SkewPoly.const c) (polyOfList ps))) =
                CoreRing.mul (SkewPoly.const c) (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList ps))) := by ac_rfl
      have t2 : CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const c) (expDerivAux δ₁ r ps)) =
                CoreRing.mul (SkewPoly.const c) (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r ps)) := by ac_rfl
      have t3 : CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const (δ₁.toFun c)) (polyOfList ps)) =
                CoreRing.mul (SkewPoly.const (δ₁.toFun c)) (CoreRing.mul SkewPoly.X (polyOfList ps)) := by ac_rfl
      rw [t1, t2, t3]
      ac_rfl

theorem polyOfList_mul {p q : List K₁}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    polyOfList (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q) =
      CoreRing.mul (polyOfList p) (polyOfList q) := by
  have hp' : polyOfList p = ⟨p, hp⟩ := polyOfList_eq_self ⟨p, hp⟩
  have hq' : polyOfList q = ⟨q, hq⟩ := polyOfList_eq_self ⟨q, hq⟩
  have hm' : polyOfList (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q) =
             ⟨SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q,
              SkewList.normalized_mul (InjRingEndo.id K₁) (SkewDeriv.zero _) hp hq⟩ :=
    polyOfList_eq_self ⟨SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q,
                        SkewList.normalized_mul (InjRingEndo.id K₁) (SkewDeriv.zero _) hp hq⟩
  rw [hp', hq', hm']; rfl

theorem expDerivAux_mul (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r : K₁) {p q : List K₁}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    expDerivAux δ₁ r (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q) =
      CoreRing.add (CoreRing.mul (polyOfList p) (expDerivAux δ₁ r q))
                   (CoreRing.mul (expDerivAux δ₁ r p) (polyOfList q)) := by
  induction p generalizing q with
  | nil =>
    show CoreRing.zero =
         CoreRing.add (CoreRing.mul CoreRing.zero (expDerivAux δ₁ r q))
                      (CoreRing.mul CoreRing.zero (polyOfList q))
    rw [CoreRing.zero_mul, CoreRing.zero_mul, CoreRing.add_zero]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have h1 : SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (a :: ps) q =
        SkewList.add (SkewList.smul a q)
          (SkewList.scons CoreRing.zero (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) ps q)) := by
      show SkewList.add (SkewList.smul a q)
             (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) ps (SkewList.mulT (InjRingEndo.id K₁) (SkewDeriv.zero _) q)) = _
      rw [Poly.mulT_eq_scons_zero hq, Poly.mul_scons_zero_right hps hq]
    rw [h1, expDerivAux_add, expDerivAux_smul, expDerivAux_scons, δ₁.map_zero, poly_const_zero,
        polyOfList_mul hps hq, ih hps hq]
    show CoreRing.add
           (CoreRing.add (CoreRing.mul (SkewPoly.const a) (expDerivAux δ₁ r q))
                         (CoreRing.mul (SkewPoly.const (δ₁.toFun a)) (polyOfList q)))
           (CoreRing.add CoreRing.zero
             (CoreRing.mul SkewPoly.X
               (CoreRing.add (CoreRing.mul (SkewPoly.const r) (CoreRing.mul (polyOfList ps) (polyOfList q)))
                             (CoreRing.add (CoreRing.mul (polyOfList ps) (expDerivAux δ₁ r q))
                                           (CoreRing.mul (expDerivAux δ₁ r ps) (polyOfList q)))))) =
         CoreRing.add
           (CoreRing.mul (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps)))
                         (expDerivAux δ₁ r q))
           (CoreRing.mul
             (CoreRing.add (SkewPoly.const (δ₁.toFun a))
               (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) (polyOfList ps))
                                                      (expDerivAux δ₁ r ps))))
             (polyOfList q))
    rw [CoreRing.zero_add,
        CoreRing.left_distrib, CoreRing.left_distrib,
        CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.left_distrib, CoreRing.right_distrib]
    have t1 : CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (CoreRing.mul (polyOfList ps) (polyOfList q))) =
              CoreRing.mul (CoreRing.mul SkewPoly.X (CoreRing.mul (SkewPoly.const r) (polyOfList ps))) (polyOfList q) := by ac_rfl
    have t2 : CoreRing.mul SkewPoly.X (CoreRing.mul (polyOfList ps) (expDerivAux δ₁ r q)) =
              CoreRing.mul (CoreRing.mul SkewPoly.X (polyOfList ps)) (expDerivAux δ₁ r q) := by ac_rfl
    have t3 : CoreRing.mul SkewPoly.X (CoreRing.mul (expDerivAux δ₁ r ps) (polyOfList q)) =
              CoreRing.mul (CoreRing.mul SkewPoly.X (expDerivAux δ₁ r ps)) (polyOfList q) := by ac_rfl
    rw [t1, t2, t3]
    ac_rfl

/-- Exponential derivation `D` on `Poly K₁` with `D|_{K₁} = δ₁` and `D(E) = r · E`. -/
def Poly.expDeriv (δ₁ : SkewDeriv (InjRingEndo.id K₁)) (r : K₁) :
    SkewDeriv (InjRingEndo.id (Poly K₁)) where
  toFun := fun p => expDerivAux δ₁ r p.coeffs
  map_add := fun p q => expDerivAux_add δ₁ r p.coeffs q.coeffs
  map_mul := fun p q => by
    show expDerivAux δ₁ r (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p.coeffs q.coeffs) = _
    rw [expDerivAux_mul δ₁ r p.norm q.norm, polyOfList_eq_self p, polyOfList_eq_self q]; rfl

/-- Shift endomorphism `σ` on `K₁[E]` extending `τ : K₁ → K₁` with `σ(E) = c · E`. -/
def expShiftList (τ : InjRingEndo K₁) (c : K₁) : List K₁ → List K₁
  | [] => []
  | a :: ps => SkewList.scons (τ.toFun a) (SkewList.smul c (expShiftList τ c ps))

theorem normalized_expShiftList (τ : InjRingEndo K₁) (c : K₁) {p : List K₁}
    (hp : SkewList.Normalized p) : SkewList.Normalized (expShiftList τ c p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    exact SkewList.normalized_scons _ (SkewList.normalized_smul c (ih (SkewList.normalized_tail hp)))

theorem expShiftList_scons (τ : InjRingEndo K₁) (c a : K₁) (ps : List K₁) :
    expShiftList τ c (SkewList.scons a ps) =
      SkewList.scons (τ.toFun a) (SkewList.smul c (expShiftList τ c ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha; simp [expShiftList, τ.map_zero, SkewList.smul_nil]
    else
      simp [ha, expShiftList, SkewList.smul_nil, SkewList.scons]
  | cons _ _ => rfl

theorem polyOfList_expShiftList (τ : InjRingEndo K₁) (c : K₁) (p : List K₁) :
    polyOfList (expShiftList τ c p) =
      match p with
      | [] => SkewPoly.zero
      | a :: ps =>
        CoreRing.add (SkewPoly.const (τ.toFun a))
          (CoreRing.mul (CoreRing.mul (SkewPoly.const c) SkewPoly.X) (polyOfList (expShiftList τ c ps))) := by
  cases p with
  | nil => rfl
  | cons a ps =>
    show polyOfList (SkewList.scons (τ.toFun a) (SkewList.smul c (expShiftList τ c ps))) = _
    rw [polyOfList_scons, polyOfList_smul]
    congr 1; ac_rfl

theorem expShiftList_add (τ : InjRingEndo K₁) (c : K₁) (p q : List K₁) :
    expShiftList τ c (SkewList.add p q) =
      SkewList.add (expShiftList τ c p) (expShiftList τ c q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add_nil_right, expShiftList]
    | cons b qs =>
      show expShiftList τ c (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) = _
      rw [expShiftList_scons, τ.map_add, ih qs]
      have hsmul_add : ∀ x y : List K₁,
          SkewList.smul c (SkewList.add x y) = SkewList.add (SkewList.smul c x) (SkewList.smul c y) := by
        intro x
        induction x with
        | nil => intro y; simp [SkewList.smul_nil, SkewList.add]
        | cons u us ihu =>
          intro y
          cases y with
          | nil => simp [SkewList.add_nil_right, SkewList.smul_nil]
          | cons v vs =>
            if hc : c = CoreRing.zero then
              subst hc; simp [SkewList.smul_zero_coeff, SkewList.add]
            else
              show SkewList.smul c (SkewList.scons (CoreRing.add u v) (SkewList.add us vs)) = _
              rw [SkewList.smul_scons, CoreRing.left_distrib, ihu vs,
                  smul_cons_ne hc u us, smul_cons_ne hc v vs]
              rfl
      rw [hsmul_add, ← SkewList.add_scons_scons]
      rfl

theorem expShiftList_smul (τ : InjRingEndo K₁) (c b : K₁) (p : List K₁) :
    expShiftList τ c (SkewList.smul b p) =
      SkewList.smul (τ.toFun b) (expShiftList τ c p) := by
  induction p with
  | nil => simp [SkewList.smul_nil, expShiftList]
  | cons a ps ih =>
    if hb : b = CoreRing.zero then
      subst hb; rw [SkewList.smul_zero_coeff, τ.map_zero, SkewList.smul_zero_coeff]; rfl
    else
      rw [smul_cons_ne hb]
      show SkewList.scons (τ.toFun (CoreRing.mul b a)) (SkewList.smul c (expShiftList τ c (SkewList.smul b ps))) =
           SkewList.smul (τ.toFun b) (SkewList.scons (τ.toFun a) (SkewList.smul c (expShiftList τ c ps)))
      rw [τ.map_mul, ih, SkewList.smul_scons]
      congr 1
      have hcomm : ∀ (x y : K₁) (l : List K₁),
          SkewList.smul x (SkewList.smul y l) = SkewList.smul y (SkewList.smul x l) := by
        intro x y l
        induction l with
        | nil => simp [SkewList.smul_nil]
        | cons u us ihu =>
          if hx : x = CoreRing.zero then
            subst hx; simp [SkewList.smul_zero_coeff, SkewList.smul_nil]
          else if hy : y = CoreRing.zero then
            subst hy; simp [SkewList.smul_zero_coeff, SkewList.smul_nil]
          else
            rw [smul_cons_ne hy, smul_cons_ne hx, smul_cons_ne hx, smul_cons_ne hy, ihu]
            have hm : CoreRing.mul x (CoreRing.mul y u) = CoreRing.mul y (CoreRing.mul x u) := by
              rw [← CoreRing.mul_assoc, CoreField.mul_comm x y, CoreRing.mul_assoc]
            rw [hm]
      exact hcomm c (τ.toFun b) _

theorem expShiftList_mul (τ : InjRingEndo K₁) (c : K₁) {p q : List K₁}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    expShiftList τ c (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) p q) =
      SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (expShiftList τ c p) (expShiftList τ c q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hsq := normalized_expShiftList τ c hq
    have hsp := normalized_expShiftList τ c hps
    have h1 : SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (a :: ps) q =
        SkewList.add (SkewList.smul a q)
          (SkewList.scons CoreRing.zero (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) ps q)) := by
      show SkewList.add (SkewList.smul a q)
             (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) ps (SkewList.mulT (InjRingEndo.id K₁) (SkewDeriv.zero _) q)) = _
      rw [Poly.mulT_eq_scons_zero hq, Poly.mul_scons_zero_right hps hq]
    rw [h1, expShiftList_add, expShiftList_smul, expShiftList_scons, τ.map_zero, ih hps hq]
    show SkewList.add (SkewList.smul (τ.toFun a) (expShiftList τ c q))
           (SkewList.scons CoreRing.zero (SkewList.smul c (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (expShiftList τ c ps) (expShiftList τ c q)))) =
         SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _)
           (SkewList.scons (τ.toFun a) (SkewList.smul c (expShiftList τ c ps)))
           (expShiftList τ c q)
    rw [SkewList.mul_scons, Poly.mulT_eq_scons_zero hsq,
        Poly.mul_scons_zero_right (SkewList.normalized_smul c hsp) hsq]
    congr 1; congr 1
    -- smul c (mul A B) = mul (smul c A) B
    have hsmul_mul : ∀ (A B : List K₁), SkewList.Normalized A → SkewList.Normalized B →
        SkewList.smul c (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) A B) =
        SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (SkewList.smul c A) B := by
      intro A B hA hB
      have hpa : polyOfList A = ⟨A, hA⟩ := polyOfList_eq_self ⟨A, hA⟩
      have hpb : polyOfList B = ⟨B, hB⟩ := polyOfList_eq_self ⟨B, hB⟩
      have hlhs : (⟨SkewList.smul c (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) A B),
                    SkewList.normalized_smul c (SkewList.normalized_mul _ _ hA hB)⟩ : Poly K₁) =
                  CoreRing.mul (SkewPoly.const c) (CoreRing.mul ⟨A, hA⟩ ⟨B, hB⟩) := by
        rw [← polyOfList_eq_self ⟨SkewList.smul c _, _⟩, polyOfList_smul, polyOfList_mul hA hB, hpa, hpb]
      have hrhs : (⟨SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (SkewList.smul c A) B,
                    SkewList.normalized_mul _ _ (SkewList.normalized_smul c hA) hB⟩ : Poly K₁) =
                  CoreRing.mul (CoreRing.mul (SkewPoly.const c) ⟨A, hA⟩) ⟨B, hB⟩ := by
        rw [← polyOfList_eq_self ⟨SkewList.mul _ _ _ _, _⟩, polyOfList_mul (SkewList.normalized_smul c hA) hB,
            polyOfList_smul, hpa, hpb]
      have heq : (⟨SkewList.smul c (SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) A B),
                    SkewList.normalized_smul c (SkewList.normalized_mul _ _ hA hB)⟩ : Poly K₁) =
                 ⟨SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (SkewList.smul c A) B,
                    SkewList.normalized_mul _ _ (SkewList.normalized_smul c hA) hB⟩ := by
        rw [hlhs, hrhs, CoreRing.mul_assoc]
      exact congrArg SkewPoly.coeffs heq
    exact hsmul_mul _ _ hsp hsq

theorem expShiftList_injective (τ : InjRingEndo K₁) {c : K₁} (hc : c ≠ CoreRing.zero)
    {p q : List K₁} (hp : SkewList.Normalized p) (hq : SkewList.Normalized q)
    (heq : expShiftList τ c p = expShiftList τ c q) : p = q := by
  have hsmul_inj : ∀ {x y : List K₁}, SkewList.Normalized x → SkewList.Normalized y →
      SkewList.smul c x = SkewList.smul c y → x = y := by
    intro x y hx hy hxy
    have h1 := congrArg (SkewList.smul (CoreDivRing.inv c)) hxy
    have hinv : ∀ (l : List K₁), SkewList.Normalized l →
        SkewList.smul (CoreDivRing.inv c) (SkewList.smul c l) = l := by
      intro l hl
      induction l with
      | nil => simp [SkewList.smul_nil]
      | cons a as iha =>
        have htl := SkewList.normalized_tail hl
        rw [smul_cons_ne hc, smul_cons_ne (CoreDivRing.inv_ne_zero hc),
            ← CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hc, CoreRing.one_mul, iha htl]
    rw [hinv x hx, hinv y hy] at h1
    exact h1
  have hne_nil : ∀ {l : List K₁}, SkewList.Normalized l → l ≠ [] → expShiftList τ c l ≠ [] := by
    intro l hl hne
    induction l with
    | nil => exact absurd rfl hne
    | cons b qs ihq =>
      intro h0
      have hqs := SkewList.normalized_tail hl
      have hs0 := Poly.scons_injective (SkewList.normalized_smul c (normalized_expShiftList τ c hqs))
        (show SkewList.Normalized ([] : List K₁) from trivial)
        (h0.trans (by simp [SkewList.scons] : ([] : List K₁) = SkewList.scons CoreRing.zero []))
      have hb0 : b = CoreRing.zero := τ.injective (hs0.1.trans τ.map_zero.symm)
      have hsh0 : expShiftList τ c qs = [] :=
        hsmul_inj (normalized_expShiftList τ c hqs) trivial (hs0.2.trans (SkewList.smul_nil c).symm)
      cases qs with
      | nil => exact hl hb0
      | cons _ _ => exact ihq hqs (by intro hc; cases hc) hsh0
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b qs => exact absurd heq.symm (hne_nil hq (by intro h; cases h))
  | cons a ps ih =>
    cases q with
    | nil =>
      have hps := SkewList.normalized_tail hp
      have hs0 := Poly.scons_injective (SkewList.normalized_smul c (normalized_expShiftList τ c hps))
        (show SkewList.Normalized ([] : List K₁) from trivial)
        (heq.trans (by simp [SkewList.scons] : ([] : List K₁) = SkewList.scons CoreRing.zero []))
      have ha0 : a = CoreRing.zero := τ.injective (hs0.1.trans τ.map_zero.symm)
      have hps0 : ps = [] := by
        have hsm0 : SkewList.smul c (expShiftList τ c ps) = SkewList.smul c [] := hs0.2.trans (SkewList.smul_nil c).symm
        have hsh0 : expShiftList τ c ps = [] := hsmul_inj (normalized_expShiftList τ c hps) trivial hsm0
        exact ih hps trivial hsh0
      subst ha0; subst hps0
      exact absurd rfl hp
    | cons b qs =>
      have hps := SkewList.normalized_tail hp
      have hqs := SkewList.normalized_tail hq
      have hs := Poly.scons_injective
        (SkewList.normalized_smul c (normalized_expShiftList τ c hps))
        (SkewList.normalized_smul c (normalized_expShiftList τ c hqs)) heq
      have hab : a = b := τ.injective hs.1
      have hpsqs : ps = qs := ih hps hqs
        (hsmul_inj (normalized_expShiftList τ c hps) (normalized_expShiftList τ c hqs) hs.2)
      rw [hab, hpsqs]

/-- Exponential shift endomorphism `σ(∑ a_j E^j) = ∑ τ(a_j) c^j E^j` on `Poly K₁`. -/
def Poly.expShiftEndo (τ : InjRingEndo K₁) (c : K₁) (hc : c ≠ CoreRing.zero) :
    InjRingEndo (Poly K₁) where
  toFun := fun p => ⟨expShiftList τ c p.coeffs, normalized_expShiftList τ c p.norm⟩
  map_zero := SkewPoly.ext rfl
  map_one := SkewPoly.ext (by
    have h1 : (CoreRing.one : K₁) ≠ CoreRing.zero := CoreDivRing.zero_ne_one.symm
    show expShiftList τ c [CoreRing.one] = [CoreRing.one]
    simp [h1, expShiftList, τ.map_one, SkewList.smul_nil, SkewList.scons])
  map_add := fun p q => SkewPoly.ext (expShiftList_add τ c p.coeffs q.coeffs)
  map_mul := fun p q => SkewPoly.ext (expShiftList_mul τ c p.norm q.norm)
  injective := fun {p q} heq =>
    SkewPoly.ext (expShiftList_injective τ hc p.norm q.norm (congrArg SkewPoly.coeffs heq))

/-- Exact commutation `D(σ(p)) = σ(D(p))` on `Poly K₁` when `δ₁ ∘ τ = τ ∘ δ₁`,
    `δ₁(c) = 0`, and `τ(r) = r`. -/
theorem Poly.expDeriv_expShift (δ₁ : SkewDeriv (InjRingEndo.id K₁))
    (τ : InjRingEndo K₁) (r c : K₁) (hc : c ≠ CoreRing.zero)
    (hδτ : ∀ a : K₁, δ₁.toFun (τ.toFun a) = τ.toFun (δ₁.toFun a))
    (hδc : δ₁.toFun c = CoreRing.zero)
    (hτr : τ.toFun r = r)
    (p : Poly K₁) :
    (Poly.expDeriv δ₁ r).toFun ((Poly.expShiftEndo τ c hc).toFun p) =
      (Poly.expShiftEndo τ c hc).toFun ((Poly.expDeriv δ₁ r).toFun p) := by
  let D := Poly.expDeriv δ₁ r
  let S := Poly.expShiftEndo τ c hc
  have hS_const : ∀ a : K₁, S.toFun (SkewPoly.const a) = SkewPoly.const (τ.toFun a) := by
    intro a; apply SkewPoly.ext
    show expShiftList τ c (SkewList.const a) = SkewList.const (τ.toFun a)
    unfold SkewList.const
    if ha : a = CoreRing.zero then
      subst ha; simp [τ.map_zero, expShiftList]
    else
      have hτa : τ.toFun a ≠ CoreRing.zero := τ.map_ne_zero ha
      simp [ha, hτa, expShiftList, SkewList.smul_nil, SkewList.scons]
  have hS_X : S.toFun SkewPoly.X = CoreRing.mul (SkewPoly.const c) SkewPoly.X := by
    apply SkewPoly.ext
    have h1 : (CoreRing.one : K₁) ≠ CoreRing.zero := CoreDivRing.zero_ne_one.symm
    show expShiftList τ c [CoreRing.zero, CoreRing.one] =
         SkewList.mul (InjRingEndo.id K₁) (SkewDeriv.zero _) (SkewList.const c) [CoreRing.zero, CoreRing.one]
    simp [SkewList.const, hc, h1, expShiftList, τ.map_zero, τ.map_one,
          SkewList.mul, SkewList.smul, SkewList.scons, SkewList.add_nil_right,
          CoreRing.mul_zero, CoreRing.mul_one]
  have hD_const : ∀ a : K₁, D.toFun (SkewPoly.const a) = SkewPoly.const (δ₁.toFun a) := by
    intro a
    show expDerivAux δ₁ r (SkewList.const a) = SkewPoly.const (δ₁.toFun a)
    unfold SkewList.const
    if ha : a = CoreRing.zero then
      subst ha; simp [expDerivAux, δ₁.map_zero, poly_const_zero]
    else
      simp only [ha, ↓reduceIte, expDerivAux, polyOfList]
      change CoreRing.add (SkewPoly.const (δ₁.toFun a))
               (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) CoreRing.zero) CoreRing.zero)) =
             SkewPoly.const (δ₁.toFun a)
      rw [CoreRing.mul_zero, CoreRing.add_zero, CoreRing.mul_zero, CoreRing.add_zero]
  have hD_X : D.toFun SkewPoly.X = CoreRing.mul (SkewPoly.const r) SkewPoly.X := by
    show expDerivAux δ₁ r [CoreRing.zero, CoreRing.one] = CoreRing.mul (SkewPoly.const r) SkewPoly.X
    simp only [expDerivAux, polyOfList, δ₁.map_zero, δ₁.map_one, poly_const_zero, poly_const_one]
    change CoreRing.add CoreRing.zero
             (CoreRing.mul SkewPoly.X
               (CoreRing.add (CoreRing.mul (SkewPoly.const r) (CoreRing.add CoreRing.one (CoreRing.mul SkewPoly.X CoreRing.zero)))
                             (CoreRing.add CoreRing.zero (CoreRing.mul SkewPoly.X (CoreRing.add (CoreRing.mul (SkewPoly.const r) CoreRing.zero) CoreRing.zero))))) =
           CoreRing.mul (SkewPoly.const r) SkewPoly.X
    rw [CoreRing.mul_zero, CoreRing.add_zero, CoreRing.mul_one,
        CoreRing.mul_zero, CoreRing.add_zero, CoreRing.mul_zero, CoreRing.add_zero,
        CoreRing.add_zero, CoreRing.zero_add]
    exact Poly.mul_comm _ _
  have hD_mul : ∀ p q : Poly K₁,
      D.toFun (CoreRing.mul p q) = CoreRing.add (CoreRing.mul p (D.toFun q)) (CoreRing.mul (D.toFun p) q) :=
    fun p q => D.map_mul p q
  have hD_cX : D.toFun (CoreRing.mul (SkewPoly.const c) SkewPoly.X) =
               CoreRing.mul (SkewPoly.const r) (CoreRing.mul (SkewPoly.const c) SkewPoly.X) := by
    rw [hD_mul, hD_const c, hδc, poly_const_zero, hD_X]
    change CoreRing.add (CoreRing.mul (SkewPoly.const c) (CoreRing.mul (SkewPoly.const r) SkewPoly.X))
             (CoreRing.mul CoreRing.zero SkewPoly.X) = _
    rw [CoreRing.zero_mul, CoreRing.add_zero]; ac_rfl
  -- Induction on p.coeffs via polyOfList
  have hind : ∀ l : List K₁, D.toFun (S.toFun (polyOfList l)) = S.toFun (D.toFun (polyOfList l)) := by
    intro l
    induction l with
    | nil =>
      change D.toFun (S.toFun CoreRing.zero) = S.toFun (D.toFun CoreRing.zero)
      rw [S.map_zero, D.map_zero, S.map_zero]
    | cons a ps ih =>
      show D.toFun (S.toFun (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps)))) =
           S.toFun (D.toFun (CoreRing.add (SkewPoly.const a) (CoreRing.mul SkewPoly.X (polyOfList ps))))
      rw [S.map_add, S.map_mul, hS_const, hS_X, D.map_add, hD_const, hD_mul, hD_cX, ih,
          D.map_add, hD_const, hD_mul, hD_X,
          S.map_add, hS_const, S.map_add, S.map_mul, hS_X, S.map_mul, S.map_mul, hS_const, hτr, hS_X, hδτ]
  rw [← polyOfList_eq_self p]
  exact hind p.coeffs

end ExpPolyOps

-- ============================================================================
-- Section 5: Concrete Tower Q(c)(x)(E) and CoreDDFieldCtx / MultiOre
-- ============================================================================

/-- Constant field `Q(c)` where `c = RatFunc.var` models the transcendental
    constant `e^{rh}` (exact field isomorphism `Q(e^{rh}) ≅ Q(c)` for `rh ∈ Q^×`
    by Lindemann–Weierstrass). -/
abbrev ConstField := RatFunc Q

/-- Base rational function field `Q(c)(x)`. -/
abbrev BaseXField := RatFunc ConstField

/-- Exponential rational function field `Q(c)(x)(E)` where `E = RatFunc.var` models `e^{rx}`. -/
abbrev ExpField := RatFunc BaseXField

namespace ExpRat

/-- The transcendental constant `c = e^{rh} ∈ Q(c)`. -/
def cConst : ConstField := RatFunc.var

theorem cConst_ne_zero : cConst ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul (SkewPoly.X : Poly Q) CoreRing.one = CoreRing.mul CoreRing.zero CoreRing.one at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  have hc := congrArg SkewPoly.coeffs hrel
  cases hc

/-- `c ∈ Q(c)(x)`. -/
def cInX : BaseXField := RatFunc.ofConst cConst

theorem cInX_ne_zero : cInX ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul (SkewPoly.const cConst : Poly ConstField) CoreRing.one =
         CoreRing.mul CoreRing.zero CoreRing.one at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  have hc := congrArg SkewPoly.coeffs hrel
  change SkewList.const cConst = [] at hc
  unfold SkewList.const at hc
  if hz : cConst = CoreRing.zero then exact cConst_ne_zero hz
  else simp only [hz, ↓reduceIte] at hc; cases hc

/-- Embed `q ∈ Q` into `Q(c)(x)`. -/
def qInX (q : Q) : BaseXField := RatFunc.ofConst (RatFunc.ofConst q)

/-- Embed `q ∈ Q` into `Q(c)(x)(E)`. -/
def qInExp (q : Q) : ExpField := RatFunc.ofConst (qInX q)

/-- The constant `c ∈ Q(c)(x)(E)`. -/
def cInExp : ExpField := RatFunc.ofConst cInX

/-- The variable `x ∈ Q(c)(x)(E)`. -/
def xInExp : ExpField := RatFunc.ofConst (RatFunc.var : BaseXField)

/-- The exponential generator `E = e^{rx} ∈ Q(c)(x)(E)`. -/
def EVar : ExpField := RatFunc.var

/-- Derivation `D` on `ExpField = Q(c)(x)(E)` with `D(c) = 0, D(x) = 1, D(E) = r·E`. -/
def expDeriv (r : Q) : SkewDeriv (InjRingEndo.id ExpField) :=
  RatFunc.liftDeriv (Poly.expDeriv RatFunc.deriv (qInX r))

/-- Additive shift `S_h` on `ExpField = Q(c)(x)(E)` with `S_h(c) = c, S_h(x) = x + h, S_h(E) = c·E`. -/
def expShift (h : Q) : InjRingEndo ExpField :=
  RatFunc.liftEndo (Poly.expShiftEndo (RatFunc.substShift (RatFunc.ofConst h)) cInX cInX_ne_zero)

theorem expDeriv_expShift (r h : Q) (f : ExpField) :
    (expDeriv r).toFun ((expShift h).toFun f) =
      CoreRing.mul RatFunc.one ((expShift h).toFun ((expDeriv r).toFun f)) := by
  have h1 := RatFunc.liftDeriv_liftEndo
    (Poly.expDeriv RatFunc.deriv (qInX r))
    (Poly.expShiftEndo (RatFunc.substShift (RatFunc.ofConst h)) cInX cInX_ne_zero)
    SkewPoly.one
    (fun p => by
      change (Poly.expDeriv RatFunc.deriv (qInX r)).toFun
               ((Poly.expShiftEndo (RatFunc.substShift (RatFunc.ofConst h)) cInX cInX_ne_zero).toFun p) =
             CoreRing.mul CoreRing.one
               ((Poly.expShiftEndo (RatFunc.substShift (RatFunc.ofConst h)) cInX cInX_ne_zero).toFun
                 ((Poly.expDeriv RatFunc.deriv (qInX r)).toFun p))
      rw [CoreRing.one_mul]
      exact Poly.expDeriv_expShift RatFunc.deriv (RatFunc.substShift (RatFunc.ofConst h))
        (qInX r) cInX cInX_ne_zero
        (fun a => RatFunc.deriv_substShift (RatFunc.ofConst h) a)
        (RatFunc.deriv_ofConst cConst)
        (RatFunc.substShift_ofConst (RatFunc.ofConst h) (RatFunc.ofConst r))
        p)
    f
  exact h1

/-- Concrete `CoreDDFieldCtx ExpField 1` for `Q(c)(x, E)⟨D, S_h⟩` with
    `D(x) = 1, D(E) = r·E, S_h(x) = x + h, S_h(E) = c·E`, twist `u = 1`. -/
def expShiftCtx (r h : Q) : CoreDDFieldCtx ExpField 1 where
  δ := expDeriv r
  σ := fun _ => expShift h
  u := fun _ => RatFunc.one
  hu_ne := fun _ => RatFunc.zero_ne_one.symm
  σ_comm := fun _ _ _ => rfl
  δ_σ := fun _ f => expDeriv_expShift r h f
  u_comm := fun _ _ => rfl

/-- Concrete `LeftOreAlgebra` for `Q(c)(x, E)⟨D, S_h⟩`. -/
def expShiftLeftOre (r h : Q) :
    CorePushforward.LeftOreAlgebra (MultiOre (expShiftCtx r h)) :=
  MultiOre.toLeftOreAlgebra (expShiftCtx r h)

/-- Concrete `CoreDDModuleCtx` for `Q(c)(x, E)⟨D, S_h⟩` acting on `ExpField = Q(c)(x)(E)`. -/
def expShiftModule (r h : Q) :
    CoreDDModuleCtx (expShiftCtx r h) ExpField where
  mzero := RatFunc.zero
  madd := RatFunc.add
  smul := RatFunc.mul
  D := (expDeriv r).toFun
  S := fun _ => (expShift h).toFun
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
  D_zero := (expDeriv r).map_zero
  D_add := (expDeriv r).map_add
  D_smul := (expDeriv r).map_mul
  S_zero := fun _ => (expShift h).map_zero
  S_add := fun _ => (expShift h).map_add
  S_smul := fun _ => (expShift h).map_mul
  S_D := fun _ f => by
    have hcomm := expDeriv_expShift r h f
    change (expDeriv r).toFun ((expShift h).toFun f) = CoreRing.mul CoreRing.one ((expShift h).toFun ((expDeriv r).toFun f)) at hcomm
    rw [CoreRing.one_mul] at hcomm
    have hinv1 : CoreDivRing.inv (RatFunc.one : ExpField) = RatFunc.one := by
      have hne : (RatFunc.one : ExpField) ≠ RatFunc.zero := RatFunc.zero_ne_one.symm
      have hm := CoreDivRing.inv_mul_cancel hne
      change RatFunc.mul (CoreDivRing.inv RatFunc.one) RatFunc.one = RatFunc.one at hm
      rw [RatFunc.mul_one] at hm
      exact hm
    show (expShift h).toFun ((expDeriv r).toFun f) =
         RatFunc.mul (CoreDivRing.inv RatFunc.one) ((expDeriv r).toFun ((expShift h).toFun f))
    rw [hinv1, RatFunc.one_mul, hcomm]
  S_comm := fun _ _ _ => rfl

/-- Concrete `CorePushforward.OreAction` of `Q(c)(x, E)⟨D, S_h⟩` on `ExpField`. -/
def expShiftAction (r h : Q) :
    CorePushforward.OreAction (expShiftLeftOre r h) ExpField :=
  (expShiftModule r h).toOreAction

-- ============================================================================
-- Section 6: Genuinely Coupled Additive-Shift Seeds with Both D and S_1
-- ============================================================================

namespace ExpSeeds

abbrev ExpAlg11 := MultiOre (expShiftCtx Q.one Q.one)
abbrev ExpBase11 := SkewPoly ExpField (InjRingEndo.id ExpField) (expDeriv Q.one)

/-- `Q(c)(x, E)⟨D, S_1⟩` as a concrete `LeftOreAlgebra`. -/
def exp11LeftOre : CorePushforward.LeftOreAlgebra ExpAlg11 := expShiftLeftOre Q.one Q.one

/-- Concrete action of `Q(c)(x, E)⟨D, S_1⟩` on `Q(c)(x)(E)`. -/
def exp11Action : CorePushforward.OreAction exp11LeftOre ExpField := expShiftAction Q.one Q.one

-- ---- Seed 1: Fermi-Dirac / logistic seed L_fermi = (1 + c E) S_1 + (1 + E) D - 1 ----
-- Annihilates f = 1 / (1 + E) ≠ 0, while L_fermi(1) = c E ≠ 0.

private def poly1pE : Poly BaseXField :=
  ⟨[RatFunc.one, RatFunc.one], RatFunc.zero_ne_one.symm⟩

private theorem poly1pE_ne_zero : poly1pE ≠ SkewPoly.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- `f_fermi = 1 / (1 + E) ∈ Q(c)(x)(E)`. -/
def fermiElem : ExpField := RatFunc.mk SkewPoly.one poly1pE poly1pE_ne_zero

theorem fermiElem_ne_zero : fermiElem ≠ RatFunc.zero := by
  intro h
  have hrel := RatFunc.mk_eq_iff.mp h
  change CoreRing.mul (CoreRing.one : Poly BaseXField) CoreRing.one =
         CoreRing.mul CoreRing.zero poly1pE at hrel
  rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
  have hc := congrArg SkewPoly.coeffs hrel
  simp [CoreRing.one, CoreRing.zero, SkewPoly.one, SkewPoly.zero] at hc

private def rf1pE : ExpField := RatFunc.add RatFunc.one EVar
private def rf1pcE : ExpField := RatFunc.add RatFunc.one (RatFunc.mul cInExp EVar)

private theorem rf1pE_ne_zero : rf1pE ≠ RatFunc.zero := by decide
private theorem rf1pcE_ne_zero : rf1pcE ≠ RatFunc.zero := by decide

/-- `(1 + E) D - 1 ∈ Q(c)(x, E)⟨D⟩`. -/
def Lfermi_c0 : ExpBase11 :=
  ⟨[RatFunc.neg RatFunc.one, rf1pE], rf1pE_ne_zero⟩

/-- `(1 + c E) ∈ Q(c)(x, E)⟨D⟩`. -/
def Lfermi_c1 : ExpBase11 :=
  SkewPoly.const rf1pcE

theorem Lfermi_c1_ne_zero : Lfermi_c1 ≠ SkewPoly.zero := by
  intro h
  have hc := congrArg SkewPoly.coeffs h
  change SkewList.const rf1pcE = [] at hc
  unfold SkewList.const at hc
  if hz : rf1pcE = CoreRing.zero then exact rf1pcE_ne_zero hz
  else simp only [hz, ↓reduceIte] at hc; cases hc

/-- Genuinely coupled additive-shift operator with `E` and `c = e^1` in its coefficients:
    `L_fermi = (1 + c E) S_1 + (1 + E) D - 1 ∈ Q(c)(x, E)⟨D, S_1⟩`. -/
def L_fermi : ExpAlg11 :=
  ⟨[Lfermi_c0, Lfermi_c1], Lfermi_c1_ne_zero⟩

theorem L_fermi_ne_zero : L_fermi ≠ exp11LeftOre.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- Exact evaluation: `L_fermi(1 / (1 + E)) = 0` in `Q(c)(x)(E)`. -/
theorem L_fermi_annihilates_fermiElem :
    exp11Action.eval L_fermi fermiElem = RatFunc.zero := by
  decide

/-- Nontriviality witness: `L_fermi(1) ≠ 0` (in fact `L_fermi(1) = c E`). -/
theorem L_fermi_nontrivial :
    exp11Action.eval L_fermi RatFunc.one ≠ RatFunc.zero := by
  decide

/-- All-words homogeneous pushforward for `L_fermi` on `Q(c)(x)(E)`. -/
theorem fermi_all_words_hom
    (f g : ExpField)
    (hf : exp11Action.eval L_fermi f = RatFunc.zero)
    (w : List (CorePushforward.Step exp11LeftOre))
    (hw : CorePushforward.WordRel exp11Action w f g) :
    ∃ L' : ExpAlg11, L' ≠ exp11LeftOre.zero ∧
      exp11Action.eval L' g = RatFunc.zero :=
  CorePushforward.pushforward_word_hom exp11Action RatFunc.zero
    (fun P => (expShiftModule Q.one Q.one).toOreAction_eval_zero P)
    L_fermi_ne_zero hf hw

/-- Specialized all-words pushforward starting from the explicit nonzero witness `1 / (1 + E)`. -/
theorem fermi_elem_all_words_hom
    (g : ExpField)
    (w : List (CorePushforward.Step exp11LeftOre))
    (hw : CorePushforward.WordRel exp11Action w fermiElem g) :
    ∃ L' : ExpAlg11, L' ≠ exp11LeftOre.zero ∧
      exp11Action.eval L' g = RatFunc.zero :=
  fermi_all_words_hom fermiElem g L_fermi_annihilates_fermiElem w hw

-- ---- Seed 2: Exponential-rational seed L_xexp = (x + 1) S_1 + c x D - c (2x - 1) ----
-- Annihilates f = E / x = e^x / x ≠ 0, while L_xexp(1) ≠ 0.

/-- `f_xexp = E / x ∈ Q(c)(x)(E)` (modeling `e^x / x`). -/
def expDivXElem : ExpField := RatFunc.mul EVar (RatFunc.inv xInExp)

theorem expDivXElem_ne_zero : expDivXElem ≠ RatFunc.zero := by decide

private def rfXp1 : ExpField := RatFunc.add xInExp RatFunc.one
private def rfCx : ExpField := RatFunc.mul cInExp xInExp
private def rfNegC2xm1 : ExpField :=
  RatFunc.neg (RatFunc.mul cInExp (CoreRing.sub (RatFunc.mul (qInExp (Q.ofNat 2)) xInExp) RatFunc.one))

private theorem rfXp1_ne_zero : rfXp1 ≠ RatFunc.zero := by decide
private theorem rfCx_ne_zero : rfCx ≠ RatFunc.zero := by decide

/-- `c x D - c (2x - 1) ∈ Q(c)(x, E)⟨D⟩`. -/
def Lxexp_c0 : ExpBase11 :=
  ⟨[rfNegC2xm1, rfCx], rfCx_ne_zero⟩

/-- `(x + 1) ∈ Q(c)(x, E)⟨D⟩`. -/
def Lxexp_c1 : ExpBase11 :=
  SkewPoly.const rfXp1

theorem Lxexp_c1_ne_zero : Lxexp_c1 ≠ SkewPoly.zero := by
  intro h
  have hc := congrArg SkewPoly.coeffs h
  change SkewList.const rfXp1 = [] at hc
  unfold SkewList.const at hc
  if hz : rfXp1 = CoreRing.zero then exact rfXp1_ne_zero hz
  else simp only [hz, ↓reduceIte] at hc; cases hc

/-- Genuinely coupled additive-shift operator with `x` and `c = e^1` in its coefficients:
    `L_xexp = (x + 1) S_1 + c x D - c (2x - 1) ∈ Q(c)(x, E)⟨D, S_1⟩`. -/
def L_xexp : ExpAlg11 :=
  ⟨[Lxexp_c0, Lxexp_c1], Lxexp_c1_ne_zero⟩

theorem L_xexp_ne_zero : L_xexp ≠ exp11LeftOre.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- Exact evaluation: `L_xexp(E / x) = 0` in `Q(c)(x)(E)`. -/
theorem L_xexp_annihilates_expDivX :
    exp11Action.eval L_xexp expDivXElem = RatFunc.zero := by
  decide

/-- Nontriviality witness: `L_xexp(1) ≠ 0`. -/
theorem L_xexp_nontrivial :
    exp11Action.eval L_xexp RatFunc.one ≠ RatFunc.zero := by
  decide

/-- All-words homogeneous pushforward for `L_xexp` on `Q(c)(x)(E)`. -/
theorem xexp_all_words_hom
    (f g : ExpField)
    (hf : exp11Action.eval L_xexp f = RatFunc.zero)
    (w : List (CorePushforward.Step exp11LeftOre))
    (hw : CorePushforward.WordRel exp11Action w f g) :
    ∃ L' : ExpAlg11, L' ≠ exp11LeftOre.zero ∧
      exp11Action.eval L' g = RatFunc.zero :=
  CorePushforward.pushforward_word_hom exp11Action RatFunc.zero
    (fun P => (expShiftModule Q.one Q.one).toOreAction_eval_zero P)
    L_xexp_ne_zero hf hw

/-- Specialized all-words pushforward starting from the explicit nonzero witness `E / x`. -/
theorem xexp_elem_all_words_hom
    (g : ExpField)
    (w : List (CorePushforward.Step exp11LeftOre))
    (hw : CorePushforward.WordRel exp11Action w expDivXElem g) :
    ∃ L' : ExpAlg11, L' ≠ exp11LeftOre.zero ∧
      exp11Action.eval L' g = RatFunc.zero :=
  xexp_all_words_hom expDivXElem g L_xexp_annihilates_expDivX w hw

end ExpSeeds

end ExpRat

end CoreConcrete
