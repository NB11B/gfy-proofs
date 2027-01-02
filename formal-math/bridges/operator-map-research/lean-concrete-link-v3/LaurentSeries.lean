import ConcreteInstances

/-!
# Formal Laurent Series `Q((x))` and Concrete Action of `Q(x)⟨D⟩` (Pure Lean 4 Core)

Constructs the formal Laurent series space `LaurentQ := Q((x))` with:
- Exact coefficient extraction `LaurentQ.at : LaurentQ → Int → Q` and extensionality.
- Constructive polynomial multiplication `mulPoly`, injectivity `mulPoly_injective`,
  and constructive division by any nonzero polynomial `divPoly` via unit-series inversion.
- Full `RatFunc Q`-module action `smulRF` and formal derivation `deriv` satisfying the
  Leibniz rule `D(r · f) = r · D(f) + r' · f`.
- Concrete `CorePushforward.OreAction diffOpLeftOre LaurentQ` of `Q(x)⟨D⟩` on `Q((x))`.
- Concrete nontrivial application to the meromorphic series `exp(x) / x ∈ Q((x))` (which has
  a simple pole `(exp(x)/x).at (-1) = 1 ≠ 0`, outside both `FPS` and `Q(x)`), proving
  `(x · D + (1 - x)) (exp(x) / x) = 0` and its all-words pushforward theorem.

Zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms, zero `Classical.choice`.
-/

namespace CoreConcrete

-- ============================================================================
-- Section 1: Raw Laurent Series and Quotient Q((x))
-- ============================================================================

/-- Raw formal Laurent series `∑_{n ≥ 0} coeff n · x^{val + n}`. -/
structure RawLaurent where
  val : Int
  coeff : Nat → Q

namespace RawLaurent

/-- Coefficient of `x^k` in a raw Laurent series. -/
def coeffAt (f : RawLaurent) (k : Int) : Q :=
  if f.val ≤ k then f.coeff (k - f.val).toNat else Q.zero

theorem coeffAt_of_lt (f : RawLaurent) {k : Int} (h : k < f.val) :
    f.coeffAt k = Q.zero := by
  unfold coeffAt
  have hnot : ¬(f.val ≤ k) := Int.not_le.mpr h
  simp [hnot]

theorem coeffAt_add_nat (f : RawLaurent) (n : Nat) :
    f.coeffAt (f.val + (n : Int)) = f.coeff n := by
  unfold coeffAt
  have hle : f.val ≤ f.val + (n : Int) :=
    Int.le_add_of_nonneg_right (Int.natCast_nonneg n)
  have hsub : f.val + (n : Int) - f.val = (n : Int) := by
    rw [Int.add_comm, Int.add_sub_cancel]
  simp [hle, hsub]

end RawLaurent

/-- Two raw Laurent series are equal iff all their `x^k` coefficients agree. -/
def LaurentRel (f g : RawLaurent) : Prop :=
  ∀ k : Int, f.coeffAt k = g.coeffAt k

/-- Formal Laurent series `Q((x))`. -/
abbrev LaurentQ : Type := Quot LaurentRel

namespace LaurentQ

private theorem int_add_sub_cancel (a b : Int) : a + (b - a) = b := by
  rw [Int.add_comm, Int.sub_add_cancel]

private theorem int_sub_add (a b c : Int) : a - (b + c) = a - b - c := by
  rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]

private theorem int_sub_sub_one (k v : Int) : k - (v - 1) = k + 1 - v := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
      ← Int.add_assoc, Int.add_comm k (-v), Int.add_assoc, Int.add_comm k 1,
      Int.add_comm (-v) (1 + k), Int.add_comm 1 k]
  rw [Int.sub_eq_add_neg]

private theorem int_sub_right_comm (a b c : Int) : a - b - c = a - c - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_assoc, Int.add_comm (-b) (-c), ← Int.add_assoc]

private theorem q_mul_zero (a : Q) : Q.mul a Q.zero = Q.zero := CoreRing.mul_zero a
private theorem q_zero_mul (a : Q) : Q.mul Q.zero a = Q.zero := CoreRing.zero_mul a
private theorem q_neg_zero : Q.neg Q.zero = Q.zero := CoreRing.neg_zero
private theorem q_add_right_neg (a : Q) : Q.add a (Q.neg a) = Q.zero := CoreRing.add_right_neg a
private theorem poly_one_ne_zero : (CoreRing.one : Poly Q) ≠ SkewPoly.zero :=
  LeftOreDomain.zero_ne_one.symm

/-- Coefficient of `x^k` in `f ∈ Q((x))`. -/
def coeffAt (f : LaurentQ) (k : Int) : Q :=
  Quot.lift (fun r => r.coeffAt k) (fun _ _ h => h k) f

theorem ext {f g : LaurentQ} (h : ∀ k : Int, f.coeffAt k = g.coeffAt k) : f = g :=
  Quot.inductionOn f (fun _ => Quot.inductionOn g (fun _ hab => Quot.sound hab)) h

def zero : LaurentQ := Quot.mk LaurentRel ⟨0, fun _ => Q.zero⟩

theorem coeffAt_zero (k : Int) : zero.coeffAt k = Q.zero := by
  show (if (0 : Int) ≤ k then Q.zero else Q.zero) = Q.zero
  if h : (0 : Int) ≤ k then simp [h] else simp [h]

private def addRaw (f g : RawLaurent) : RawLaurent :=
  let v := if f.val ≤ g.val then f.val else g.val
  ⟨v, fun n => Q.add (f.coeffAt (v + (n : Int))) (g.coeffAt (v + (n : Int)))⟩

private theorem coeffAt_addRaw (f g : RawLaurent) (k : Int) :
    (addRaw f g).coeffAt k = Q.add (f.coeffAt k) (g.coeffAt k) := by
  unfold addRaw RawLaurent.coeffAt
  let v := if f.val ≤ g.val then f.val else g.val
  have hv_f : v ≤ f.val := by
    show (if f.val ≤ g.val then f.val else g.val) ≤ f.val
    if h : f.val ≤ g.val then simp [h]
    else simp [h]; exact Int.le_of_lt (Int.lt_of_not_ge h)
  have hv_g : v ≤ g.val := by
    show (if f.val ≤ g.val then f.val else g.val) ≤ g.val
    if h : f.val ≤ g.val then simp [h]
    else simp [h]
  if hvk : v ≤ k then
    have hnonneg : 0 ≤ k - v := Int.sub_nonneg.mpr hvk
    have htoNat : ((k - v).toNat : Int) = k - v := Int.toNat_of_nonneg hnonneg
    have hadd : v + ((k - v).toNat : Int) = k := by
      rw [htoNat, int_add_sub_cancel]
    change (if v ≤ k then Q.add (f.coeffAt (v + ((k - v).toNat : Int))) (g.coeffAt (v + ((k - v).toNat : Int))) else Q.zero) = _
    simp only [hvk, ↓reduceIte, hadd]
    rfl
  else
    have hlt_f : k < f.val := Int.lt_of_lt_of_le (Int.lt_of_not_ge hvk) hv_f
    have hlt_g : k < g.val := Int.lt_of_lt_of_le (Int.lt_of_not_ge hvk) hv_g
    have hnf : ¬(f.val ≤ k) := Int.not_le.mpr hlt_f
    have hng : ¬(g.val ≤ k) := Int.not_le.mpr hlt_g
    change (if v ≤ k then _ else Q.zero) = Q.add (if f.val ≤ k then _ else Q.zero) (if g.val ≤ k then _ else Q.zero)
    simp only [hvk, hnf, hng, ↓reduceIte, Q.add_zero]

def add : LaurentQ → LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk LaurentRel (addRaw a b))
    (fun b₁ b₂ hb => Quot.sound fun k => by rw [coeffAt_addRaw, coeffAt_addRaw, hb k]))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y fun b =>
      Quot.sound fun k => by rw [coeffAt_addRaw, coeffAt_addRaw, ha k])

theorem coeffAt_add (f g : LaurentQ) (k : Int) :
    (add f g).coeffAt k = Q.add (f.coeffAt k) (g.coeffAt k) :=
  Quot.inductionOn f fun a => Quot.inductionOn g fun b => coeffAt_addRaw a b k

def neg : LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.mk LaurentRel ⟨a.val, fun n => Q.neg (a.coeff n)⟩)
    (fun a b hab => Quot.sound fun k => by
      have hk := hab k
      unfold RawLaurent.coeffAt at hk ⊢
      if ha : a.val ≤ k then
        if hb : b.val ≤ k then
          simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [hk]
        else
          simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [hk]; exact q_neg_zero
      else
        if hb : b.val ≤ k then
          simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [← hk]; exact q_neg_zero.symm
        else
          simp only [ha, hb, ↓reduceIte])

theorem coeffAt_neg (f : LaurentQ) (k : Int) :
    (neg f).coeffAt k = Q.neg (f.coeffAt k) :=
  Quot.inductionOn f fun a => by
    unfold coeffAt neg RawLaurent.coeffAt
    if h : a.val ≤ k then simp [h]
    else simp [h]; exact q_neg_zero.symm

def sub (f g : LaurentQ) : LaurentQ := add f (neg g)

theorem coeffAt_sub (f g : LaurentQ) (k : Int) :
    (sub f g).coeffAt k = CoreRing.sub (f.coeffAt k) (g.coeffAt k) := by
  unfold sub; rw [coeffAt_add, coeffAt_neg]; rfl

theorem add_assoc (x y z : LaurentQ) : add (add x y) z = add x (add y z) :=
  ext fun k => by rw [coeffAt_add, coeffAt_add, coeffAt_add, coeffAt_add, Q.add_assoc]

theorem zero_add (x : LaurentQ) : add zero x = x :=
  ext fun k => by rw [coeffAt_add, coeffAt_zero, Q.zero_add]

theorem add_zero (x : LaurentQ) : add x zero = x :=
  ext fun k => by rw [coeffAt_add, coeffAt_zero, Q.add_zero]

theorem add_comm (x y : LaurentQ) : add x y = add y x :=
  ext fun k => by rw [coeffAt_add, coeffAt_add, Q.add_comm]

theorem add_right_neg (x : LaurentQ) : add x (neg x) = zero :=
  ext fun k => by rw [coeffAt_add, coeffAt_neg, coeffAt_zero, Q.add_comm, Q.add_left_neg]

theorem eq_of_sub_eq_zero {x y : LaurentQ} (h : sub x y = zero) : x = y :=
  ext fun k => by
    have hk := congrArg (fun f => f.coeffAt k) h
    rw [coeffAt_sub, coeffAt_zero] at hk
    exact CoreRing.eq_of_sub_eq_zero hk

/-- Scalar multiplication by `c ∈ Q`. -/
def smulQ (c : Q) : LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.mk LaurentRel ⟨a.val, fun n => Q.mul c (a.coeff n)⟩)
    (fun a b hab => Quot.sound fun k => by
      have hk := hab k
      unfold RawLaurent.coeffAt at hk ⊢
      if ha : a.val ≤ k then
        if hb : b.val ≤ k then simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [hk]
        else simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [hk]; exact q_mul_zero c
      else
        if hb : b.val ≤ k then simp only [ha, hb, ↓reduceIte] at hk ⊢; rw [← hk]; exact (q_mul_zero c).symm
        else simp only [ha, hb, ↓reduceIte])

theorem coeffAt_smulQ (c : Q) (f : LaurentQ) (k : Int) :
    (smulQ c f).coeffAt k = Q.mul c (f.coeffAt k) :=
  Quot.inductionOn f fun a => by
    unfold coeffAt smulQ RawLaurent.coeffAt
    if h : a.val ≤ k then simp [h]
    else simp [h]; exact (q_mul_zero c).symm

/-- Multiplication by `x^m` (`m : Int`), shifting coefficients: `(shiftX m f).at k = f.at (k - m)`. -/
def shiftX (m : Int) : LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.mk LaurentRel ⟨a.val + m, a.coeff⟩)
    (fun a b hab => Quot.sound fun k => by
      have hk := hab (k - m)
      unfold RawLaurent.coeffAt at hk ⊢
      have hiff : ∀ v : Int, (v + m ≤ k) ↔ (v ≤ k - m) := fun v =>
        ⟨fun h => Int.le_sub_right_of_add_le h, fun h => Int.add_le_of_le_sub_right h⟩
      have hsub : ∀ v : Int, k - (v + m) = k - m - v := fun v => by
        rw [int_sub_add, int_sub_right_comm]
      if ha : a.val + m ≤ k then
        have ha' : a.val ≤ k - m := (hiff a.val).mp ha
        if hb : b.val + m ≤ k then
          have hb' : b.val ≤ k - m := (hiff b.val).mp hb
          simp only [ha, hb, ↓reduceIte, hsub]
          simp only [ha', hb', ↓reduceIte] at hk
          exact hk
        else
          have hb' : ¬(b.val ≤ k - m) := fun h => hb ((hiff b.val).mpr h)
          simp only [ha, hb, ↓reduceIte, hsub]
          simp only [ha', hb', ↓reduceIte] at hk
          exact hk
      else
        have ha' : ¬(a.val ≤ k - m) := fun h => ha ((hiff a.val).mpr h)
        if hb : b.val + m ≤ k then
          have hb' : b.val ≤ k - m := (hiff b.val).mp hb
          simp only [ha, hb, ↓reduceIte, hsub]
          simp only [ha', hb', ↓reduceIte] at hk
          exact hk
        else
          simp only [ha, hb, ↓reduceIte])

theorem coeffAt_shiftX (m : Int) (f : LaurentQ) (k : Int) :
    (shiftX m f).coeffAt k = f.coeffAt (k - m) :=
  Quot.inductionOn f fun a => by
    unfold coeffAt shiftX RawLaurent.coeffAt
    have hiff : (a.val + m ≤ k) ↔ (a.val ≤ k - m) :=
      ⟨fun h => Int.le_sub_right_of_add_le h, fun h => Int.add_le_of_le_sub_right h⟩
    have hsub : k - (a.val + m) = k - m - a.val := by
      rw [int_sub_add, int_sub_right_comm]
    if h : a.val + m ≤ k then
      have h' : a.val ≤ k - m := hiff.mp h
      simp only [h, h', ↓reduceIte, hsub]
    else
      have h' : ¬(a.val ≤ k - m) := fun hh => h (hiff.mpr hh)
      simp only [h, h', ↓reduceIte]

theorem shiftX_add_val (m₁ m₂ : Int) (f : LaurentQ) :
    shiftX m₁ (shiftX m₂ f) = shiftX (m₁ + m₂) f :=
  ext fun k => by
    rw [coeffAt_shiftX, coeffAt_shiftX, coeffAt_shiftX, int_sub_add]

theorem shiftX_zero (f : LaurentQ) : shiftX 0 f = f :=
  ext fun k => by rw [coeffAt_shiftX, Int.sub_zero]

theorem shiftX_add (m : Int) (f g : LaurentQ) :
    shiftX m (add f g) = add (shiftX m f) (shiftX m g) :=
  ext fun k => by rw [coeffAt_shiftX, coeffAt_add, coeffAt_add, coeffAt_shiftX, coeffAt_shiftX]

theorem shiftX_smulQ (m : Int) (c : Q) (f : LaurentQ) :
    shiftX m (smulQ c f) = smulQ c (shiftX m f) :=
  ext fun k => by rw [coeffAt_shiftX, coeffAt_smulQ, coeffAt_smulQ, coeffAt_shiftX]

/-- Formal derivation `d/dx` on `Q((x))`: `(deriv f).at k = (k + 1) · f.at (k + 1)`. -/
private def derivRaw (a : RawLaurent) : RawLaurent :=
  ⟨a.val - 1, fun n => Q.mul (Q.ofInt (a.val + (n : Int))) (a.coeff n)⟩

private theorem coeffAt_derivRaw (a : RawLaurent) (k : Int) :
    (derivRaw a).coeffAt k = Q.mul (Q.ofInt (k + 1)) (a.coeffAt (k + 1)) := by
  unfold derivRaw RawLaurent.coeffAt
  have hiff : (a.val - 1 ≤ k) ↔ (a.val ≤ k + 1) :=
    ⟨fun h => Int.le_add_of_sub_right_le h, fun h => Int.sub_right_le_of_le_add h⟩
  if h : a.val - 1 ≤ k then
    have h' : a.val ≤ k + 1 := hiff.mp h
    have hsub : k - (a.val - 1) = k + 1 - a.val := int_sub_sub_one k a.val
    have hnonneg : 0 ≤ k + 1 - a.val := Int.sub_nonneg.mpr h'
    have htoNat : ((k + 1 - a.val).toNat : Int) = k + 1 - a.val := Int.toNat_of_nonneg hnonneg
    have harg : a.val + ((k + 1 - a.val).toNat : Int) = k + 1 := by
      rw [htoNat, int_add_sub_cancel]
    simp only [h, h', ↓reduceIte, hsub, harg]
  else
    have h' : ¬(a.val ≤ k + 1) := fun hh => h (hiff.mpr hh)
    simp only [h, h', ↓reduceIte]
    exact (q_mul_zero _).symm

def deriv : LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.mk LaurentRel (derivRaw a))
    (fun a b hab => Quot.sound fun k => by rw [coeffAt_derivRaw, coeffAt_derivRaw, hab (k + 1)])

theorem coeffAt_deriv (f : LaurentQ) (k : Int) :
    (deriv f).coeffAt k = Q.mul (Q.ofInt (k + 1)) (f.coeffAt (k + 1)) :=
  Quot.inductionOn f fun a => coeffAt_derivRaw a k

theorem deriv_zero : deriv zero = zero :=
  ext fun k => by rw [coeffAt_deriv, coeffAt_zero, coeffAt_zero, q_mul_zero]

theorem deriv_add (f g : LaurentQ) : deriv (add f g) = add (deriv f) (deriv g) :=
  ext fun k => by
    rw [coeffAt_deriv, coeffAt_add, coeffAt_add, coeffAt_deriv, coeffAt_deriv, Q.left_distrib]

theorem deriv_smulQ (c : Q) (f : LaurentQ) : deriv (smulQ c f) = smulQ c (deriv f) :=
  ext fun k => by
    rw [coeffAt_deriv, coeffAt_smulQ, coeffAt_smulQ, coeffAt_deriv,
        ← Q.mul_assoc, Q.mul_comm (Q.ofInt (k + 1)) c, Q.mul_assoc]

theorem deriv_shiftX_one (f : LaurentQ) :
    deriv (shiftX 1 f) = add f (shiftX 1 (deriv f)) :=
  ext fun k => by
    rw [coeffAt_deriv, coeffAt_shiftX, coeffAt_add, coeffAt_shiftX, coeffAt_deriv]
    rw [Int.add_sub_cancel, Int.sub_add_cancel]
    have hofInt : Q.ofInt (k + 1) = Q.add Q.one (Q.ofInt k) := by
      apply Q.eq_iff.mpr
      have hm := Q.add_num_den Q.one (Q.ofInt k)
      change (Q.ofInt (k + 1)).num * ((Q.add Q.one (Q.ofInt k)).den : Int) =
             (Q.add Q.one (Q.ofInt k)).num * ((Q.ofInt (k + 1)).den : Int)
      change (Q.add Q.one (Q.ofInt k)).num * ((1 * 1 : Nat) : Int) =
             ((1 : Int) * ((1 : Nat) : Int) + k * ((1 : Nat) : Int)) * ((Q.add Q.one (Q.ofInt k)).den : Int) at hm
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one] at hm
      change (k + 1) * ((Q.add Q.one (Q.ofInt k)).den : Int) =
             (Q.add Q.one (Q.ofInt k)).num * (1 : Int)
      rw [Int.mul_one, hm, Int.add_comm]
    rw [hofInt, Q.right_distrib, Q.one_mul]

-- ============================================================================
-- Section 2: Polynomial Action, Injectivity, and Constructive Polynomial Division
-- ============================================================================

def mulPolyList : List Q → LaurentQ → LaurentQ
  | [], _ => zero
  | a :: ps, f => add (smulQ a f) (shiftX 1 (mulPolyList ps f))

def mulPoly (p : Poly Q) (f : LaurentQ) : LaurentQ :=
  mulPolyList p.coeffs f

theorem mulPolyList_scons (a : Q) (ps : List Q) (f : LaurentQ) :
    mulPolyList (SkewList.scons a ps) f = add (smulQ a f) (shiftX 1 (mulPolyList ps f)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then
      subst ha
      have h0 : smulQ CoreRing.zero f = zero :=
        ext fun k => by rw [coeffAt_smulQ, coeffAt_zero]; exact q_zero_mul _
      have hs0 : shiftX 1 zero = zero :=
        ext fun k => by rw [coeffAt_shiftX, coeffAt_zero, coeffAt_zero]
      simp only [↓reduceIte, mulPolyList, h0, hs0, zero_add]
    else
      simp only [ha, ↓reduceIte, mulPolyList]
  | cons _ _ => rfl

theorem mulPolyList_zero (p : List Q) : mulPolyList p zero = zero := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    show add (smulQ a zero) (shiftX 1 (mulPolyList ps zero)) = zero
    rw [ih]
    exact ext fun k => by rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, coeffAt_zero, coeffAt_zero, q_mul_zero, Q.add_zero]

theorem mulPolyList_add_elem (p : List Q) (f g : LaurentQ) :
    mulPolyList p (add f g) = add (mulPolyList p f) (mulPolyList p g) := by
  induction p with
  | nil => exact (zero_add zero).symm
  | cons a ps ih =>
    show add (smulQ a (add f g)) (shiftX 1 (mulPolyList ps (add f g))) =
         add (add (smulQ a f) (shiftX 1 (mulPolyList ps f)))
             (add (smulQ a g) (shiftX 1 (mulPolyList ps g)))
    have hsm : smulQ a (add f g) = add (smulQ a f) (smulQ a g) :=
      ext fun k => by rw [coeffAt_smulQ, coeffAt_add, coeffAt_add, coeffAt_smulQ, coeffAt_smulQ, Q.left_distrib]
    rw [hsm, ih, shiftX_add]
    rw [add_assoc, ← add_assoc (smulQ a g), add_comm (smulQ a g), add_assoc, ← add_assoc]

theorem mulPolyList_add (p q : List Q) (f : LaurentQ) :
    mulPolyList (SkewList.add p q) f = add (mulPolyList p f) (mulPolyList q f) := by
  induction p generalizing q with
  | nil => exact (zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil => exact (add_zero _).symm
    | cons b qs =>
      show mulPolyList (SkewList.scons (Q.add a b) (SkewList.add ps qs)) f =
           add (add (smulQ a f) (shiftX 1 (mulPolyList ps f)))
               (add (smulQ b f) (shiftX 1 (mulPolyList qs f)))
      rw [mulPolyList_scons, ih, shiftX_add]
      have hsm : smulQ (Q.add a b) f = add (smulQ a f) (smulQ b f) :=
        ext fun k => by rw [coeffAt_smulQ, coeffAt_add, coeffAt_smulQ, coeffAt_smulQ, Q.right_distrib]
      rw [hsm, add_assoc, ← add_assoc (smulQ b f), add_comm (smulQ b f), add_assoc, ← add_assoc]

theorem mulPolyList_smul (c : Q) (p : List Q) (f : LaurentQ) :
    mulPolyList (SkewList.smul c p) f = smulQ c (mulPolyList p f) := by
  unfold SkewList.smul
  if hc : c = CoreRing.zero then
    subst hc
    simp only [↓reduceIte, mulPolyList]
    exact ext fun k => by rw [coeffAt_zero, coeffAt_smulQ]; exact (q_zero_mul _).symm
  else
    simp only [hc, ↓reduceIte]
    induction p with
    | nil =>
      exact ext fun k => by show zero.coeffAt k = (smulQ c zero).coeffAt k; rw [coeffAt_smulQ, coeffAt_zero]; exact (q_mul_zero c).symm
    | cons a ps ih =>
      show add (smulQ (Q.mul c a) f) (shiftX 1 (mulPolyList (ps.map (CoreRing.mul c)) f)) =
           smulQ c (add (smulQ a f) (shiftX 1 (mulPolyList ps f)))
      rw [ih]
      exact ext fun k => by
        rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, coeffAt_smulQ,
            coeffAt_smulQ, coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, Q.left_distrib, Q.mul_assoc]

theorem mulPolyList_mul (p q : List Q) (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) (f : LaurentQ) :
    mulPolyList (SkewList.mul (InjRingEndo.id Q) (SkewDeriv.zero _) p q) f =
    mulPolyList p (mulPolyList q f) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hmt : SkewList.mulT (InjRingEndo.id Q) (SkewDeriv.zero _) q = SkewList.scons Q.zero q :=
      Poly.mulT_eq_scons_zero hq
    show mulPolyList (SkewList.add (SkewList.smul a q)
           (SkewList.mul (InjRingEndo.id Q) (SkewDeriv.zero _) ps
             (SkewList.mulT (InjRingEndo.id Q) (SkewDeriv.zero _) q))) f =
         add (smulQ a (mulPolyList q f)) (shiftX 1 (mulPolyList ps (mulPolyList q f)))
    rw [mulPolyList_add, mulPolyList_smul, hmt, ih _ hps (SkewList.normalized_scons Q.zero hq)]
    congr 1
    have hsh : mulPolyList (SkewList.scons Q.zero q) f = shiftX 1 (mulPolyList q f) := by
      rw [mulPolyList_scons]
      have h0 : smulQ Q.zero f = zero :=
        ext fun k => by rw [coeffAt_smulQ, coeffAt_zero]; exact q_zero_mul _
      rw [h0, zero_add]
    rw [hsh]
    -- shiftX 1 commutes with mulPolyList ps
    have hcomm : ∀ (r : List Q) (g : LaurentQ), mulPolyList r (shiftX 1 g) = shiftX 1 (mulPolyList r g) := by
      intro r
      induction r with
      | nil => intro g; exact ext fun k => by show zero.coeffAt k = (shiftX 1 zero).coeffAt k; rw [coeffAt_shiftX, coeffAt_zero, coeffAt_zero]
      | cons x xs ihr =>
        intro g
        show add (smulQ x (shiftX 1 g)) (shiftX 1 (mulPolyList xs (shiftX 1 g))) =
             shiftX 1 (add (smulQ x g) (shiftX 1 (mulPolyList xs g)))
        rw [ihr g, shiftX_add, shiftX_smulQ]
    exact hcomm ps (mulPolyList q f)

theorem mulPoly_add (p q : Poly Q) (f : LaurentQ) :
    mulPoly (CoreRing.add p q) f = add (mulPoly p f) (mulPoly q f) :=
  mulPolyList_add p.coeffs q.coeffs f

theorem mulPoly_mul (p q : Poly Q) (f : LaurentQ) :
    mulPoly (CoreRing.mul p q) f = mulPoly p (mulPoly q f) :=
  mulPolyList_mul p.coeffs q.coeffs p.norm q.norm f

theorem mulPoly_one (f : LaurentQ) : mulPoly CoreRing.one f = f :=
  ext fun k => by
    show (add (smulQ Q.one f) (shiftX 1 zero)).coeffAt k = f.coeffAt k
    rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, coeffAt_zero, Q.one_mul, Q.add_zero]

theorem mulPoly_zero_poly (f : LaurentQ) : mulPoly CoreRing.zero f = zero := rfl

theorem mulPoly_zero_elem (p : Poly Q) : mulPoly p zero = zero :=
  mulPolyList_zero p.coeffs

theorem mulPoly_add_elem (p : Poly Q) (f g : LaurentQ) :
    mulPoly p (add f g) = add (mulPoly p f) (mulPoly p g) :=
  mulPolyList_add_elem p.coeffs f g

theorem mulPoly_neg_elem (p : Poly Q) (f : LaurentQ) :
    mulPoly p (neg f) = neg (mulPoly p f) := by
  have h : add (mulPoly p f) (mulPoly p (neg f)) = zero := by
    rw [← mulPoly_add_elem, add_right_neg, mulPoly_zero_elem]
  have h2 := congrArg (add (neg (mulPoly p f))) h
  rw [← add_assoc, add_comm (neg _) (mulPoly p f), add_right_neg, zero_add, add_zero] at h2
  exact h2

theorem deriv_mulPoly (p : Poly Q) (f : LaurentQ) :
    deriv (mulPoly p f) = add (mulPoly p (deriv f)) (mulPoly (Poly.deriv p) f) := by
  have hlist : ∀ (q : List Q) (g : LaurentQ),
      deriv (mulPolyList q g) = add (mulPolyList q (deriv g)) (mulPolyList (Poly.derivList q) g) := by
    intro q
    induction q with
    | nil => intro g; simp [mulPolyList, Poly.derivList, deriv_zero, zero_add]
    | cons a ps ih =>
      intro g
      show deriv (add (smulQ a g) (shiftX 1 (mulPolyList ps g))) =
           add (add (smulQ a (deriv g)) (shiftX 1 (mulPolyList ps (deriv g))))
               (mulPolyList (SkewList.add ps (SkewList.scons Q.zero (Poly.derivList ps))) g)
      rw [deriv_add, deriv_smulQ, deriv_shiftX_one, ih g, shiftX_add,
          mulPolyList_add, mulPolyList_scons]
      have h0 : smulQ Q.zero g = zero :=
        ext fun k => by rw [coeffAt_smulQ, coeffAt_zero]; exact q_zero_mul _
      rw [h0, zero_add]
      -- Rearrange 4 terms by associativity/commutativity of add
      exact ext fun k => by
        simp only [coeffAt_add]
        rw [← Q.add_assoc, ← Q.add_assoc, Q.add_assoc ((smulQ a (deriv g)).coeffAt k),
            Q.add_comm ((mulPolyList ps g).coeffAt k), ← Q.add_assoc, Q.add_assoc]
  exact hlist p.coeffs f

-- ---- Constructive factoring of a nonzero polynomial q = x^m · (c₀ + x · r) with c₀ ≠ 0 ----

private structure PolyUnitFactor (q : List Q) where
  m : Nat
  c0 : Q
  r : List Q
  c0_ne : c0 ≠ Q.zero
  eq_mul : ∀ f : LaurentQ,
    mulPolyList q f = shiftX (m : Int) (add (smulQ c0 f) (shiftX 1 (mulPolyList r f)))

private def factorPolyList : ∀ (q : List Q), SkewList.Normalized q → q ≠ [] → PolyUnitFactor q
  | [], _, hne => False.elim (hne rfl)
  | a :: ps, hq, _ =>
    if ha : a = Q.zero then
      have hps_ne : ps ≠ [] := by
        intro hnil
        rw [hnil] at hq
        exact hq ha
      let recF := factorPolyList ps (SkewList.normalized_tail hq) hps_ne
      ⟨recF.m + 1, recF.c0, recF.r, recF.c0_ne, fun f => by
        show add (smulQ a f) (shiftX 1 (mulPolyList ps f)) = _
        have h0 : smulQ a f = zero := by
          rw [ha]; exact ext fun k => by rw [coeffAt_smulQ, coeffAt_zero]; exact q_zero_mul _
        rw [h0, zero_add, recF.eq_mul f, shiftX_add_val]
        have hm : (1 : Int) + (recF.m : Int) = ((recF.m + 1 : Nat) : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_comm]
        rw [hm]⟩
    else
      ⟨0, a, ps, ha, fun f => by
        show add (smulQ a f) (shiftX 1 (mulPolyList ps f)) = shiftX 0 _
        rw [shiftX_zero]⟩

private theorem coeffAt_mulPolyList_zero_of_lt (r : List Q) (f : LaurentQ) (k₀ : Int)
    (hf : ∀ j : Int, j < k₀ → f.coeffAt j = Q.zero) :
    ∀ k : Int, k < k₀ → (mulPolyList r f).coeffAt k = Q.zero := by
  induction r with
  | nil => intro k _; exact coeffAt_zero k
  | cons a ps ih =>
    intro k hk
    show (add (smulQ a f) (shiftX 1 (mulPolyList ps f))).coeffAt k = Q.zero
    rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, hf k hk, q_mul_zero, Q.zero_add]
    have hkm : k - 1 < k₀ := Int.lt_trans (Int.sub_lt_self k (by decide : (0 : Int) < 1)) hk
    exact ih (k - 1) hkm

/-- Injectivity of multiplication by any nonzero polynomial on `Q((x))`. -/
theorem mulPoly_injective {q : Poly Q} (hq : q ≠ SkewPoly.zero) {f g : LaurentQ}
    (h : mulPoly q f = mulPoly q g) : f = g := by
  apply eq_of_sub_eq_zero
  let h0 : mulPoly q (sub f g) = zero := by
    unfold sub
    rw [mulPoly_add_elem, mulPoly_neg_elem, h, add_right_neg]
  let fac := factorPolyList q.coeffs q.norm (SkewPoly.ne_zero_iff.mp hq)
  have hunit : add (smulQ fac.c0 (sub f g)) (shiftX 1 (mulPolyList fac.r (sub f g))) = zero := by
    have h1 := fac.eq_mul (sub f g)
    have h0' : mulPolyList q.coeffs (sub f g) = zero := h0
    rw [h0'] at h1
    have h2 := congrArg (shiftX (-(fac.m : Int))) h1.symm
    have hneg_add : -(fac.m : Int) + (fac.m : Int) = 0 := Int.add_left_neg (fac.m : Int)
    rw [shiftX_add_val, hneg_add, shiftX_zero] at h2
    exact h2.trans (ext fun k => by rw [coeffAt_shiftX, coeffAt_zero, coeffAt_zero])
  -- Prove sub f g = zero by strong induction on RawLaurent representative
  refine Quot.inductionOn (sub f g) (fun a hu => ?_) hunit
  -- Strong induction: ∀ n, a.coeffAt (a.val + n) = 0
  have hstrong : ∀ (N : Nat) (n : Nat), n < N → a.coeffAt (a.val + (n : Int)) = Q.zero := by
    intro N
    induction N with
    | zero => intro _ hn; cases hn
    | succ M ih =>
      intro n hn
      have hbelow : ∀ j : Int, j < a.val + (n : Int) → LaurentQ.coeffAt (Quot.mk LaurentRel a) j = Q.zero := by
        intro j hj
        if hv : a.val ≤ j then
          let m := (j - a.val).toNat
          have hm_eq : a.val + (m : Int) = j := by
            have hnn : 0 ≤ j - a.val := Int.sub_nonneg.mpr hv
            rw [Int.toNat_of_nonneg hnn, int_add_sub_cancel]
          have hm_lt_n : m < n := by
            have hlt : (m : Int) < (n : Int) := by
              have := hj
              rw [← hm_eq] at this
              exact Int.lt_of_add_lt_add_left this
            exact Int.ofNat_lt.mp hlt
          rw [← hm_eq]
          exact ih m (Nat.lt_of_lt_of_le hm_lt_n (Nat.le_of_lt_succ hn))
        else
          exact a.coeffAt_of_lt (Int.lt_of_not_ge hv)
      have htail : (mulPolyList fac.r (Quot.mk LaurentRel a)).coeffAt (a.val + (n : Int) - 1) = Q.zero :=
        coeffAt_mulPolyList_zero_of_lt fac.r (Quot.mk LaurentRel a) (a.val + (n : Int)) hbelow
          (a.val + (n : Int) - 1) (Int.sub_lt_self _ (by decide : (0 : Int) < 1))
      have hcoeff := congrArg (fun x => x.coeffAt (a.val + (n : Int))) hu
      rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX, coeffAt_zero, htail, Q.add_zero] at hcoeff
      change Q.mul fac.c0 (a.coeffAt (a.val + (n : Int))) = Q.zero at hcoeff
      have hmul0 : Q.mul (Q.inv fac.c0) (Q.mul fac.c0 (a.coeffAt (a.val + (n : Int)))) = Q.zero := by
        rw [hcoeff]; exact q_mul_zero _
      rw [← Q.mul_assoc, Q.inv_mul_cancel fac.c0_ne, Q.one_mul] at hmul0
      exact hmul0
  exact ext fun k => by
    rw [coeffAt_zero]
    if hv : a.val ≤ k then
      let n := (k - a.val).toNat
      have hne : a.val + (n : Int) = k := by
        rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr hv), int_add_sub_cancel]
      rw [← hne]
      exact hstrong (n + 1) n (Nat.lt_succ_self n)
    else
      exact a.coeffAt_of_lt (Int.lt_of_not_ge hv)

-- ---- Constructive division of a Laurent series by a unit polynomial (c₀ + x · r) ----

private def convTail (n : Nat) (b : Nat → Q) : List Q → Nat → Q
  | [], _ => Q.zero
  | c :: cs, j =>
    let head := if j + 1 ≤ n then Q.mul c (b (n - (j + 1))) else Q.zero
    Q.add head (convTail n b cs (j + 1))

private theorem convTail_congr (n : Nat) (b₁ b₂ : Nat → Q)
    (h : ∀ m : Nat, m < n → b₁ m = b₂ m) (r : List Q) (j : Nat) :
    convTail n b₁ r j = convTail n b₂ r j := by
  induction r generalizing j with
  | nil => rfl
  | cons c cs ih =>
    unfold convTail
    have h1 : (if j + 1 ≤ n then Q.mul c (b₁ (n - (j + 1))) else Q.zero) =
              (if j + 1 ≤ n then Q.mul c (b₂ (n - (j + 1))) else Q.zero) := by
      if hle : j + 1 ≤ n then
        have hlt : n - (j + 1) < n := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos j) hle) (Nat.succ_pos j)
        simp only [hle, ↓reduceIte, h _ hlt]
      else
        simp only [hle, ↓reduceIte]
    rw [h1, ih (j + 1)]

private def divUnitCoeffAux (c0 : Q) (r : List Q) (a : Nat → Q) : Nat → Nat → Q
  | 0, _ => Q.zero
  | fuel + 1, n => Q.mul (Q.inv c0) (CoreRing.sub (a n) (convTail n (divUnitCoeffAux c0 r a fuel) r 0))

private theorem divUnitCoeffAux_indep (c0 : Q) (r : List Q) (a : Nat → Q) :
    ∀ (f₁ f₂ n : Nat), n < f₁ → n < f₂ →
      divUnitCoeffAux c0 r a f₁ n = divUnitCoeffAux c0 r a f₂ n := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ h1 _; cases h1
  | succ k₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero => cases h2
    | succ k₂ =>
      unfold divUnitCoeffAux
      congr 1; congr 1
      apply convTail_congr
      intro m hm
      have hm1 : m < k₁ := Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ h1)
      have hm2 : m < k₂ := Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ h2)
      exact ih k₂ m hm1 hm2

private def divUnitCoeff (c0 : Q) (r : List Q) (a : Nat → Q) (n : Nat) : Q :=
  divUnitCoeffAux c0 r a (n + 1) n

private theorem divUnitCoeff_unfold (c0 : Q) (r : List Q) (a : Nat → Q) (n : Nat) :
    divUnitCoeff c0 r a n =
    Q.mul (Q.inv c0) (CoreRing.sub (a n) (convTail n (divUnitCoeff c0 r a) r 0)) := by
  unfold divUnitCoeff
  unfold divUnitCoeffAux
  congr 1; congr 1
  apply convTail_congr
  intro m hm
  exact divUnitCoeffAux_indep c0 r a n (m + 1) m hm (Nat.lt_succ_self m)

private theorem coeffAt_mulPolyList_raw (r : List Q) (v : Int) (b : Nat → Q) (n j : Nat) :
    (mulPolyList r (Quot.mk LaurentRel ⟨v, b⟩)).coeffAt (v + (n : Int) - ((j + 1 : Nat) : Int)) =
    convTail n b r j := by
  induction r generalizing j with
  | nil => exact coeffAt_zero _
  | cons c cs ih =>
    show (add (smulQ c (Quot.mk LaurentRel ⟨v, b⟩))
           (shiftX 1 (mulPolyList cs (Quot.mk LaurentRel ⟨v, b⟩)))).coeffAt (v + (n : Int) - ((j + 1 : Nat) : Int)) =
         Q.add (if j + 1 ≤ n then Q.mul c (b (n - (j + 1))) else Q.zero)
           (convTail n b cs (j + 1))
    rw [coeffAt_add, coeffAt_smulQ, coeffAt_shiftX]
    congr 1
    · change Q.mul c ((⟨v, b⟩ : RawLaurent).coeffAt (v + (n : Int) - ((j + 1 : Nat) : Int))) = _
      unfold RawLaurent.coeffAt
      if h : j + 1 ≤ n then
        have hle : v ≤ v + (n : Int) - ((j + 1 : Nat) : Int) := by
          have h1 : ((j + 1 : Nat) : Int) ≤ (n : Int) := Int.ofNat_le.mpr h
          have h2 : 0 ≤ (n : Int) - ((j + 1 : Nat) : Int) := Int.sub_nonneg.mpr h1
          rw [Int.add_sub_assoc]
          exact Int.le_add_of_nonneg_right h2
        have hsub : (v + (n : Int) - ((j + 1 : Nat) : Int) - v).toNat = n - (j + 1) := by
          rw [Int.add_sub_assoc, Int.add_comm v, Int.add_sub_cancel]
          have : (n : Int) - ((j + 1 : Nat) : Int) = ((n - (j + 1) : Nat) : Int) :=
            (Int.ofNat_sub h).symm
          rw [this]; exact Int.toNat_natCast _
        simp only [hle, h, ↓reduceIte, hsub]
      else
        have hnot : ¬(v ≤ v + (n : Int) - ((j + 1 : Nat) : Int)) := by
          intro hle
          rw [Int.add_sub_assoc] at hle
          have h0 : 0 ≤ (n : Int) - ((j + 1 : Nat) : Int) := Int.le_of_add_le_add_left (by rw [Int.add_zero]; exact hle)
          have h1 : ((j + 1 : Nat) : Int) ≤ (n : Int) := Int.sub_nonneg.mp h0
          exact h (Int.ofNat_le.mp h1)
        simp only [hnot, h, ↓reduceIte, q_mul_zero]
    · have hsub : v + (n : Int) - ((j + 1 : Nat) : Int) - 1 = v + (n : Int) - ((j + 1 + 1 : Nat) : Int) := by
        rw [Int.natCast_add (j + 1) 1, Int.natCast_one, int_sub_add]
      rw [hsub]
      exact ih (j + 1)

private def divRaw (q : Poly Q) (hq : q ≠ SkewPoly.zero) (a : RawLaurent) : RawLaurent :=
  let fac := factorPolyList q.coeffs q.norm (SkewPoly.ne_zero_iff.mp hq)
  ⟨a.val - (fac.m : Int), divUnitCoeff fac.c0 fac.r a.coeff⟩

private theorem mulPoly_divRaw (q : Poly Q) (hq : q ≠ SkewPoly.zero) (a : RawLaurent) :
    mulPoly q (Quot.mk LaurentRel (divRaw q hq a)) = Quot.mk LaurentRel a := by
  let fac := factorPolyList q.coeffs q.norm (SkewPoly.ne_zero_iff.mp hq)
  let b := divUnitCoeff fac.c0 fac.r a.coeff
  show mulPolyList q.coeffs (Quot.mk LaurentRel ⟨a.val - (fac.m : Int), b⟩) = Quot.mk LaurentRel a
  rw [fac.eq_mul]
  -- shiftX fac.m (add (smulQ c0 ⟨a.val - m, b⟩) (shiftX 1 (mulPolyList r ⟨a.val - m, b⟩))) = ⟨a.val, a.coeff⟩
  apply ext
  intro k
  rw [coeffAt_shiftX, coeffAt_add, coeffAt_smulQ, coeffAt_shiftX]
  if hv : a.val ≤ k then
    let n := (k - a.val).toNat
    have hn_eq : a.val + (n : Int) = k := by
      rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr hv), int_add_sub_cancel]
    have hkm : k - (fac.m : Int) = (a.val - (fac.m : Int)) + (n : Int) := by
      rw [← hn_eq, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (n : Int), ← Int.add_assoc]
    have hkm1 : k - (fac.m : Int) - 1 = (a.val - (fac.m : Int)) + (n : Int) - ((0 + 1 : Nat) : Int) := by
      rw [hkm]; rfl
    rw [hkm1, coeffAt_mulPolyList_raw fac.r (a.val - (fac.m : Int)) b n 0]
    rw [hkm]
    have hbat : LaurentQ.coeffAt (Quot.mk LaurentRel ⟨a.val - (fac.m : Int), b⟩) ((a.val - (fac.m : Int)) + (n : Int)) = b n :=
      RawLaurent.coeffAt_add_nat ⟨a.val - (fac.m : Int), b⟩ n
    have haat : LaurentQ.coeffAt (Quot.mk LaurentRel a) k = a.coeff n := by
      rw [← hn_eq]; exact RawLaurent.coeffAt_add_nat a n
    rw [hbat, haat]
    show Q.add (Q.mul fac.c0 (divUnitCoeff fac.c0 fac.r a.coeff n))
           (convTail n (divUnitCoeff fac.c0 fac.r a.coeff) fac.r 0) = a.coeff n
    rw [divUnitCoeff_unfold, ← Q.mul_assoc, Q.mul_inv_cancel fac.c0_ne, Q.one_mul]
    show Q.add (Q.add (a.coeff n) (Q.neg (convTail n (divUnitCoeff fac.c0 fac.r a.coeff) fac.r 0)))
           (convTail n (divUnitCoeff fac.c0 fac.r a.coeff) fac.r 0) = a.coeff n
    rw [Q.add_assoc, Q.add_left_neg, Q.add_zero]
  else
    have hlt : k < a.val := Int.lt_of_not_ge hv
    have hlt_m : k - (fac.m : Int) < a.val - (fac.m : Int) := Int.sub_lt_sub_right hlt (fac.m : Int)
    have hlt_m1 : k - (fac.m : Int) - 1 < a.val - (fac.m : Int) :=
      Int.lt_trans (Int.sub_lt_self _ (by decide : (0 : Int) < 1)) hlt_m
    have hb0 : LaurentQ.coeffAt (Quot.mk LaurentRel ⟨a.val - (fac.m : Int), b⟩) (k - (fac.m : Int)) = Q.zero :=
      RawLaurent.coeffAt_of_lt ⟨a.val - (fac.m : Int), b⟩ hlt_m
    have ha0 : LaurentQ.coeffAt (Quot.mk LaurentRel a) k = Q.zero := a.coeffAt_of_lt hlt
    have hr0 : (mulPolyList fac.r (Quot.mk LaurentRel ⟨a.val - (fac.m : Int), b⟩)).coeffAt (k - (fac.m : Int) - 1) = Q.zero :=
      coeffAt_mulPolyList_zero_of_lt fac.r _ (a.val - (fac.m : Int))
        (fun j hj => by change RawLaurent.coeffAt ⟨a.val - (fac.m : Int), b⟩ j = Q.zero; exact RawLaurent.coeffAt_of_lt ⟨a.val - (fac.m : Int), b⟩ hj) _ hlt_m1
    rw [hb0, hr0, ha0, q_mul_zero, Q.add_zero]

/-- Constructive division of any `f ∈ Q((x))` by any nonzero polynomial `q ∈ Q[x]`. -/
def divPoly (q : Poly Q) (hq : q ≠ SkewPoly.zero) : LaurentQ → LaurentQ :=
  Quot.lift (fun a => Quot.mk LaurentRel (divRaw q hq a))
    (fun a b hab => mulPoly_injective hq (by
      rw [mulPoly_divRaw q hq a, mulPoly_divRaw q hq b]
      exact Quot.sound hab))

theorem mulPoly_divPoly (q : Poly Q) (hq : q ≠ SkewPoly.zero) (f : LaurentQ) :
    mulPoly q (divPoly q hq f) = f :=
  Quot.inductionOn f fun a => mulPoly_divRaw q hq a

-- ============================================================================
-- Section 3: RatFunc Q Action on LaurentQ and Concrete Q(x)⟨D⟩ OreAction
-- ============================================================================


/-- Action of `r = p / q ∈ Q(x)` on `f ∈ Q((x))` via `divPoly q (mulPoly p f)`. -/
def smulRF (r : RatFunc Q) (f : LaurentQ) : LaurentQ :=
  Quot.lift (fun a => divPoly a.den a.den_ne (mulPoly a.num f))
    (fun a b hab => by
      have hden : CoreRing.mul a.den b.den ≠ SkewPoly.zero :=
        SkewPoly.mul_ne_zero a.den_ne b.den_ne
      apply mulPoly_injective hden
      have hL : mulPoly (CoreRing.mul a.den b.den) (divPoly a.den a.den_ne (mulPoly a.num f)) =
                mulPoly (CoreRing.mul b.den a.num) f := by
        rw [CoreCommRing.mul_comm a.den b.den, mulPoly_mul, mulPoly_divPoly, ← mulPoly_mul]
      have hR : mulPoly (CoreRing.mul a.den b.den) (divPoly b.den b.den_ne (mulPoly b.num f)) =
                mulPoly (CoreRing.mul a.den b.num) f := by
        rw [mulPoly_mul, mulPoly_divPoly, ← mulPoly_mul]
      rw [hL, hR, CoreCommRing.mul_comm b.den a.num, CoreCommRing.mul_comm a.den b.num]
      exact congrArg (fun p => mulPoly p f) hab) r

theorem smulRF_zero_elem (r : RatFunc Q) : smulRF r zero = zero :=
  Quot.inductionOn r fun a =>
    mulPoly_injective a.den_ne (by
      show mulPoly a.den (divPoly a.den a.den_ne (mulPoly a.num zero)) = mulPoly a.den zero
      rw [mulPoly_divPoly, mulPoly_zero_elem, mulPoly_zero_elem])

theorem zero_smulRF (f : LaurentQ) : smulRF RatFunc.zero f = zero :=
  mulPoly_injective (poly_one_ne_zero) (by
    show mulPoly CoreRing.one (divPoly CoreRing.one _ (mulPoly CoreRing.zero f)) = mulPoly CoreRing.one zero
    rw [mulPoly_divPoly, mulPoly_zero_poly, mulPoly_zero_elem])

theorem one_smulRF (f : LaurentQ) : smulRF RatFunc.one f = f :=
  mulPoly_injective (poly_one_ne_zero) (by
    show mulPoly CoreRing.one (divPoly CoreRing.one _ (mulPoly CoreRing.one f)) = mulPoly CoreRing.one f
    rw [mulPoly_divPoly])

theorem smulRF_add (r : RatFunc Q) (f g : LaurentQ) :
    smulRF r (add f g) = add (smulRF r f) (smulRF r g) :=
  Quot.inductionOn r fun a =>
    mulPoly_injective a.den_ne (by
      show mulPoly a.den (divPoly a.den a.den_ne (mulPoly a.num (add f g))) =
           mulPoly a.den (add (divPoly a.den a.den_ne (mulPoly a.num f))
                              (divPoly a.den a.den_ne (mulPoly a.num g)))
      rw [mulPoly_divPoly, mulPoly_add_elem, mulPoly_add_elem, mulPoly_divPoly, mulPoly_divPoly])

theorem add_smulRF (r₁ r₂ : RatFunc Q) (f : LaurentQ) :
    smulRF (RatFunc.add r₁ r₂) f = add (smulRF r₁ f) (smulRF r₂ f) :=
  Quot.inductionOn r₁ fun a => Quot.inductionOn r₂ fun b =>
    mulPoly_injective (SkewPoly.mul_ne_zero a.den_ne b.den_ne) (by
      change mulPoly (CoreRing.mul a.den b.den)
             (divPoly (CoreRing.mul a.den b.den) (SkewPoly.mul_ne_zero a.den_ne b.den_ne)
               (mulPoly (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den)) f)) =
           mulPoly (CoreRing.mul a.den b.den)
             (add (divPoly a.den a.den_ne (mulPoly a.num f))
                  (divPoly b.den b.den_ne (mulPoly b.num f)))
      rw [mulPoly_divPoly, mulPoly_add, mulPoly_add_elem]
      congr 1
      · rw [CoreCommRing.mul_comm a.den b.den]
        have h1 : mulPoly (CoreRing.mul b.den a.den) (divPoly a.den a.den_ne (mulPoly a.num f)) =
                  mulPoly b.den (mulPoly a.num f) := by rw [mulPoly_mul, mulPoly_divPoly]
        rw [h1, ← mulPoly_mul, CoreCommRing.mul_comm b.den a.num]
      · have h2 : mulPoly (CoreRing.mul a.den b.den) (divPoly b.den b.den_ne (mulPoly b.num f)) =
                  mulPoly a.den (mulPoly b.num f) := by rw [mulPoly_mul, mulPoly_divPoly]
        rw [h2, ← mulPoly_mul, CoreCommRing.mul_comm a.den b.num])

theorem mul_smulRF (r₁ r₂ : RatFunc Q) (f : LaurentQ) :
    smulRF (RatFunc.mul r₁ r₂) f = smulRF r₁ (smulRF r₂ f) :=
  Quot.inductionOn r₁ fun a => Quot.inductionOn r₂ fun b =>
    mulPoly_injective (SkewPoly.mul_ne_zero a.den_ne b.den_ne) (by
      change mulPoly (CoreRing.mul a.den b.den)
             (divPoly (CoreRing.mul a.den b.den) (SkewPoly.mul_ne_zero a.den_ne b.den_ne)
               (mulPoly (CoreRing.mul a.num b.num) f)) =
           mulPoly (CoreRing.mul a.den b.den)
             (divPoly a.den a.den_ne (mulPoly a.num (divPoly b.den b.den_ne (mulPoly b.num f))))
      rw [mulPoly_divPoly, CoreCommRing.mul_comm a.den b.den]
      have h1 : mulPoly (CoreRing.mul b.den a.den) (divPoly a.den a.den_ne (mulPoly a.num (divPoly b.den b.den_ne (mulPoly b.num f)))) =
                mulPoly b.den (mulPoly a.num (divPoly b.den b.den_ne (mulPoly b.num f))) := by rw [mulPoly_mul, mulPoly_divPoly]
      rw [h1, ← mulPoly_mul, CoreCommRing.mul_comm b.den a.num]
      have h2 : mulPoly (CoreRing.mul a.num b.den) (divPoly b.den b.den_ne (mulPoly b.num f)) =
                mulPoly a.num (mulPoly b.num f) := by rw [mulPoly_mul, mulPoly_divPoly]
      rw [h2, ← mulPoly_mul])

theorem deriv_smulRF (r : RatFunc Q) (f : LaurentQ) :
    deriv (smulRF r f) = add (smulRF r (deriv f)) (smulRF (RatFunc.deriv.toFun r) f) :=
  Quot.inductionOn r fun a => by
    have hq2 : CoreRing.mul a.den a.den ≠ SkewPoly.zero := SkewPoly.mul_ne_zero a.den_ne a.den_ne
    apply mulPoly_injective hq2
    let g := divPoly a.den a.den_ne (mulPoly a.num f)
    have hqg : mulPoly a.den g = mulPoly a.num f := mulPoly_divPoly a.den a.den_ne (mulPoly a.num f)
    -- Differentiate q * g = p * f:  q * g' + q' * g = p * f' + p' * f
    -- Multiply by q:  q^2 * g' + q' * (q * g) = q * (p * f') + q * (p' * f)
    -- i.e. q^2 * g' + (p * q') * f = q * (p * f') + (p' * q) * f
    -- RHS * q^2 = q * (p * f') + (p' * q - p * q') * f!
    have hd := congrArg deriv hqg
    rw [deriv_mulPoly, deriv_mulPoly] at hd
    have hqd := congrArg (mulPoly a.den) hd
    rw [mulPoly_add_elem, mulPoly_add_elem, ← mulPoly_mul, ← mulPoly_mul] at hqd
    have hmid : mulPoly (CoreRing.mul a.den (Poly.deriv a.den)) g =
                mulPoly (CoreRing.mul a.num (Poly.deriv a.den)) f := by
      rw [CoreCommRing.mul_comm a.den (Poly.deriv a.den), mulPoly_mul, hqg, ← mulPoly_mul,
          CoreCommRing.mul_comm (Poly.deriv a.den) a.num]
    rw [hmid] at hqd
    -- Now solve for mulPoly (a.den * a.den) (deriv g)
    have hL : mulPoly (CoreRing.mul a.den a.den) (deriv g) =
              add (mulPoly a.den (mulPoly a.num (deriv f)))
                (sub (mulPoly a.den (mulPoly (Poly.deriv a.num) f))
                     (mulPoly (CoreRing.mul a.num (Poly.deriv a.den)) f)) := by
      have h1 := congrArg (fun x => sub x (mulPoly (CoreRing.mul a.num (Poly.deriv a.den)) f)) hqd
      unfold sub at h1 ⊢
      rw [add_assoc, add_right_neg, add_zero, add_assoc] at h1
      exact h1
    change mulPoly (CoreRing.mul a.den a.den) (deriv g) =
           mulPoly (CoreRing.mul a.den a.den)
             (add (divPoly a.den a.den_ne (mulPoly a.num (deriv f)))
                  (divPoly (CoreRing.mul a.den a.den) hq2
                    (mulPoly (CoreRing.sub (CoreRing.mul (Poly.deriv a.num) a.den)
                                           (CoreRing.mul a.num (Poly.deriv a.den))) f)))
    rw [mulPoly_add_elem, mulPoly_divPoly, hL]
    congr 1
    · rw [mulPoly_mul, mulPoly_divPoly]
    · unfold CoreRing.sub sub
      rw [mulPoly_add, ← mulPoly_mul, CoreCommRing.mul_comm a.den (Poly.deriv a.num)]
      congr 1
      have hneg_p : ∀ (p : Poly Q), mulPoly (CoreRing.neg p) f = neg (mulPoly p f) := by
        intro p
        have h0 : add (mulPoly p f) (mulPoly (CoreRing.neg p) f) = zero := by
          rw [← mulPoly_add, CoreRing.add_right_neg, mulPoly_zero_poly]
        have h1 := congrArg (add (neg (mulPoly p f))) h0
        rw [← add_assoc, add_comm (neg _) (mulPoly p f), add_right_neg, zero_add, add_zero] at h1
        exact h1
      exact (hneg_p _).symm

/-- `LaurentQ = Q((x))` as a `SkewModule (id Q(x)) (d/dx)`. -/
def diffModule : SkewModule (InjRingEndo.id (RatFunc Q)) RatFunc.deriv LaurentQ where
  mzero := zero
  madd := add
  smul := smulRF
  top := deriv
  madd_assoc := add_assoc
  mzero_add := zero_add
  madd_zero := add_zero
  madd_comm := add_comm
  smul_zero := smulRF_zero_elem
  zero_smul := zero_smulRF
  one_smul := one_smulRF
  smul_add := smulRF_add
  add_smul := add_smulRF
  mul_smul := mul_smulRF
  top_zero := deriv_zero
  top_add := deriv_add
  top_smul := deriv_smulRF

end LaurentQ

/-- Concrete `CorePushforward.OreAction` of `Q(x)⟨D⟩` on formal Laurent series `Q((x))`. -/
def diffOpLaurentAction : CorePushforward.OreAction diffOpLeftOre LaurentQ :=
  SkewPoly.toOreAction LaurentQ.diffModule

-- ============================================================================
-- Section 4: Meromorphic Seed exp(x) / x ∈ Q((x)) (with Simple Pole at x = 0)
-- ============================================================================

namespace LaurentSeeds

/-- The meromorphic Laurent series `exp(x) / x = ∑_{n ≥ 0} (1 / n!) · x^{n - 1} ∈ Q((x))`. -/
def expDivX : LaurentQ :=
  Quot.mk LaurentRel ⟨-1, FPS.expFPS⟩

/-- `expDivX` has a genuine simple pole at `x = 0`: residue `(exp(x)/x).at (-1) = 1 ≠ 0`. -/
theorem expDivX_pole : expDivX.coeffAt (-1) = Q.one := by
  show (if (-1 : Int) ≤ -1 then FPS.expFPS ((-1 : Int) - -1).toNat else Q.zero) = Q.one
  decide

/-- `L_expDivX = x · D + (1 - x) ∈ Q(x)⟨D⟩`. -/
def L_expDivX : DiffOpQ :=
  ⟨[RatFunc.add RatFunc.one (RatFunc.neg RatFunc.var), RatFunc.var],
   by
     intro h
     have hrel := RatFunc.mk_eq_iff.mp h
     change CoreRing.mul (SkewPoly.X : Poly Q) CoreRing.one =
            CoreRing.mul (CoreRing.zero : Poly Q) CoreRing.one at hrel
     rw [CoreRing.mul_one, CoreRing.zero_mul] at hrel
     have hc := congrArg SkewPoly.coeffs hrel
     cases hc⟩

theorem L_expDivX_ne_zero : L_expDivX ≠ diffOpLeftOre.zero := by
  intro h; have hc := congrArg SkewPoly.coeffs h; cases hc

/-- Exact formal proof that `(x · D + (1 - x)) (exp(x) / x) = 0` in `Q((x))`. -/
theorem L_expDivX_annihilates_expDivX :
    diffOpLaurentAction.eval L_expDivX expDivX = LaurentQ.zero := by
  -- Evaluate L_expDivX on expDivX: smulRF (1 - x) expDivX + smulRF x (deriv expDivX) = 0
  have hsmul_poly : ∀ (p : Poly Q) (f : LaurentQ),
      LaurentQ.smulRF (RatFunc.ofPoly p) f = LaurentQ.mulPoly p f := fun p f =>
    LaurentQ.mulPoly_injective (LeftOreDomain.zero_ne_one.symm : (CoreRing.one : Poly Q) ≠ SkewPoly.zero) (by
      show LaurentQ.mulPoly CoreRing.one (LaurentQ.divPoly CoreRing.one _ (LaurentQ.mulPoly p f)) =
           LaurentQ.mulPoly CoreRing.one (LaurentQ.mulPoly p f)
      rw [LaurentQ.mulPoly_divPoly, LaurentQ.mulPoly_one])
  have hx_mul : ∀ f : LaurentQ, LaurentQ.smulRF RatFunc.var f = LaurentQ.shiftX 1 f := by
    intro f
    rw [RatFunc.var, hsmul_poly]
    show LaurentQ.add (LaurentQ.smulQ Q.zero f)
           (LaurentQ.shiftX 1 (LaurentQ.add (LaurentQ.smulQ Q.one f) (LaurentQ.shiftX 1 LaurentQ.zero))) =
         LaurentQ.shiftX 1 f
    exact LaurentQ.ext fun k => by
      have hzm : Q.mul Q.zero (f.coeffAt k) = Q.zero := CoreRing.zero_mul _
      rw [LaurentQ.coeffAt_add, LaurentQ.coeffAt_smulQ, LaurentQ.coeffAt_shiftX,
          LaurentQ.coeffAt_add, LaurentQ.coeffAt_smulQ, LaurentQ.coeffAt_shiftX,
          LaurentQ.coeffAt_zero, LaurentQ.coeffAt_shiftX, hzm, Q.one_mul, Q.zero_add, Q.add_zero]
  show LaurentQ.add (LaurentQ.smulRF (RatFunc.add RatFunc.one (RatFunc.neg RatFunc.var)) expDivX)
         (LaurentQ.add (LaurentQ.smulRF RatFunc.var (LaurentQ.deriv expDivX)) LaurentQ.zero) =
       LaurentQ.zero
  rw [LaurentQ.add_zero, LaurentQ.add_smulRF, LaurentQ.one_smulRF, hx_mul]
  -- smulRF (neg var) expDivX = neg (shiftX 1 expDivX)
  have hneg_var : LaurentQ.smulRF (RatFunc.neg RatFunc.var) expDivX =
                  LaurentQ.neg (LaurentQ.shiftX 1 expDivX) := by
    have h0 : LaurentQ.add (LaurentQ.smulRF RatFunc.var expDivX)
                (LaurentQ.smulRF (RatFunc.neg RatFunc.var) expDivX) = LaurentQ.zero := by
      have h0' : RatFunc.add (RatFunc.var : RatFunc Q) (RatFunc.neg RatFunc.var) = RatFunc.zero := CoreRing.add_right_neg (RatFunc.var : RatFunc Q)
      rw [← LaurentQ.add_smulRF, h0', LaurentQ.zero_smulRF]
    rw [hx_mul] at h0
    have h1 := congrArg (LaurentQ.add (LaurentQ.neg (LaurentQ.shiftX 1 expDivX))) h0
    rw [← LaurentQ.add_assoc, LaurentQ.add_comm (LaurentQ.neg _) (LaurentQ.shiftX 1 expDivX),
        LaurentQ.add_right_neg, LaurentQ.zero_add, LaurentQ.add_zero] at h1
    exact h1
  rw [hneg_var]
  -- Now check coeffAt k = 0 for every k : Int!
  apply LaurentQ.ext
  intro k
  rw [LaurentQ.coeffAt_add, LaurentQ.coeffAt_add, LaurentQ.coeffAt_neg,
      LaurentQ.coeffAt_shiftX, LaurentQ.coeffAt_shiftX, LaurentQ.coeffAt_deriv,
      LaurentQ.coeffAt_zero, Int.sub_add_cancel]
  -- Goal: (expDivX.at k + -(expDivX.at (k-1))) + k * expDivX.at k = 0
  -- i.e. (k + 1) * expDivX.at k - expDivX.at (k - 1) = 0!
  if hk : (-1 : Int) ≤ k then
    let n := (k - -1).toNat
    have hn_eq : (-1 : Int) + (n : Int) = k := by
      rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr hk), Int.add_comm, Int.sub_add_cancel]
    cases hn : n with
    | zero =>
      rw [hn] at hn_eq
      have hk_eq : k = -1 := by rw [← hn_eq]; rfl
      subst hk_eq
      have hat_k : expDivX.coeffAt (-1) = FPS.expFPS 0 := RawLaurent.coeffAt_add_nat ⟨-1, FPS.expFPS⟩ 0
      have hat_m2 : expDivX.coeffAt (-1 - 1) = Q.zero :=
        RawLaurent.coeffAt_of_lt ⟨-1, FPS.expFPS⟩ (by decide)
      rw [hat_k, hat_m2]
      decide
    | succ m =>
      rw [hn] at hn_eq
      have hat_k : expDivX.coeffAt k = FPS.expFPS (m + 1) := by
        rw [← hn_eq]; exact RawLaurent.coeffAt_add_nat ⟨-1, FPS.expFPS⟩ (m + 1)
      have hkm1 : k - 1 = (-1 : Int) + (m : Int) := by
        rw [← hn_eq, Int.natCast_add, Int.natCast_one, ← Int.add_assoc, Int.add_sub_cancel]
      have hat_km1 : expDivX.coeffAt (k - 1) = FPS.expFPS m := by
        rw [hkm1]; exact RawLaurent.coeffAt_add_nat ⟨-1, FPS.expFPS⟩ m
      have hofInt : Q.add Q.one (Q.ofInt k) = Q.ofNat (m + 1) := by
        have hk_m : k = (m : Int) := by
          rw [← hn_eq, Int.natCast_add, Int.natCast_one, Int.add_comm (m : Int) 1, ← Int.add_assoc]; simp
        rw [hk_m]
        apply Q.eq_iff.mpr
        have hm := Q.add_num_den Q.one (Q.ofInt (m : Int))
        change (Q.add Q.one (Q.ofInt (m : Int))).num * ((1 : Nat) : Int) =
               ((m + 1 : Nat) : Int) * ((Q.add Q.one (Q.ofInt (m : Int))).den : Int)
        change (Q.add Q.one (Q.ofInt (m : Int))).num * ((1 * 1 : Nat) : Int) =
               ((1 : Int) * ((1 : Nat) : Int) + (m : Int) * ((1 : Nat) : Int)) * ((Q.add Q.one (Q.ofInt (m : Int))).den : Int) at hm
        simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_add] at hm ⊢
        rw [hm, Int.add_comm]
      rw [hat_k, hat_km1]
      -- Goal: (expFPS (m+1) + -expFPS m) + k * expFPS (m+1) = 0
      -- = ((1 + k) * expFPS (m+1)) + -expFPS m = (m+1) * expFPS (m+1) + -expFPS m = expFPS m + -expFPS m = 0!
      have hrearr : Q.add (Q.add (FPS.expFPS (m + 1)) (Q.neg (FPS.expFPS m))) (Q.mul (Q.ofInt k) (FPS.expFPS (m + 1))) =
                    Q.add (Q.mul (Q.add Q.one (Q.ofInt k)) (FPS.expFPS (m + 1))) (Q.neg (FPS.expFPS m)) := by
        rw [Q.right_distrib, Q.one_mul, Q.add_assoc, Q.add_comm (Q.neg (FPS.expFPS m)), ← Q.add_assoc]
      rw [hrearr, hofInt]
      have hderiv_m : Q.mul (Q.ofNat (m + 1)) (FPS.expFPS (m + 1)) = FPS.expFPS m :=
        congrFun FPS.deriv_expFPS m
      rw [hderiv_m, Q.add_comm, Q.add_left_neg]
  else
    have hlt : k < -1 := Int.lt_of_not_ge hk
    have hlt1 : k - 1 < -1 := Int.lt_trans (Int.sub_lt_self k (by decide : (0 : Int) < 1)) hlt
    have hk0 : expDivX.coeffAt k = Q.zero := RawLaurent.coeffAt_of_lt ⟨-1, FPS.expFPS⟩ hlt
    have hk1 : expDivX.coeffAt (k - 1) = Q.zero := RawLaurent.coeffAt_of_lt ⟨-1, FPS.expFPS⟩ hlt1
    have hmz : Q.mul (Q.ofInt k) Q.zero = Q.zero := CoreRing.mul_zero _
    have hnz : Q.neg Q.zero = Q.zero := CoreRing.neg_zero
    rw [hk0, hk1, hmz, hnz, Q.add_zero, Q.add_zero]

/-- All-words homogeneous pushforward for the meromorphic series `exp(x) / x ∈ Q((x))`
    under the concrete action of `Q(x)⟨D⟩`. -/
theorem expDivX_laurent_all_words_hom
    (g : LaurentQ)
    (w : List (CorePushforward.Step diffOpLeftOre))
    (hw : CorePushforward.WordRel diffOpLaurentAction w expDivX g) :
    ∃ L' : DiffOpQ, L' ≠ diffOpLeftOre.zero ∧
      diffOpLaurentAction.eval L' g = LaurentQ.zero :=
  CorePushforward.pushforward_word_hom diffOpLaurentAction LaurentQ.zero
    (fun P => SkewPoly.toOreAction_eval_zero LaurentQ.diffModule P)
    L_expDivX_ne_zero L_expDivX_annihilates_expDivX hw

end LaurentSeeds

end CoreConcrete
