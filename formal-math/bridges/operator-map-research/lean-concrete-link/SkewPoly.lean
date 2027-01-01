import CorePushforward
import CoreAlgebra

/-!
# General Ore Extension / Skew Polynomial Algebra `D[T; σ, δ]` (Pure Lean 4 Core)

Constructs the skew polynomial ring `SkewPoly D σ δ` over any division ring `D`
with an injective ring endomorphism `σ : D → D` and a `σ`-derivation `δ : D → D`
(`T · a = σ(a) · T + δ(a)`), and proves:
1. Ring axioms (`CoreRing (SkewPoly D σ δ)`).
2. Leading-term formula and no zero divisors (`mul_ne_zero`).
3. Constructive left division with remainder (`leftDivMod`).
4. Constructive Left Euclidean Algorithm proving the **Left Ore condition** (`left_ore`).
5. Instantiation of `CorePushforward.LeftOreAlgebra (SkewPoly D σ δ)`.
6. Instantiation of `CorePushforward.OreAction` on any `SkewModule σ δ M`.

Zero Mathlib, zero Std/Batteries, zero custom axioms.
-/

namespace CoreConcrete

universe u v

namespace SkewList

variable {D : Type u} [CoreDivRing D]

/-- Normalized (no trailing zeros) predicate on little-endian coefficient lists. -/
def Normalized : List D → Prop
  | [] => True
  | [a] => a ≠ CoreRing.zero
  | _ :: b :: xs => Normalized (b :: xs)

theorem normalized_tail {a : D} {xs : List D} (h : Normalized (a :: xs)) : Normalized xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h

/-- Smart cons preserving `Normalized`. Represents `a + p · T`. -/
def scons (a : D) (p : List D) : List D :=
  match p with
  | [] => if a = CoreRing.zero then [] else [a]
  | _ :: _ => a :: p

theorem scons_eq_cons_of_norm {a : D} {p : List D} (h : Normalized (a :: p)) :
    scons a p = a :: p := by
  cases p with
  | nil => unfold scons; rw [ite_eq_right h]
  | cons _ _ => rfl

theorem normalized_scons (a : D) {p : List D} (hp : Normalized p) : Normalized (scons a p) := by
  cases p with
  | nil =>
    unfold scons
    by_cases ha : a = CoreRing.zero
    · rw [ite_eq_left ha]; trivial
    · rw [ite_eq_right ha]; exact ha
  | cons _ _ => exact hp

def leadCoeff : List D → D
  | [] => CoreRing.zero
  | [a] => a
  | _ :: b :: xs => leadCoeff (b :: xs)

theorem leadCoeff_ne_zero {p : List D} (hp : Normalized p) (hne : p ≠ []) :
    leadCoeff p ≠ CoreRing.zero := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil => exact hp
    | cons _ _ => exact ih hp (by intro h; cases h)

def add : List D → List D → List D
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => scons (CoreRing.add a b) (add ps qs)

def neg : List D → List D
  | [] => []
  | a :: ps => CoreRing.neg a :: neg ps

def sub (p q : List D) : List D := add p (neg q)

def smul (c : D) (p : List D) : List D :=
  if c = CoreRing.zero then [] else p.map (CoreRing.mul c)

def addConst (c : D) : List D → List D
  | [] => if c = CoreRing.zero then [] else [c]
  | a :: ps => scons (CoreRing.add c a) ps

def mulT (σ : InjRingEndo D) (δ : SkewDeriv σ) : List D → List D
  | [] => []
  | b :: qs => scons (δ.toFun b) (addConst (σ.toFun b) (mulT σ δ qs))

def mul (σ : InjRingEndo D) (δ : SkewDeriv σ) : List D → List D → List D
  | [], _ => []
  | a :: ps, q => add (smul a q) (mul σ δ ps (mulT σ δ q))

def const (c : D) : List D := if c = CoreRing.zero then [] else [c]

def monomial : Nat → D → List D
  | 0, c => const c
  | n + 1, c => if c = CoreRing.zero then [] else CoreRing.zero :: monomial n c

def shift : Nat → List D → List D
  | 0, p => p
  | k + 1, p => scons CoreRing.zero (shift k p)

-- ---- Normalization preservation ----

theorem normalized_const (c : D) : Normalized (const c) := by
  unfold const
  by_cases hc : c = CoreRing.zero
  · rw [ite_eq_left hc]; trivial
  · rw [ite_eq_right hc]; exact hc

theorem monomial_ne_nil (n : Nat) {c : D} (hc : c ≠ CoreRing.zero) : monomial n c ≠ [] := by
  induction n with
  | zero => unfold monomial const; rw [ite_eq_right hc]; intro h; cases h
  | succ _ _ => unfold monomial; rw [ite_eq_right hc]; intro h; cases h

theorem normalized_monomial (n : Nat) (c : D) : Normalized (monomial n c) := by
  induction n with
  | zero => exact normalized_const c
  | succ k ih =>
    unfold monomial
    by_cases hc : c = CoreRing.zero
    · rw [ite_eq_left hc]; trivial
    · rw [ite_eq_right hc]
      have hne : monomial k c ≠ [] := monomial_ne_nil k hc
      cases hm : monomial k c with
      | nil => exact absurd hm hne
      | cons _ _ => rw [hm] at ih; exact ih

theorem normalized_add {p q : List D} (hp : Normalized p) (hq : Normalized q) :
    Normalized (add p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a ps ih =>
    cases q with
    | nil => exact hp
    | cons b qs => exact normalized_scons _ (ih (normalized_tail hp) (normalized_tail hq))

theorem normalized_neg {p : List D} (hp : Normalized p) : Normalized (neg p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    cases ps with
    | nil =>
      intro h
      have h2 := congrArg CoreRing.neg h
      rw [CoreRing.neg_neg, CoreRing.neg_zero] at h2
      exact hp h2
    | cons _ _ => exact ih hp

theorem normalized_sub {p q : List D} (hp : Normalized p) (hq : Normalized q) :
    Normalized (sub p q) := normalized_add hp (normalized_neg hq)

theorem normalized_smul (c : D) {p : List D} (hp : Normalized p) : Normalized (smul c p) := by
  unfold smul
  by_cases hc : c = CoreRing.zero
  · rw [ite_eq_left hc]; trivial
  · rw [ite_eq_right hc]
    induction p with
    | nil => trivial
    | cons a ps ih =>
      cases ps with
      | nil => exact CoreDivRing.mul_ne_zero hc hp
      | cons _ _ => exact ih hp

theorem normalized_addConst (c : D) {p : List D} (hp : Normalized p) :
    Normalized (addConst c p) := by
  cases p with
  | nil => exact normalized_const c
  | cons _ _ => exact normalized_scons _ (normalized_tail hp)

theorem normalized_mulT (σ : InjRingEndo D) (δ : SkewDeriv σ) {p : List D} (hp : Normalized p) :
    Normalized (mulT σ δ p) := by
  induction p with
  | nil => trivial
  | cons _ _ ih => exact normalized_scons _ (normalized_addConst _ (ih (normalized_tail hp)))

theorem normalized_mul (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) : Normalized (mul σ δ p q) := by
  induction p generalizing q with
  | nil => trivial
  | cons a ps ih =>
    exact normalized_add (normalized_smul a hq)
      (ih (normalized_tail hp) (normalized_mulT σ δ hq))

-- ---- Basic scons, add, neg, smul laws ----

theorem add_nil_left (q : List D) : add [] q = q := rfl

theorem add_nil_right (p : List D) : add p [] = p := by
  cases p <;> rfl

theorem add_scons_scons (a b : D) (ps qs : List D) :
    add (scons a ps) (scons b qs) = scons (CoreRing.add a b) (add ps qs) := by
  cases ps with
  | nil =>
    cases qs with
    | nil =>
      unfold scons
      by_cases ha : a = CoreRing.zero <;> by_cases hb : b = CoreRing.zero <;>
        simp [ha, hb, add, CoreRing.zero_add, CoreRing.add_zero, scons]
    | cons _ _ =>
      unfold scons
      by_cases ha : a = CoreRing.zero <;> simp [ha, add, CoreRing.zero_add, scons]
  | cons _ _ =>
    cases qs with
    | nil =>
      unfold scons
      by_cases hb : b = CoreRing.zero <;>
        simp [hb, add, add_nil_right, CoreRing.add_zero, scons]
    | cons _ _ => rfl

theorem add_comm (p q : List D) : add p q = add q p := by
  induction p generalizing q with
  | nil => rw [add_nil_left, add_nil_right]
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs => simp only [add, CoreRing.add_comm a b, ih qs]

theorem add_assoc {p q r : List D} (hp : Normalized p) (hq : Normalized q) (hr : Normalized r) :
    add (add p q) r = add p (add q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [add_nil_right, add_nil_left]
    | cons b qs =>
      cases r with
      | nil => simp [add_nil_right]
      | cons c rs =>
        have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
        have hqb : b :: qs = scons b qs := (scons_eq_cons_of_norm hq).symm
        have hrc : c :: rs = scons c rs := (scons_eq_cons_of_norm hr).symm
        rw [hpa, hqb, hrc, add_scons_scons, add_scons_scons, add_scons_scons, add_scons_scons,
            CoreRing.add_assoc, ih (normalized_tail hp) (normalized_tail hq) (normalized_tail hr)]

theorem add_left_neg (p : List D) : add (neg p) p = [] := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    show scons (CoreRing.add (CoreRing.neg a) a) (add (neg ps) ps) = []
    rw [ih, CoreRing.add_left_neg]; simp [scons]

theorem smul_zero_coeff (p : List D) : smul CoreRing.zero p = [] := by
  unfold smul; rw [ite_eq_left rfl]

theorem smul_nil (c : D) : smul c [] = [] := by
  unfold smul; by_cases hc : c = CoreRing.zero <;> simp [hc]

theorem smul_one (p : List D) : smul CoreRing.one p = p := by
  unfold smul
  rw [ite_eq_right CoreDivRing.zero_ne_one.symm]
  induction p with
  | nil => rfl
  | cons a ps ih => simp [CoreRing.one_mul, ih]

theorem smul_scons (c a : D) (ps : List D) :
    smul c (scons a ps) = scons (CoreRing.mul c a) (smul c ps) := by
  cases ps with
  | nil =>
    unfold scons smul
    by_cases hc : c = CoreRing.zero
    · by_cases ha : a = CoreRing.zero <;> simp [hc, ha, CoreRing.zero_mul]
    · by_cases ha : a = CoreRing.zero
      · simp [hc, ha, CoreRing.mul_zero]
      · have hne : CoreRing.mul c a ≠ CoreRing.zero := CoreDivRing.mul_ne_zero hc ha
        simp [hc, ha, hne]
  | cons _ _ =>
    unfold scons smul
    by_cases hc : c = CoreRing.zero <;> simp [hc, CoreRing.zero_mul]

theorem smul_add (c : D) {p q : List D} (hp : Normalized p) (hq : Normalized q) :
    smul c (add p q) = add (smul c p) (smul c q) := by
  induction p generalizing q with
  | nil => simp [add_nil_left, smul_nil]
  | cons a ps ih =>
    cases q with
    | nil => simp [add_nil_right, smul_nil]
    | cons b qs =>
      have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
      have hqb : b :: qs = scons b qs := (scons_eq_cons_of_norm hq).symm
      rw [hpa, hqb, add_scons_scons, smul_scons, smul_scons, smul_scons, add_scons_scons,
          CoreRing.left_distrib, ih (normalized_tail hp) (normalized_tail hq)]

theorem add_smul (a b : D) {p : List D} (hp : Normalized p) :
    smul (CoreRing.add a b) p = add (smul a p) (smul b p) := by
  induction p with
  | nil => simp [smul_nil, add_nil_left]
  | cons x xs ih =>
    have hx : x :: xs = scons x xs := (scons_eq_cons_of_norm hp).symm
    rw [hx, smul_scons, smul_scons, smul_scons, add_scons_scons,
        CoreRing.right_distrib, ih (normalized_tail hp)]

theorem mul_smul (a b : D) (p : List D) :
    smul (CoreRing.mul a b) p = smul a (smul b p) := by
  induction p with
  | nil => simp [smul_nil]
  | cons x xs ih =>
    unfold smul
    by_cases ha : a = CoreRing.zero
    · simp [ha, CoreRing.zero_mul]
    · by_cases hb : b = CoreRing.zero
      · simp [hb, CoreRing.mul_zero]
      · have hab : CoreRing.mul a b ≠ CoreRing.zero := CoreDivRing.mul_ne_zero ha hb
        simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab, List.map_cons, CoreRing.mul_assoc]
        congr 1
        unfold smul at ih
        simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab] at ih
        exact ih

theorem addConst_eq_add (c : D) {p : List D} (hp : Normalized p) :
    addConst c p = add (const c) p := by
  cases p with
  | nil => simp [addConst, const, add_nil_right]
  | cons a ps =>
    unfold addConst const
    by_cases hc : c = CoreRing.zero
    · simp [hc, CoreRing.zero_add, add_nil_left, scons_eq_cons_of_norm hp]
    · simp only [ite_eq_right hc]; rfl

-- ---- mulT laws ----

theorem mulT_scons (σ : InjRingEndo D) (δ : SkewDeriv σ) (a : D) (ps : List D) :
    mulT σ δ (scons a ps) = scons (δ.toFun a) (addConst (σ.toFun a) (mulT σ δ ps)) := by
  cases ps with
  | nil =>
    unfold scons
    by_cases ha : a = CoreRing.zero
    · simp [ha, mulT, δ.map_zero, σ.map_zero, addConst]
    · simp only [ite_eq_right ha]; rfl
  | cons _ _ => rfl

theorem mulT_add (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) :
    mulT σ δ (add p q) = add (mulT σ δ p) (mulT σ δ q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [add_nil_right, mulT]
    | cons b qs =>
      have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
      have hqb : b :: qs = scons b qs := (scons_eq_cons_of_norm hq).symm
      rw [hpa, hqb, add_scons_scons, mulT_scons, mulT_scons, mulT_scons, add_scons_scons,
          δ.map_add, σ.map_add]
      congr 1
      have h1 := normalized_mulT σ δ (normalized_tail hp)
      have h2 := normalized_mulT σ δ (normalized_tail hq)
      rw [ih (normalized_tail hp) (normalized_tail hq)]
      rw [addConst_eq_add _ (normalized_add h1 h2),
          addConst_eq_add _ h1, addConst_eq_add _ h2]
      have hconst : const (CoreRing.add (σ.toFun a) (σ.toFun b)) =
          add (const (σ.toFun a)) (const (σ.toFun b)) := by
        rw [show const (σ.toFun a) = scons (σ.toFun a) [] from rfl,
            show const (σ.toFun b) = scons (σ.toFun b) [] from rfl,
            add_scons_scons]; rfl
      rw [hconst]
      have hca := normalized_const (σ.toFun a)
      have hcb := normalized_const (σ.toFun b)
      rw [add_assoc hca hcb (normalized_add h1 h2),
          ← add_assoc hcb h1 h2, add_comm (const (σ.toFun b)) (mulT σ δ ps),
          add_assoc h1 hcb h2, ← add_assoc hca h1 (normalized_add hcb h2)]

theorem mulT_smul (σ : InjRingEndo D) (δ : SkewDeriv σ) (c : D) {p : List D} (hp : Normalized p) :
    mulT σ δ (smul c p) = add (smul (δ.toFun c) p) (smul (σ.toFun c) (mulT σ δ p)) := by
  induction p with
  | nil => simp [smul_nil, mulT, add_nil_left]
  | cons a ps ih =>
    have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
    have hps := normalized_tail hp
    have hmt := normalized_mulT σ δ hps
    rw [hpa, smul_scons, mulT_scons, mulT_scons, smul_scons, smul_scons, add_scons_scons]
    congr 1
    · rw [δ.map_mul, CoreRing.add_comm]
    · rw [σ.map_mul, ih hps]
      rw [addConst_eq_add _ (normalized_add (normalized_smul _ hps) (normalized_smul _ hmt)),
          addConst_eq_add _ hmt,
          smul_add (σ.toFun c) (normalized_const (σ.toFun a)) hmt]
      have hsc : smul (σ.toFun c) (const (σ.toFun a)) = const (CoreRing.mul (σ.toFun c) (σ.toFun a)) := by
        show smul (σ.toFun c) (scons (σ.toFun a) []) = scons (CoreRing.mul (σ.toFun c) (σ.toFun a)) []
        rw [smul_scons, smul_nil]
      rw [hsc]
      have hc1 := normalized_const (CoreRing.mul (σ.toFun c) (σ.toFun a))
      have hs1 := normalized_smul (δ.toFun c) hps
      have hs2 := normalized_smul (σ.toFun c) hmt
      rw [← add_assoc hc1 hs1 hs2, add_comm (const (CoreRing.mul (σ.toFun c) (σ.toFun a))) (smul (δ.toFun c) ps),
          add_assoc hs1 hc1 hs2]

-- ---- mul laws ----

theorem mul_scons (σ : InjRingEndo D) (δ : SkewDeriv σ) (a : D) (ps q : List D) :
    mul σ δ (scons a ps) q = add (smul a q) (mul σ δ ps (mulT σ δ q)) := by
  cases ps with
  | nil =>
    unfold scons
    by_cases ha : a = CoreRing.zero
    · simp [ha, mul, smul_zero_coeff, add_nil_left]
    · simp [ha, mul]
  | cons _ _ => rfl

theorem mul_nil_right (σ : InjRingEndo D) (δ : SkewDeriv σ) (p : List D) :
    mul σ δ p [] = [] := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [mul, smul_nil, mulT, ih, add_nil_left]

theorem mul_add_left (σ : InjRingEndo D) (δ : SkewDeriv σ) {p1 p2 q : List D}
    (hp1 : Normalized p1) (hp2 : Normalized p2) (hq : Normalized q) :
    mul σ δ (add p1 p2) q = add (mul σ δ p1 q) (mul σ δ p2 q) := by
  induction p1 generalizing p2 q with
  | nil => rfl
  | cons a ps ih =>
    cases p2 with
    | nil => simp [add_nil_right, mul]
    | cons b qs =>
      have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp1).symm
      have hqb : b :: qs = scons b qs := (scons_eq_cons_of_norm hp2).symm
      rw [hpa, hqb, add_scons_scons, mul_scons, mul_scons, mul_scons,
          add_smul a b hq,
          ih (normalized_tail hp1) (normalized_tail hp2) (normalized_mulT σ δ hq)]
      have h1 := normalized_smul a hq
      have h2 := normalized_smul b hq
      have h3 := normalized_mul σ δ (normalized_tail hp1) (normalized_mulT σ δ hq)
      have h4 := normalized_mul σ δ (normalized_tail hp2) (normalized_mulT σ δ hq)
      rw [add_assoc h1 h2 (normalized_add h3 h4),
          ← add_assoc h2 h3 h4, add_comm (smul b q) (mul σ δ ps (mulT σ δ q)),
          add_assoc h3 h2 h4, ← add_assoc h1 h3 (normalized_add h2 h4)]

theorem mul_add_right (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q1 q2 : List D}
    (hp : Normalized p) (hq1 : Normalized q1) (hq2 : Normalized q2) :
    mul σ δ p (add q1 q2) = add (mul σ δ p q1) (mul σ δ p q2) := by
  induction p generalizing q1 q2 with
  | nil => rfl
  | cons a ps ih =>
    show add (smul a (add q1 q2)) (mul σ δ ps (mulT σ δ (add q1 q2))) =
         add (add (smul a q1) (mul σ δ ps (mulT σ δ q1)))
             (add (smul a q2) (mul σ δ ps (mulT σ δ q2)))
    rw [smul_add a hq1 hq2, mulT_add σ δ hq1 hq2,
        ih (normalized_tail hp) (normalized_mulT σ δ hq1) (normalized_mulT σ δ hq2)]
    have h1 := normalized_smul a hq1
    have h2 := normalized_smul a hq2
    have h3 := normalized_mul σ δ (normalized_tail hp) (normalized_mulT σ δ hq1)
    have h4 := normalized_mul σ δ (normalized_tail hp) (normalized_mulT σ δ hq2)
    rw [add_assoc h1 h2 (normalized_add h3 h4),
        ← add_assoc h2 h3 h4, add_comm (smul a q2) (mul σ δ ps (mulT σ δ q1)),
        add_assoc h3 h2 h4, ← add_assoc h1 h3 (normalized_add h2 h4)]

theorem smul_mul (σ : InjRingEndo D) (δ : SkewDeriv σ) (c : D) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) :
    mul σ δ (smul c p) q = smul c (mul σ δ p q) := by
  induction p generalizing q with
  | nil => simp [smul_nil, mul]
  | cons a ps ih =>
    have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
    rw [hpa, smul_scons, mul_scons, mul_scons,
        smul_add c (normalized_smul a hq) (normalized_mul σ δ (normalized_tail hp) (normalized_mulT σ δ hq)),
        mul_smul c a q,
        ih (normalized_tail hp) (normalized_mulT σ δ hq)]

theorem mulT_mul (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) :
    mulT σ δ (mul σ δ p q) = mul σ δ (mulT σ δ p) q := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
    have hps := normalized_tail hp
    have hmtq := normalized_mulT σ δ hq
    rw [hpa, mul_scons, mulT_scons, mul_scons]
    rw [mulT_add σ δ (normalized_smul a hq) (normalized_mul σ δ hps hmtq),
        mulT_smul σ δ a hq,
        ih hps hmtq]
    rw [addConst_eq_add (σ.toFun a) (normalized_mulT σ δ hps),
        mul_add_left σ δ (normalized_const (σ.toFun a)) (normalized_mulT σ δ hps) hmtq]
    have hcm : mul σ δ (const (σ.toFun a)) (mulT σ δ q) = smul (σ.toFun a) (mulT σ δ q) := by
      show mul σ δ (scons (σ.toFun a) []) (mulT σ δ q) = _
      rw [mul_scons, mul, add_nil_right]
    rw [hcm]
    have h1 := normalized_smul (δ.toFun a) hq
    have h2 := normalized_smul (σ.toFun a) hmtq
    have h3 := normalized_mul σ δ (normalized_mulT σ δ hps) hmtq
    rw [add_assoc h1 h2 h3]

theorem mul_assoc (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q r : List D}
    (hp : Normalized p) (hq : Normalized q) (hr : Normalized r) :
    mul σ δ (mul σ δ p q) r = mul σ δ p (mul σ δ q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
    have hps := normalized_tail hp
    have hmtq := normalized_mulT σ δ hq
    rw [hpa, mul_scons, mul_scons,
        mul_add_left σ δ (normalized_smul a hq) (normalized_mul σ δ hps hmtq) hr,
        smul_mul σ δ a hq hr,
        ih hps hmtq hr,
        mulT_mul σ δ hq hr]

theorem one_mul (σ : InjRingEndo D) (δ : SkewDeriv σ) (p : List D) :
    mul σ δ [CoreRing.one] p = p := by
  show add (smul CoreRing.one p) [] = p
  rw [add_nil_right, smul_one]

theorem mulT_monomial_one (σ : InjRingEndo D) (δ : SkewDeriv σ) (k : Nat) :
    mulT σ δ (monomial k CoreRing.one) = monomial (k + 1) CoreRing.one := by
  induction k with
  | zero =>
    simp [monomial, const, mulT, CoreDivRing.zero_ne_one.symm, δ.map_one, σ.map_one, addConst, scons]
  | succ j ih =>
    have h1 : CoreRing.one ≠ (CoreRing.zero : D) := CoreDivRing.zero_ne_one.symm
    have hmon : ∀ n, monomial (n + 1) (CoreRing.one : D) = CoreRing.zero :: monomial n CoreRing.one := fun n => by
      change (if (CoreRing.one : D) = CoreRing.zero then [] else CoreRing.zero :: monomial n CoreRing.one) = _
      rw [ite_eq_right h1]
    rw [hmon j, hmon (j + 1)]
    unfold mulT
    rw [ih, δ.map_zero, σ.map_zero]
    have hne : monomial (j + 1) CoreRing.one ≠ [] := monomial_ne_nil (j + 1) h1
    cases hm : monomial (j + 1) (CoreRing.one : D) with
    | nil => exact absurd hm hne
    | cons b ys =>
      have hnorm : Normalized (b :: ys) := by rw [← hm]; exact normalized_monomial (j + 1) CoreRing.one
      show scons (CoreRing.zero : D) (scons (CoreRing.add CoreRing.zero b) ys) = CoreRing.zero :: b :: ys
      rw [CoreRing.zero_add, scons_eq_cons_of_norm hnorm]; rfl

theorem smul_monomial_one (a : D) (k : Nat) :
    smul a (monomial k CoreRing.one) = monomial k a := by
  induction k with
  | zero =>
    unfold monomial const smul
    by_cases ha : a = CoreRing.zero
    · simp [ha]
    · simp [ha, CoreDivRing.zero_ne_one.symm, CoreRing.mul_one]
  | succ j ih =>
    have h1 : CoreRing.one ≠ (CoreRing.zero : D) := CoreDivRing.zero_ne_one.symm
    unfold monomial
    rw [ite_eq_right h1]
    by_cases ha : a = CoreRing.zero
    · rw [ite_eq_left ha, ha, smul_zero_coeff]
    · rw [ite_eq_right ha]
      unfold smul at ih ⊢
      rw [ite_eq_right ha] at ih ⊢
      simp [CoreRing.mul_zero, ih]

theorem shift_nil (k : Nat) : shift k ([] : List D) = [] := by
  induction k with
  | zero => rfl
  | succ j ih => simp [shift, ih, scons]

theorem add_monomial_shift (a : D) (k : Nat) (p : List D) :
    add (monomial k a) (shift (k + 1) p) = shift k (scons a p) := by
  induction k with
  | zero =>
    show add (const a) (scons CoreRing.zero p) = scons a p
    have h1 : const a = scons a [] := rfl
    rw [h1, add_scons_scons, CoreRing.add_zero, add_nil_left]
  | succ j ih =>
    have hstep : shift (j + 2) p = scons CoreRing.zero (shift (j + 1) p) := rfl
    have hmon : monomial (j + 1) a = scons CoreRing.zero (monomial j a) := by
      change (if a = CoreRing.zero then [] else CoreRing.zero :: monomial j a) = scons CoreRing.zero (monomial j a)
      by_cases ha : a = CoreRing.zero
      · rw [ite_eq_left ha, ha]
        have hz : monomial j (CoreRing.zero : D) = [] := by
          cases j <;> simp [monomial, const]
        rw [hz]; simp [scons]
      · rw [ite_eq_right ha]
        have hne : monomial j a ≠ [] := monomial_ne_nil j ha
        cases hm : monomial j a with
        | nil => exact absurd hm hne
        | cons _ _ => rfl
    rw [hmon, hstep, add_scons_scons, CoreRing.zero_add, ih]
    rfl

theorem mul_monomial_one (σ : InjRingEndo D) (δ : SkewDeriv σ) (k : Nat) {p : List D}
    (hp : Normalized p) :
    mul σ δ p (monomial k CoreRing.one) = shift k p := by
  induction p generalizing k with
  | nil => rw [mul, shift_nil]
  | cons a ps ih =>
    have hpa : a :: ps = scons a ps := (scons_eq_cons_of_norm hp).symm
    have hps := normalized_tail hp
    rw [hpa, mul_scons, smul_monomial_one, mulT_monomial_one, ih (k + 1) hps,
        add_monomial_shift]

theorem mul_one (σ : InjRingEndo D) (δ : SkewDeriv σ) {p : List D} (hp : Normalized p) :
    mul σ δ p [CoreRing.one] = p := by
  have h1 : ([CoreRing.one] : List D) = monomial 0 CoreRing.one := by
    simp [monomial, const, CoreDivRing.zero_ne_one.symm]
  rw [h1, mul_monomial_one σ δ 0 hp]; rfl

-- ---- Length and leading-coefficient calculus ----

theorem length_scons_of_ne_nil (a : D) {p : List D} (hp : p ≠ []) :
    (scons a p).length = p.length + 1 := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ => rfl

theorem leadCoeff_scons_of_ne_nil (a : D) {p : List D} (hp : p ≠ []) :
    leadCoeff (scons a p) = leadCoeff p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ => rfl

theorem length_add_le (p q : List D) : (add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a ps ih =>
    cases q with
    | nil => simp [add]
    | cons b qs =>
      show (scons (CoreRing.add a b) (add ps qs)).length ≤ max (ps.length + 1) (qs.length + 1)
      have h := ih qs
      cases had : add ps qs with
      | nil =>
        unfold scons
        by_cases hab : CoreRing.add a b = CoreRing.zero <;> simp [hab]
      | cons _ _ =>
        simp only [scons, List.length_cons]
        rw [had] at h
        simp only [List.length_cons] at h
        omega

theorem length_add_eq_right {p q : List D} (hq : Normalized q) (hlt : p.length < q.length) :
    (add p q).length = q.length ∧ leadCoeff (add p q) = leadCoeff q := by
  induction p generalizing q with
  | nil => exact ⟨rfl, rfl⟩
  | cons a ps ih =>
    cases q with
    | nil => simp at hlt
    | cons b qs =>
      have hlt' : ps.length < qs.length := by simp at hlt; omega
      have hqs_ne : qs ≠ [] := by
        intro h; rw [h] at hlt'; simp at hlt'
      have ⟨hlen, hlc⟩ := ih (normalized_tail hq) hlt'
      have had_ne : add ps qs ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen; exact hqs_ne (List.eq_nil_of_length_eq_zero hlen.symm)
      show (scons (CoreRing.add a b) (add ps qs)).length = qs.length + 1 ∧
           leadCoeff (scons (CoreRing.add a b) (add ps qs)) = leadCoeff (b :: qs)
      rw [length_scons_of_ne_nil _ had_ne, leadCoeff_scons_of_ne_nil _ had_ne, hlen, hlc]
      cases qs with
      | nil => exact absurd rfl hqs_ne
      | cons _ _ => exact ⟨rfl, rfl⟩

theorem length_add_eq_left {p q : List D} (hp : Normalized p) (hlt : q.length < p.length) :
    (add p q).length = p.length ∧ leadCoeff (add p q) = leadCoeff p := by
  rw [add_comm]; exact length_add_eq_right hp hlt

theorem length_neg (p : List D) : (neg p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [neg, ih]

theorem leadCoeff_neg (p : List D) : leadCoeff (neg p) = CoreRing.neg (leadCoeff p) := by
  induction p with
  | nil => exact CoreRing.neg_zero.symm
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons _ _ => exact ih

theorem length_smul_le (c : D) (p : List D) : (smul c p).length ≤ p.length := by
  unfold smul
  by_cases hc : c = CoreRing.zero
  · rw [ite_eq_left hc]; simp
  · rw [ite_eq_right hc]; simp

theorem length_smul_of_ne_zero {c : D} (hc : c ≠ CoreRing.zero) (p : List D) :
    (smul c p).length = p.length := by
  unfold smul; rw [ite_eq_right hc]; simp

theorem leadCoeff_smul {c : D} (hc : c ≠ CoreRing.zero) (p : List D) :
    leadCoeff (smul c p) = CoreRing.mul c (leadCoeff p) := by
  unfold smul; rw [ite_eq_right hc]
  induction p with
  | nil => exact (CoreRing.mul_zero c).symm
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons _ _ => exact ih

theorem length_addConst_of_ge_two (c : D) {p : List D} (hge : 2 ≤ p.length) :
    (addConst c p).length = p.length ∧ leadCoeff (addConst c p) = leadCoeff p := by
  cases p with
  | nil => simp at hge
  | cons a ps =>
    cases ps with
    | nil => simp at hge
    | cons _ _ => exact ⟨rfl, rfl⟩

theorem mulT_spec (σ : InjRingEndo D) (δ : SkewDeriv σ) {p : List D}
    (hp : Normalized p) (hne : p ≠ []) :
    (mulT σ δ p).length = p.length + 1 ∧ leadCoeff (mulT σ δ p) = σ.toFun (leadCoeff p) := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    cases ps with
    | nil =>
      have ha : a ≠ CoreRing.zero := hp
      have hsa : σ.toFun a ≠ CoreRing.zero := σ.map_ne_zero ha
      show (scons (δ.toFun a) (addConst (σ.toFun a) [])).length = 2 ∧
           leadCoeff (scons (δ.toFun a) (addConst (σ.toFun a) [])) = σ.toFun a
      simp [addConst, hsa, scons, leadCoeff]
    | cons b ys =>
      have ⟨hlen, hlc⟩ := ih hp (by intro h; cases h)
      have hge : 2 ≤ (mulT σ δ (b :: ys)).length := by rw [hlen]; simp
      have ⟨hlen2, hlc2⟩ := length_addConst_of_ge_two (σ.toFun a) hge
      have hne2 : addConst (σ.toFun a) (mulT σ δ (b :: ys)) ≠ [] := by
        intro h; rw [h] at hlen2; simp at hlen2; omega
      show (scons (δ.toFun a) (addConst (σ.toFun a) (mulT σ δ (b :: ys)))).length = (b :: ys).length + 2 ∧
           leadCoeff (scons (δ.toFun a) (addConst (σ.toFun a) (mulT σ δ (b :: ys)))) = σ.toFun (leadCoeff (b :: ys))
      rw [length_scons_of_ne_nil _ hne2, leadCoeff_scons_of_ne_nil _ hne2, hlen2, hlc2, hlen, hlc]
      exact ⟨rfl, rfl⟩

theorem mul_spec (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) (hpne : p ≠ []) (hqne : q ≠ []) :
    (mul σ δ p q).length = p.length + q.length - 1 ∧
    leadCoeff (mul σ δ p q) = CoreRing.mul (leadCoeff p) (σ.iter (p.length - 1) (leadCoeff q)) := by
  induction p generalizing q with
  | nil => exact absurd rfl hpne
  | cons a ps ih =>
    cases ps with
    | nil =>
      have ha : a ≠ CoreRing.zero := hp
      show (add (smul a q) []).length = 1 + q.length - 1 ∧
           leadCoeff (add (smul a q) []) = CoreRing.mul a (leadCoeff q)
      rw [add_nil_right, length_smul_of_ne_zero ha, leadCoeff_smul ha]
      exact ⟨by omega, rfl⟩
    | cons b ys =>
      have hmtq_norm := normalized_mulT σ δ hq
      have ⟨hmtq_len, hmtq_lc⟩ := mulT_spec σ δ hq hqne
      have hmtq_ne : mulT σ δ q ≠ [] := by
        intro h; rw [h] at hmtq_len; simp at hmtq_len
      have ⟨hlen, hlc⟩ := ih hp hmtq_norm (by intro h; cases h) hmtq_ne
      have hlt : (smul a q).length < (mul σ δ (b :: ys) (mulT σ δ q)).length := by
        have h1 := length_smul_le a q
        rw [hlen, hmtq_len]
        have hqpos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hqne | cons _ _ => simp
        simp only [List.length_cons] at *
        omega
      have hmul_norm := normalized_mul σ δ (normalized_tail hp) hmtq_norm
      have ⟨hlen2, hlc2⟩ := length_add_eq_right hmul_norm hlt
      show (add (smul a q) (mul σ δ (b :: ys) (mulT σ δ q))).length = (a :: b :: ys).length + q.length - 1 ∧
           leadCoeff (add (smul a q) (mul σ δ (b :: ys) (mulT σ δ q))) =
             CoreRing.mul (leadCoeff (a :: b :: ys)) (σ.iter ((a :: b :: ys).length - 1) (leadCoeff q))
      rw [hlen2, hlc2, hlen, hlc, hmtq_len, hmtq_lc]
      constructor
      · simp only [List.length_cons]; omega
      · -- Show σ.iter (ys.length) (σ (leadCoeff q)) = σ.iter (ys.length + 1) (leadCoeff q)
        have hiter : ∀ (n : Nat) (x : D), σ.iter n (σ.toFun x) = σ.iter (n + 1) x := by
          intro n x
          induction n with
          | zero => rfl
          | succ k ihk => simp only [InjRingEndo.iter, ihk]
        simp only [List.length_cons, Nat.add_sub_cancel, leadCoeff]
        rw [hiter]

theorem mul_ne_nil (σ : InjRingEndo D) (δ : SkewDeriv σ) {p q : List D}
    (hp : Normalized p) (hq : Normalized q) (hpne : p ≠ []) (hqne : q ≠ []) :
    mul σ δ p q ≠ [] := by
  have ⟨hlen, _⟩ := mul_spec σ δ hp hq hpne hqne
  intro h
  rw [h] at hlen
  have hppos : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hpne | cons _ _ => simp
  have hqpos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hqne | cons _ _ => simp
  simp at hlen
  omega

theorem length_monomial (n : Nat) {c : D} (hc : c ≠ CoreRing.zero) :
    (monomial n c).length = n + 1 := by
  induction n with
  | zero => unfold monomial const; rw [ite_eq_right hc]; rfl
  | succ k ih => unfold monomial; rw [ite_eq_right hc]; simp [ih]

theorem leadCoeff_monomial (n : Nat) {c : D} (hc : c ≠ CoreRing.zero) :
    leadCoeff (monomial n c) = c := by
  induction n with
  | zero => unfold monomial const; rw [ite_eq_right hc]; rfl
  | succ k ih =>
    unfold monomial; rw [ite_eq_right hc]
    have hne : monomial k c ≠ [] := monomial_ne_nil k hc
    cases hm : monomial k c with
    | nil => exact absurd hm hne
    | cons _ _ => rw [hm] at ih; exact ih

/-- Subtracting two normalized lists of the same positive length and same leading coefficient
    strictly decreases length. -/
theorem length_sub_lt_of_same_lead {p q : List D}
    (hp : Normalized p) (hq : Normalized q) (hne : p ≠ [])
    (hlen : p.length = q.length) (hlc : leadCoeff p = leadCoeff q) :
    (sub p q).length < p.length := by
  induction p generalizing q with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    cases q with
    | nil => simp at hlen
    | cons b qs =>
      cases ps with
      | nil =>
        cases qs with
        | nil =>
          have hab : a = b := hlc
          subst hab
          show (scons (CoreRing.add a (CoreRing.neg a)) []).length < 1
          rw [CoreRing.add_right_neg]; simp [scons]
        | cons _ _ => simp at hlen
      | cons p1 pss =>
        cases qs with
        | nil => simp at hlen
        | cons q1 qss =>
          have hlen' : (p1 :: pss).length = (q1 :: qss).length := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hlt := ih (normalized_tail hp) (normalized_tail hq) (by intro h; cases h) hlen' hlc
          show (scons (CoreRing.add a (CoreRing.neg b)) (sub (p1 :: pss) (q1 :: qss))).length <
               (p1 :: pss).length + 1
          cases hs : sub (p1 :: pss) (q1 :: qss) with
          | nil =>
            unfold scons
            by_cases h0 : CoreRing.add a (CoreRing.neg b) = CoreRing.zero <;> simp [h0]
          | cons _ _ =>
            rw [hs] at hlt
            simp only [scons, List.length_cons] at hlt ⊢
            omega

end SkewList

-- ============================================================================
-- Bundled SkewPoly D σ δ type
-- ============================================================================

/-- Skew polynomial ring `D[T; σ, δ]` with canonical (trailing-zero-free) representation. -/
structure SkewPoly (D : Type u) [CoreDivRing D]
    (σ : InjRingEndo D) (δ : SkewDeriv σ) where
  coeffs : List D
  norm : SkewList.Normalized coeffs

namespace SkewPoly

variable {D : Type u} [CoreDivRing D] {σ : InjRingEndo D} {δ : SkewDeriv σ}

theorem ext {p q : SkewPoly D σ δ} (h : p.coeffs = q.coeffs) : p = q := by
  cases p; cases q; simp only at h; subst h; rfl

instance : DecidableEq (SkewPoly D σ δ) := fun p q =>
  if h : p.coeffs = q.coeffs then isTrue (ext h)
  else isFalse (fun heq => h (congrArg coeffs heq))

def zero : SkewPoly D σ δ := ⟨[], trivial⟩
def one : SkewPoly D σ δ := ⟨[CoreRing.one], CoreDivRing.zero_ne_one.symm⟩
def X : SkewPoly D σ δ := ⟨[CoreRing.zero, CoreRing.one], CoreDivRing.zero_ne_one.symm⟩
def const (c : D) : SkewPoly D σ δ := ⟨SkewList.const c, SkewList.normalized_const c⟩
def monomial (n : Nat) (c : D) : SkewPoly D σ δ := ⟨SkewList.monomial n c, SkewList.normalized_monomial n c⟩
def add (p q : SkewPoly D σ δ) : SkewPoly D σ δ := ⟨SkewList.add p.coeffs q.coeffs, SkewList.normalized_add p.norm q.norm⟩
def neg (p : SkewPoly D σ δ) : SkewPoly D σ δ := ⟨SkewList.neg p.coeffs, SkewList.normalized_neg p.norm⟩
def sub (p q : SkewPoly D σ δ) : SkewPoly D σ δ := add p (neg q)
def mul (p q : SkewPoly D σ δ) : SkewPoly D σ δ :=
  ⟨SkewList.mul σ δ p.coeffs q.coeffs, SkewList.normalized_mul σ δ p.norm q.norm⟩

def len (p : SkewPoly D σ δ) : Nat := p.coeffs.length
def leadCoeff (p : SkewPoly D σ δ) : D := SkewList.leadCoeff p.coeffs

theorem eq_zero_iff {p : SkewPoly D σ δ} : p = zero ↔ p.coeffs = [] :=
  ⟨fun h => congrArg coeffs h, fun h => ext h⟩

theorem ne_zero_iff {p : SkewPoly D σ δ} : p ≠ zero ↔ p.coeffs ≠ [] :=
  ⟨fun h hc => h (ext hc), fun h hp => h (congrArg coeffs hp)⟩

theorem len_eq_zero_iff {p : SkewPoly D σ δ} : p.len = 0 ↔ p = zero := by
  constructor
  · intro h; exact ext (List.eq_nil_of_length_eq_zero h)
  · intro h; rw [h]; rfl

theorem len_pos_of_ne_zero {p : SkewPoly D σ δ} (hp : p ≠ zero) : 1 ≤ p.len := by
  have hne : p.coeffs ≠ [] := ne_zero_iff.mp hp
  cases hc : p.coeffs with
  | nil => exact absurd hc hne
  | cons _ _ => simp [len, hc]

instance : CoreRing (SkewPoly D σ δ) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc := fun a b c => ext (SkewList.add_assoc a.norm b.norm c.norm)
  zero_add := fun a => ext (SkewList.add_nil_left a.coeffs)
  add_zero := fun a => ext (SkewList.add_nil_right a.coeffs)
  add_comm := fun a b => ext (SkewList.add_comm a.coeffs b.coeffs)
  add_left_neg := fun a => ext (SkewList.add_left_neg a.coeffs)
  mul_assoc := fun a b c => ext (SkewList.mul_assoc σ δ a.norm b.norm c.norm)
  one_mul := fun a => ext (SkewList.one_mul σ δ a.coeffs)
  mul_one := fun a => ext (SkewList.mul_one σ δ a.norm)
  left_distrib := fun a b c => ext (SkewList.mul_add_right σ δ a.norm b.norm c.norm)
  right_distrib := fun a b c => ext (SkewList.mul_add_left σ δ a.norm b.norm c.norm)

theorem zero_mul (b : SkewPoly D σ δ) : mul zero b = zero := ext rfl

theorem mul_ne_zero {a b : SkewPoly D σ δ} (ha : a ≠ zero) (hb : b ≠ zero) :
    mul a b ≠ zero :=
  ne_zero_iff.mpr (SkewList.mul_ne_nil σ δ a.norm b.norm (ne_zero_iff.mp ha) (ne_zero_iff.mp hb))

theorem len_mul {a b : SkewPoly D σ δ} (ha : a ≠ zero) (hb : b ≠ zero) :
    (mul a b).len = a.len + b.len - 1 :=
  (SkewList.mul_spec σ δ a.norm b.norm (ne_zero_iff.mp ha) (ne_zero_iff.mp hb)).1

theorem len_sub_eq_right {a b : SkewPoly D σ δ} (hlt : a.len < b.len) :
    (sub a b).len = b.len := by
  have hneg_len : (neg b).coeffs.length = b.coeffs.length := SkewList.length_neg b.coeffs
  have hlt' : a.coeffs.length < (neg b).coeffs.length := by rw [hneg_len]; exact hlt
  have h := (SkewList.length_add_eq_right (neg b).norm hlt').1
  exact h.trans hneg_len

-- ---- Constructive Left Division with Remainder ----

private theorem leftDivMod_aux (Q : SkewPoly D σ δ) (hQ : Q ≠ zero) :
    ∀ (n : Nat) (P : SkewPoly D σ δ), P.len ≤ n →
      ∃ q r : SkewPoly D σ δ, P = add (mul q Q) r ∧ (r = zero ∨ r.len < Q.len) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have hP0 : P = zero := len_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hP)
    exact ⟨zero, zero, by rw [hP0]; exact ext rfl, Or.inl rfl⟩
  | succ k ih =>
    intro P hP
    by_cases hlt : P.len < Q.len
    · exact ⟨zero, P, by show P = add (mul zero Q) P; rw [zero_mul]; exact (ext (SkewList.add_nil_left P.coeffs)).symm, Or.inr hlt⟩
    · have hge : Q.len ≤ P.len := Nat.le_of_not_lt hlt
      have hQpos : 1 ≤ Q.len := len_pos_of_ne_zero hQ
      have hPne : P ≠ zero := by
        intro h0; have hz : (zero : SkewPoly D σ δ).len = 0 := rfl; rw [h0, hz] at hge; omega
      let d := P.len - Q.len
      have ha : P.leadCoeff ≠ CoreRing.zero := SkewList.leadCoeff_ne_zero P.norm (ne_zero_iff.mp hPne)
      have hb : Q.leadCoeff ≠ CoreRing.zero := SkewList.leadCoeff_ne_zero Q.norm (ne_zero_iff.mp hQ)
      have hsb : σ.iter d Q.leadCoeff ≠ CoreRing.zero := σ.iter_ne_zero d hb
      let c := CoreRing.mul P.leadCoeff (CoreDivRing.inv (σ.iter d Q.leadCoeff))
      have hc : c ≠ CoreRing.zero := CoreDivRing.mul_ne_zero ha (CoreDivRing.inv_ne_zero hsb)
      let M : SkewPoly D σ δ := monomial d c
      have hMne : M ≠ zero := ne_zero_iff.mpr (SkewList.monomial_ne_nil d hc)
      have hMlen : M.len = d + 1 := SkewList.length_monomial d hc
      have hMlc : M.leadCoeff = c := SkewList.leadCoeff_monomial d hc
      have hMQ_spec := SkewList.mul_spec σ δ M.norm Q.norm (ne_zero_iff.mp hMne) (ne_zero_iff.mp hQ)
      have hMQ_len : P.coeffs.length = (mul M Q).coeffs.length := by
        have h1 : (mul M Q).coeffs.length = M.len + Q.len - 1 := hMQ_spec.1
        rw [h1, hMlen]
        have hd : d = P.len - Q.len := rfl
        rw [hd]
        change P.len = P.len - Q.len + 1 + Q.len - 1
        omega
      have hMQ_lc : P.leadCoeff = (mul M Q).leadCoeff := by
        have h1 : (mul M Q).leadCoeff = CoreRing.mul M.leadCoeff (σ.iter (M.len - 1) Q.leadCoeff) := hMQ_spec.2
        rw [h1, hMlc, hMlen, Nat.add_sub_cancel]
        show P.leadCoeff = CoreRing.mul (CoreRing.mul P.leadCoeff (CoreDivRing.inv (σ.iter d Q.leadCoeff))) (σ.iter d Q.leadCoeff)
        rw [CoreRing.mul_assoc, CoreDivRing.inv_mul_cancel hsb, CoreRing.mul_one]
      let P' := sub P (mul M Q)
      have hP'_lt : P'.len < P.len :=
        SkewList.length_sub_lt_of_same_lead P.norm (mul M Q).norm (ne_zero_iff.mp hPne) hMQ_len hMQ_lc
      have hP'_le : P'.len ≤ k := by omega
      obtain ⟨q', r, hdecomp, hr⟩ := ih P' hP'_le
      refine ⟨add M q', r, ?_, hr⟩
      -- P = (M + q') * Q + r, since P' = P - M*Q = q'*Q + r
      have hadd : add P' (mul M Q) = P := by
        show CoreRing.add (CoreRing.add P (CoreRing.neg (mul M Q))) (mul M Q) = P
        rw [CoreRing.add_assoc, CoreRing.add_left_neg, CoreRing.add_zero]
      have heq : P = add (mul M Q) P' := by rw [← hadd]; exact CoreRing.add_comm P' (mul M Q)
      rw [heq, hdecomp]
      show CoreRing.add (mul M Q) (CoreRing.add (mul q' Q) r) = CoreRing.add (mul (add M q') Q) r
      rw [← CoreRing.add_assoc]
      congr 1
      exact (CoreRing.right_distrib M q' Q).symm

/-- Constructive left division with remainder in `D[T; σ, δ]`. -/
theorem leftDivMod (P Q : SkewPoly D σ δ) (hQ : Q ≠ zero) :
    ∃ q r : SkewPoly D σ δ, P = add (mul q Q) r ∧ (r = zero ∨ r.len < Q.len) :=
  leftDivMod_aux Q hQ P.len P (Nat.le_refl _)

-- ---- Constructive Left Euclidean Algorithm for the Left Ore Condition ----

private theorem leftOre_loop (A B : SkewPoly D σ δ) :
    ∀ (n : Nat) (R0 R1 U0 V0 U1 V1 : SkewPoly D σ δ),
      R1.len ≤ n →
      R0 ≠ zero → R1 ≠ zero → R1.len < R0.len →
      U0 ≠ zero → U1 ≠ zero → U0.len < U1.len →
      add (mul U0 A) (mul V0 B) = R0 →
      add (mul U1 A) (mul V1 B) = R1 →
      ∃ q r : SkewPoly D σ δ, q ≠ zero ∧ mul q A = mul r B := by
  intro n
  induction n with
  | zero =>
    intro R0 R1 _ _ _ _ hle _ hR1 _ _ _ _ _ _
    exact absurd (len_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)) hR1
  | succ k ih =>
    intro R0 R1 U0 V0 U1 V1 hle hR0 hR1 hRlt hU0 hU1 hUlt hEq0 hEq1
    obtain ⟨Q, R2, hdiv, hR2⟩ := leftDivMod R0 R1 hR1
    -- Q ≠ 0 and Q.len ≥ 2 because R1.len < R0.len
    have hQne : Q ≠ zero := by
      intro hQ0
      rw [hQ0, zero_mul] at hdiv
      have hR0eq : R0 = R2 := by
        have h1 : add zero R2 = R2 := CoreRing.zero_add R2
        rw [h1] at hdiv; exact hdiv
      rcases hR2 with h2 | h2
      · exact hR0 (hR0eq.trans h2)
      · rw [← hR0eq] at h2; omega
    have hQge2 : 2 ≤ Q.len := by
      have hQR1_len : (mul Q R1).len = Q.len + R1.len - 1 := len_mul hQne hR1
      have hR0_le : R0.len ≤ max (mul Q R1).len R2.len := by
        rw [hdiv]; exact SkewList.length_add_le (mul Q R1).coeffs R2.coeffs
      have hQpos : 1 ≤ Q.len := len_pos_of_ne_zero hQne
      have hR1pos : 1 ≤ R1.len := len_pos_of_ne_zero hR1
      rcases hR2 with h2 | h2
      · rw [h2] at hR0_le; simp [len, zero] at hR0_le; unfold len at *; omega
      · unfold len at *; omega
    let U2 := sub U0 (mul Q U1)
    let V2 := sub V0 (mul Q V1)
    have hQU1_ne : mul Q U1 ≠ zero := mul_ne_zero hQne hU1
    have hQU1_len : (mul Q U1).len = Q.len + U1.len - 1 := len_mul hQne hU1
    have hU1pos : 1 ≤ U1.len := len_pos_of_ne_zero hU1
    have hU0_lt_QU1 : U0.len < (mul Q U1).len := by omega
    have hU2_len : U2.len = (mul Q U1).len := len_sub_eq_right hU0_lt_QU1
    have hU1_lt_U2 : U1.len < U2.len := by rw [hU2_len, hQU1_len]; omega
    have hU2_ne : U2 ≠ zero := by
      intro h0; rw [h0] at hU1_lt_U2; simp [len, zero] at hU1_lt_U2
    have hEq2 : add (mul U2 A) (mul V2 B) = R2 := by
      -- (U0 - Q U1) A + (V0 - Q V1) B = (U0 A + V0 B) - Q (U1 A + V1 B) = R0 - Q R1 = R2
      have h1 : CoreRing.add (mul U2 A) (mul V2 B) =
          CoreRing.sub (CoreRing.add (mul U0 A) (mul V0 B))
            (mul Q (CoreRing.add (mul U1 A) (mul V1 B))) := by
        show CoreRing.add (CoreRing.mul (CoreRing.sub U0 (CoreRing.mul Q U1)) A)
               (CoreRing.mul (CoreRing.sub V0 (CoreRing.mul Q V1)) B) =
             CoreRing.sub (CoreRing.add (CoreRing.mul U0 A) (CoreRing.mul V0 B))
               (CoreRing.mul Q (CoreRing.add (CoreRing.mul U1 A) (CoreRing.mul V1 B)))
        rw [CoreRing.right_distrib_sub, CoreRing.right_distrib_sub,
            CoreRing.left_distrib, CoreRing.mul_assoc, CoreRing.mul_assoc]
        unfold CoreRing.sub
        rw [CoreRing.neg_add]
        -- Goal: (a + -c) + (b + -d) = (a + b) + (-c + -d)
        rw [CoreRing.add_assoc, ← CoreRing.add_assoc (CoreRing.neg (CoreRing.mul Q (CoreRing.mul U1 A))),
            CoreRing.add_comm (CoreRing.neg (CoreRing.mul Q (CoreRing.mul U1 A))),
            CoreRing.add_assoc (CoreRing.mul V0 B), ← CoreRing.add_assoc]
      have h2 : CoreRing.sub R0 (mul Q R1) = R2 := by
        rw [hdiv]
        show CoreRing.add (CoreRing.add (mul Q R1) R2) (CoreRing.neg (mul Q R1)) = R2
        rw [CoreRing.add_comm (mul Q R1) R2, CoreRing.add_assoc, CoreRing.add_right_neg, CoreRing.add_zero]
      show CoreRing.add (mul U2 A) (mul V2 B) = R2
      rw [h1]
      have hEq0' : CoreRing.add (mul U0 A) (mul V0 B) = R0 := hEq0
      have hEq1' : CoreRing.add (mul U1 A) (mul V1 B) = R1 := hEq1
      rw [hEq0', hEq1', h2]
    rcases hR2 with hR2_zero | hR2_lt
    · refine ⟨U2, neg V2, hU2_ne, ?_⟩
      rw [hR2_zero] at hEq2
      have hneg : CoreRing.neg (CoreRing.mul U2 A) = CoreRing.mul V2 B :=
        CoreRing.neg_eq_of_add_eq_zero hEq2
      show CoreRing.mul U2 A = CoreRing.mul (CoreRing.neg V2) B
      rw [CoreRing.neg_mul, ← hneg, CoreRing.neg_neg]
    · by_cases hR2_z : R2 = zero
      · refine ⟨U2, neg V2, hU2_ne, ?_⟩
        rw [hR2_z] at hEq2
        have hneg : CoreRing.neg (CoreRing.mul U2 A) = CoreRing.mul V2 B :=
          CoreRing.neg_eq_of_add_eq_zero hEq2
        show CoreRing.mul U2 A = CoreRing.mul (CoreRing.neg V2) B
        rw [CoreRing.neg_mul, ← hneg, CoreRing.neg_neg]
      · exact ih R1 R2 U1 V1 U2 V2 (by omega) hR1 hR2_z hR2_lt hU1 hU2_ne hU1_lt_U2 hEq1 hEq2

private theorem left_ore_ge {A B : SkewPoly D σ δ}
    (_hA : A ≠ zero) (hB : B ≠ zero) (_hge : B.len ≤ A.len) :
    ∃ q r : SkewPoly D σ δ, q ≠ zero ∧ mul q A = mul r B := by
  obtain ⟨Q1, R2, hdiv1, hR2⟩ := leftDivMod A B hB
  by_cases hR2_z : R2 = zero
  · refine ⟨one, Q1, ?_, ?_⟩
    · intro h; have := congrArg coeffs h; simp [one, zero] at this
    · rw [hR2_z] at hdiv1
      have h1 : add (mul Q1 B) zero = mul Q1 B := CoreRing.add_zero (mul Q1 B)
      rw [h1] at hdiv1
      have h2 : mul one A = A := CoreRing.one_mul A
      rw [h2, hdiv1]
  · have hR2_lt : R2.len < B.len := by
      rcases hR2 with h | h
      · exact absurd h hR2_z
      · exact h
    let U2 : SkewPoly D σ δ := one
    let V2 : SkewPoly D σ δ := neg Q1
    have hU2_ne : U2 ≠ zero := fun h => by
      have := congrArg coeffs h; simp [U2, one, zero] at this
    have hEq2 : add (mul U2 A) (mul V2 B) = R2 := by
      show CoreRing.add (CoreRing.mul CoreRing.one A) (CoreRing.mul (CoreRing.neg Q1) B) = R2
      rw [CoreRing.one_mul, CoreRing.neg_mul, hdiv1]
      show CoreRing.add (CoreRing.add (mul Q1 B) R2) (CoreRing.neg (mul Q1 B)) = R2
      rw [CoreRing.add_comm (mul Q1 B) R2, CoreRing.add_assoc, CoreRing.add_right_neg, CoreRing.add_zero]
    -- Second division: B = Q2 * R2 + R3
    obtain ⟨Q2, R3, hdiv2, hR3⟩ := leftDivMod B R2 hR2_z
    have hQ2_ne : Q2 ≠ zero := by
      intro hQ0
      rw [hQ0, zero_mul] at hdiv2
      have hBeq : B = R3 := by
        have h1 : add zero R3 = R3 := CoreRing.zero_add R3
        rw [h1] at hdiv2; exact hdiv2
      rcases hR3 with h3 | h3
      · exact hB (hBeq.trans h3)
      · rw [← hBeq] at h3; omega
    have hQ2_ge2 : 2 ≤ Q2.len := by
      have hQR_len : (mul Q2 R2).len = Q2.len + R2.len - 1 := len_mul hQ2_ne hR2_z
      have hB_le : B.len ≤ max (mul Q2 R2).len R3.len := by
        rw [hdiv2]; exact SkewList.length_add_le (mul Q2 R2).coeffs R3.coeffs
      have hQ2pos : 1 ≤ Q2.len := len_pos_of_ne_zero hQ2_ne
      have hR2pos : 1 ≤ R2.len := len_pos_of_ne_zero hR2_z
      rcases hR3 with h3 | h3
      · rw [h3] at hB_le; simp [len, zero] at hB_le; unfold len at *; omega
      · unfold len at *; omega
    let U3 := neg Q2
    let V3 := add one (mul Q2 Q1)
    have hU3_ne : U3 ≠ zero := by
      intro h0
      have hlen : U3.len = Q2.len := SkewList.length_neg Q2.coeffs
      rw [h0] at hlen; simp [len, zero] at hlen; unfold len at *; omega
    have hU2_lt_U3 : U2.len < U3.len := by
      have hlen : U3.len = Q2.len := SkewList.length_neg Q2.coeffs
      have h1 : U2.len = 1 := rfl
      omega
    have hEq3 : add (mul U3 A) (mul V3 B) = R3 := by
      have h1 : CoreRing.add (mul U3 A) (mul V3 B) = CoreRing.sub B (mul Q2 R2) := by
        rw [← hEq2]
        show CoreRing.add (CoreRing.mul (CoreRing.neg Q2) A)
               (CoreRing.mul (CoreRing.add CoreRing.one (CoreRing.mul Q2 Q1)) B) =
             CoreRing.sub B (CoreRing.mul Q2 (CoreRing.add (CoreRing.mul CoreRing.one A) (CoreRing.mul (CoreRing.neg Q1) B)))
        rw [CoreRing.neg_mul, CoreRing.right_distrib, CoreRing.one_mul, CoreRing.mul_assoc,
            CoreRing.left_distrib, CoreRing.one_mul, CoreRing.neg_mul Q1 B, CoreRing.mul_neg]
        unfold CoreRing.sub
        rw [CoreRing.neg_add, CoreRing.neg_neg]
        rw [CoreRing.add_comm (CoreRing.neg (CoreRing.mul Q2 A)),
            CoreRing.add_assoc, CoreRing.add_comm (CoreRing.mul Q2 (CoreRing.mul Q1 B))]
      have h2 : CoreRing.sub B (mul Q2 R2) = R3 := by
        rw [hdiv2]
        show CoreRing.add (CoreRing.add (mul Q2 R2) R3) (CoreRing.neg (mul Q2 R2)) = R3
        rw [CoreRing.add_comm (mul Q2 R2) R3, CoreRing.add_assoc, CoreRing.add_right_neg, CoreRing.add_zero]
      show CoreRing.add (mul U3 A) (mul V3 B) = R3
      rw [h1, h2]
    rcases hR3 with hR3_zero | hR3_lt
    · refine ⟨U3, neg V3, hU3_ne, ?_⟩
      rw [hR3_zero] at hEq3
      have hneg : CoreRing.neg (CoreRing.mul U3 A) = CoreRing.mul V3 B :=
        CoreRing.neg_eq_of_add_eq_zero hEq3
      show CoreRing.mul U3 A = CoreRing.mul (CoreRing.neg V3) B
      rw [CoreRing.neg_mul, ← hneg, CoreRing.neg_neg]
    · by_cases hR3_z : R3 = zero
      · refine ⟨U3, neg V3, hU3_ne, ?_⟩
        rw [hR3_z] at hEq3
        have hneg : CoreRing.neg (CoreRing.mul U3 A) = CoreRing.mul V3 B :=
          CoreRing.neg_eq_of_add_eq_zero hEq3
        show CoreRing.mul U3 A = CoreRing.mul (CoreRing.neg V3) B
        rw [CoreRing.neg_mul, ← hneg, CoreRing.neg_neg]
      · exact leftOre_loop A B R3.len R2 R3 U2 V2 U3 V3 (Nat.le_refl _)
          hR2_z hR3_z hR3_lt hU2_ne hU3_ne hU2_lt_U3 hEq2 hEq3

/-- **Left Ore Condition for `SkewPoly D σ δ`**:
    For any nonzero `A, B ∈ D[T; σ, δ]`, there exist `q, r ∈ D[T; σ, δ]` with `q ≠ 0`
    and `q · A = r · B`. -/
theorem left_ore {A B : SkewPoly D σ δ} (hA : A ≠ zero) (hB : B ≠ zero) :
    ∃ q r : SkewPoly D σ δ, q ≠ zero ∧ mul q A = mul r B := by
  by_cases hge : B.len ≤ A.len
  · exact left_ore_ge hA hB hge
  · have hle : A.len ≤ B.len := Nat.le_of_lt (Nat.lt_of_not_ge hge)
    obtain ⟨q', r', hq', heq⟩ := left_ore_ge hB hA hle
    have hr' : r' ≠ zero := by
      intro hr0
      rw [hr0, zero_mul] at heq
      exact mul_ne_zero hq' hB heq
    exact ⟨r', q', hr', heq.symm⟩

-- ============================================================================
-- Instantiation of CorePushforward.LeftOreAlgebra
-- ============================================================================

/-- Every Ore extension `D[T; σ, δ]` over a division ring `D` is a
    `CorePushforward.LeftOreAlgebra`. -/
def toLeftOreAlgebra (D : Type u) [CoreDivRing D]
    (σ : InjRingEndo D) (δ : SkewDeriv σ) :
    CorePushforward.LeftOreAlgebra (SkewPoly D σ δ) where
  zero := zero
  mul := mul
  mul_assoc := CoreRing.mul_assoc
  zero_mul := zero_mul
  mul_ne_zero := fun ha hb => mul_ne_zero ha hb
  left_ore := fun ha hb => left_ore ha hb

-- ============================================================================
-- Instantiation of CorePushforward.OreAction on any SkewModule σ δ M
-- ============================================================================

section Action

variable {M : Type v} (mod : SkewModule σ δ M)

def evalList : List D → M → M
  | [], _ => mod.mzero
  | a :: ps, m => mod.madd (mod.smul a m) (evalList ps (mod.top m))

theorem evalList_scons (a : D) (ps : List D) (m : M) :
    evalList mod (SkewList.scons a ps) m = mod.madd (mod.smul a m) (evalList mod ps (mod.top m)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    by_cases ha : a = CoreRing.zero
    · rw [ite_eq_left ha, ha]; simp [evalList, mod.zero_smul, mod.mzero_add]
    · rw [ite_eq_right ha]; rfl
  | cons _ _ => rfl

theorem evalList_add {p q : List D} (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) (m : M) :
    evalList mod (SkewList.add p q) m = mod.madd (evalList mod p m) (evalList mod q m) := by
  induction p generalizing q m with
  | nil => simp [SkewList.add, evalList, mod.mzero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add, evalList, mod.madd_zero]
    | cons b qs =>
      show evalList mod (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) m = _
      rw [evalList_scons, mod.add_smul, ih (SkewList.normalized_tail hp) (SkewList.normalized_tail hq)]
      show mod.madd (mod.madd (mod.smul a m) (mod.smul b m))
             (mod.madd (evalList mod ps (mod.top m)) (evalList mod qs (mod.top m))) =
           mod.madd (mod.madd (mod.smul a m) (evalList mod ps (mod.top m)))
             (mod.madd (mod.smul b m) (evalList mod qs (mod.top m)))
      rw [mod.madd_assoc, ← mod.madd_assoc (mod.smul b m),
          mod.madd_comm (mod.smul b m) (evalList mod ps (mod.top m)),
          mod.madd_assoc (evalList mod ps (mod.top m)), ← mod.madd_assoc]

theorem evalList_smul (c : D) {p : List D} (hp : SkewList.Normalized p) (m : M) :
    evalList mod (SkewList.smul c p) m = mod.smul c (evalList mod p m) := by
  induction p generalizing m with
  | nil => simp [SkewList.smul_nil, evalList, mod.smul_zero]
  | cons a ps ih =>
    have hpa : a :: ps = SkewList.scons a ps := (SkewList.scons_eq_cons_of_norm hp).symm
    rw [hpa, SkewList.smul_scons, evalList_scons, evalList_scons,
        mod.smul_add, mod.mul_smul, ih (SkewList.normalized_tail hp)]

theorem evalList_addConst (c : D) {p : List D} (hp : SkewList.Normalized p) (m : M) :
    evalList mod (SkewList.addConst c p) m = mod.madd (mod.smul c m) (evalList mod p m) := by
  rw [SkewList.addConst_eq_add c hp, evalList_add mod (SkewList.normalized_const c) hp]
  congr 1
  show evalList mod (SkewList.scons c []) m = mod.smul c m
  rw [evalList_scons, evalList, mod.madd_zero]

theorem evalList_mulT {p : List D} (hp : SkewList.Normalized p) (m : M) :
    evalList mod (SkewList.mulT σ δ p) m = mod.top (evalList mod p m) := by
  induction p generalizing m with
  | nil => simp [SkewList.mulT, evalList, mod.top_zero]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    show evalList mod (SkewList.scons (δ.toFun a) (SkewList.addConst (σ.toFun a) (SkewList.mulT σ δ ps))) m =
         mod.top (mod.madd (mod.smul a m) (evalList mod ps (mod.top m)))
    rw [evalList_scons, evalList_addConst mod (σ.toFun a) (SkewList.normalized_mulT σ δ hps),
        ih hps, mod.top_add, mod.top_smul, mod.madd_assoc]
    rw [← mod.madd_assoc (mod.smul (δ.toFun a) m),
        mod.madd_comm (mod.smul (δ.toFun a) m) (mod.smul (σ.toFun a) (mod.top m)),
        mod.madd_assoc]

theorem evalList_mul {p q : List D} (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) (m : M) :
    evalList mod (SkewList.mul σ δ p q) m = evalList mod p (evalList mod q m) := by
  induction p generalizing q m with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hmtq := SkewList.normalized_mulT σ δ hq
    show evalList mod (SkewList.add (SkewList.smul a q) (SkewList.mul σ δ ps (SkewList.mulT σ δ q))) m =
         mod.madd (mod.smul a (evalList mod q m)) (evalList mod ps (mod.top (evalList mod q m)))
    rw [evalList_add mod (SkewList.normalized_smul a hq) (SkewList.normalized_mul σ δ hps hmtq),
        evalList_smul mod a hq, ih hps hmtq, evalList_mulT mod hq]

theorem evalList_zero_elem (p : List D) : evalList mod p mod.mzero = mod.mzero := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    show mod.madd (mod.smul a mod.mzero) (evalList mod ps (mod.top mod.mzero)) = mod.mzero
    rw [mod.smul_zero, mod.top_zero, ih, mod.mzero_add]

/-- Every `SkewModule σ δ M` induces a `CorePushforward.OreAction` of `D[T; σ, δ]` on `M`. -/
def toOreAction : CorePushforward.OreAction (toLeftOreAlgebra D σ δ) M where
  eval := fun P m => evalList mod P.coeffs m
  eval_mul := fun P Q m => evalList_mul mod P.norm Q.norm m

theorem toOreAction_eval_zero (P : SkewPoly D σ δ) :
    (toOreAction mod).eval P mod.mzero = mod.mzero :=
  evalList_zero_elem mod P.coeffs

end Action

end SkewPoly

end CoreConcrete
