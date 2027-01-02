import CoreAlgebra
import SkewPoly

/-!
# Commutative Polynomials `Poly K` and Rational Function Field `RatFunc K` (Pure Lean 4 Core)

Constructs:
1. Commutative polynomial ring `Poly K := SkewPoly K id 0` over any `CoreField K`,
   proving `mul_comm`, formal derivation `deriv`, dilation automorphism `substScale c` (`x ↦ c·x`),
   and Mahler endomorphism `substPow m` (`x ↦ x^m`, `m ≥ 1`).
2. Rational function field `RatFunc K` as the field of fractions of `Poly K` via `Quot`,
   proving `CoreField (RatFunc K)` (with decidable equality via cross-multiplication).
3. Lifted operators on `RatFunc K`:
   - `RatFunc.deriv : SkewDeriv (InjRingEndo.id (RatFunc K))` (`d/dx`)
   - `RatFunc.substScale c hc : InjRingEndo (RatFunc K)` (`x ↦ c·x`)
   - `RatFunc.substPow m hm : InjRingEndo (RatFunc K)` (`x ↦ x^m`)

Zero Mathlib, zero Std/Batteries, zero `sorry`. Uses `Quot.sound` (and `propext` via `Quot`)
only for the fraction-field quotient `RatFunc K`.
-/

namespace CoreConcrete

universe u

/-- Commutative polynomials `K[x]` as the untwisted `SkewPoly K id 0`. -/
abbrev Poly (K : Type u) [CoreField K] :=
  SkewPoly K (InjRingEndo.id K) (SkewDeriv.zero (InjRingEndo.id K))

namespace Poly

variable {K : Type u} [CoreField K]

private abbrev idE : InjRingEndo K := InjRingEndo.id K
private abbrev zeroD : SkewDeriv (idE (K := K)) := SkewDeriv.zero idE

theorem mulT_eq_scons_zero {p : List K} (hp : SkewList.Normalized p) :
    SkewList.mulT idE zeroD p = SkewList.scons CoreRing.zero p := by
  induction p with
  | nil => simp [SkewList.mulT, SkewList.scons]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    show SkewList.scons CoreRing.zero (SkewList.addConst a (SkewList.mulT idE zeroD ps)) =
         SkewList.scons CoreRing.zero (a :: ps)
    rw [ih hps]
    cases ps with
    | nil =>
      have ha : a ≠ CoreRing.zero := hp
      simp [SkewList.scons, SkewList.addConst, ha]
    | cons b ys =>
      show SkewList.scons CoreRing.zero (SkewList.scons (CoreRing.add a CoreRing.zero) (b :: ys)) =
           SkewList.scons CoreRing.zero (a :: b :: ys)
      rw [CoreRing.add_zero]; rfl

theorem mul_scons_zero_right {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    SkewList.mul idE zeroD p (SkewList.scons CoreRing.zero q) =
      SkewList.scons CoreRing.zero (SkewList.mul idE zeroD p q) := by
  induction p generalizing q with
  | nil => simp [SkewList.mul, SkewList.scons]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hsq := SkewList.normalized_scons (CoreRing.zero : K) hq
    show SkewList.add (SkewList.smul a (SkewList.scons CoreRing.zero q))
           (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD (SkewList.scons CoreRing.zero q))) =
         SkewList.scons CoreRing.zero
           (SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)))
    rw [mulT_eq_scons_zero hsq, mulT_eq_scons_zero hq,
        SkewList.smul_scons, CoreRing.mul_zero,
        ih hps hsq,
        SkewList.add_scons_scons, CoreRing.zero_add]

theorem mul_smul_right (b : K) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    SkewList.mul idE zeroD p (SkewList.smul b q) = SkewList.smul b (SkewList.mul idE zeroD p q) := by
  induction p generalizing q with
  | nil => simp [SkewList.mul, SkewList.smul_nil]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hbq := SkewList.normalized_smul b hq
    show SkewList.add (SkewList.smul a (SkewList.smul b q))
           (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD (SkewList.smul b q))) =
         SkewList.smul b (SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)))
    rw [SkewList.smul_add b (SkewList.normalized_smul a hq)
          (SkewList.normalized_mul idE zeroD hps (SkewList.normalized_mulT idE zeroD hq))]
    rw [← SkewList.mul_smul, CoreField.mul_comm a b, SkewList.mul_smul]
    rw [mulT_eq_scons_zero hbq, mulT_eq_scons_zero hq]
    have hcomm : SkewList.scons CoreRing.zero (SkewList.smul b q) =
                 SkewList.smul b (SkewList.scons CoreRing.zero q) := by
      rw [SkewList.smul_scons, CoreRing.mul_zero]
    rw [hcomm, ih hps (SkewList.normalized_scons CoreRing.zero hq)]

theorem mul_comm_list {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    SkewList.mul idE zeroD p q = SkewList.mul idE zeroD q p := by
  induction p generalizing q with
  | nil => rw [SkewList.mul, SkewList.mul_nil_right]
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hpa : a :: ps = SkewList.scons a ps := (SkewList.scons_eq_cons_of_norm hp).symm
    show SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)) =
         SkewList.mul idE zeroD q (a :: ps)
    rw [mulT_eq_scons_zero hq, mul_scons_zero_right hps hq, ih hps hq]
    have hstep : SkewList.mul idE zeroD q (SkewList.scons a ps) =
        SkewList.add (SkewList.smul a q) (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD q ps)) := by
      have hdecomp : SkewList.scons a ps =
          SkewList.add (SkewList.smul a [CoreRing.one]) (SkewList.scons CoreRing.zero ps) := by
        have h1 : SkewList.smul a [CoreRing.one] = SkewList.scons a [] := by
          unfold SkewList.smul SkewList.scons
          if ha : a = CoreRing.zero then simp [ha] else simp [ha, CoreRing.mul_one]
        rw [h1, SkewList.add_scons_scons, CoreRing.add_zero, SkewList.add_nil_left]
      rw [hdecomp,
          SkewList.mul_add_right idE zeroD hq
            (SkewList.normalized_smul a (show SkewList.Normalized ([CoreRing.one] : List K) from CoreDivRing.zero_ne_one.symm))
            (SkewList.normalized_scons CoreRing.zero hps),
          mul_smul_right a hq (show SkewList.Normalized ([CoreRing.one] : List K) from CoreDivRing.zero_ne_one.symm),
          SkewList.mul_one idE zeroD hq,
          mul_scons_zero_right hq hps]
    rw [hpa, hstep]

theorem mul_comm (p q : Poly K) : SkewPoly.mul p q = SkewPoly.mul q p :=
  SkewPoly.ext (mul_comm_list p.norm q.norm)

instance : CoreCommRing (Poly K) where
  mul_comm := mul_comm

theorem mul_left_cancel {a b c : Poly K} (hc : c ≠ SkewPoly.zero)
    (h : SkewPoly.mul c a = SkewPoly.mul c b) : a = b := by
  apply CoreRing.eq_of_sub_eq_zero
  have h1 : SkewPoly.mul c (CoreRing.sub a b) = SkewPoly.zero := by
    show CoreRing.mul c (CoreRing.sub a b) = CoreRing.zero
    rw [CoreRing.left_distrib_sub]
    have h' : CoreRing.mul c a = CoreRing.mul c b := h
    rw [h', CoreRing.sub_self]
  refine Decidable.byCases (p := CoreRing.sub a b = SkewPoly.zero) (fun hab => ?_) (fun hab => ?_)
  · exact hab
  · exact False.elim (SkewPoly.mul_ne_zero hc hab h1)

theorem mul_right_cancel {a b c : Poly K} (hc : c ≠ SkewPoly.zero)
    (h : SkewPoly.mul a c = SkewPoly.mul b c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

-- ---- Formal derivation d/dx on Poly K ----

def derivList : List K → List K
  | [] => []
  | _ :: ps => SkewList.add ps (SkewList.scons CoreRing.zero (derivList ps))

theorem normalized_derivList {p : List K} (hp : SkewList.Normalized p) :
    SkewList.Normalized (derivList p) := by
  induction p with
  | nil => trivial
  | cons _ ps ih =>
    have hps := SkewList.normalized_tail hp
    exact SkewList.normalized_add hps (SkewList.normalized_scons CoreRing.zero (ih hps))

theorem derivList_scons (a : K) (ps : List K) :
    derivList (SkewList.scons a ps) = SkewList.add ps (SkewList.scons CoreRing.zero (derivList ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then simp [ha, derivList, SkewList.add] else simp [ha, derivList, SkewList.add, SkewList.scons]
  | cons _ _ => rfl

theorem derivList_add {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    derivList (SkewList.add p q) = SkewList.add (derivList p) (derivList q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add_nil_right, derivList]
    | cons b qs =>
      have hps := SkewList.normalized_tail hp
      have hqs := SkewList.normalized_tail hq
      show derivList (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) =
           SkewList.add (SkewList.add ps (SkewList.scons CoreRing.zero (derivList ps)))
                        (SkewList.add qs (SkewList.scons CoreRing.zero (derivList qs)))
      rw [derivList_scons, ih hps hqs]
      have hsc : SkewList.scons (CoreRing.zero : K) (SkewList.add (derivList ps) (derivList qs)) =
          SkewList.add (SkewList.scons CoreRing.zero (derivList ps))
                       (SkewList.scons CoreRing.zero (derivList qs)) := by
        rw [SkewList.add_scons_scons, CoreRing.zero_add]
      rw [hsc]
      have h1 := SkewList.normalized_scons (CoreRing.zero : K) (normalized_derivList hps)
      have h2 := SkewList.normalized_scons (CoreRing.zero : K) (normalized_derivList hqs)
      rw [SkewList.add_assoc hps hqs (SkewList.normalized_add h1 h2),
          ← SkewList.add_assoc hqs h1 h2,
          SkewList.add_comm qs (SkewList.scons CoreRing.zero (derivList ps)),
          SkewList.add_assoc h1 hqs h2,
          ← SkewList.add_assoc hps h1 (SkewList.normalized_add hqs h2)]

theorem derivList_smul (c : K) {p : List K} (hp : SkewList.Normalized p) :
    derivList (SkewList.smul c p) = SkewList.smul c (derivList p) := by
  induction p with
  | nil => simp [SkewList.smul_nil, derivList]
  | cons a ps ih =>
    have hpa : a :: ps = SkewList.scons a ps := (SkewList.scons_eq_cons_of_norm hp).symm
    have hps := SkewList.normalized_tail hp
    rw [hpa, SkewList.smul_scons, derivList_scons, derivList_scons,
        SkewList.smul_add c hps (SkewList.normalized_scons CoreRing.zero (normalized_derivList hps)),
        SkewList.smul_scons, CoreRing.mul_zero, ih hps]

theorem derivList_mul {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    derivList (SkewList.mul idE zeroD p q) =
      SkewList.add (SkewList.mul idE zeroD p (derivList q))
                   (SkewList.mul idE zeroD (derivList p) q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hdq := normalized_derivList hq
    have hdps := normalized_derivList hps
    have h1 : SkewList.mul idE zeroD (a :: ps) q =
        SkewList.add (SkewList.smul a q) (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps q)) := by
      show SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)) = _
      rw [mulT_eq_scons_zero hq, mul_scons_zero_right hps hq]
    have h2 : SkewList.mul idE zeroD (a :: ps) (derivList q) =
        SkewList.add (SkewList.smul a (derivList q))
          (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps (derivList q))) := by
      show SkewList.add (SkewList.smul a (derivList q))
             (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD (derivList q))) = _
      rw [mulT_eq_scons_zero hdq, mul_scons_zero_right hps hdq]
    have h3 : SkewList.mul idE zeroD (derivList (a :: ps)) q =
        SkewList.add (SkewList.mul idE zeroD ps q)
          (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD (derivList ps) q)) := by
      show SkewList.mul idE zeroD (SkewList.add ps (SkewList.scons CoreRing.zero (derivList ps))) q = _
      rw [SkewList.mul_add_left idE zeroD hps (SkewList.normalized_scons CoreRing.zero hdps) hq]
      congr 1
      rw [SkewList.mul_scons, SkewList.smul_zero_coeff, SkewList.add_nil_left,
          mulT_eq_scons_zero hq, mul_scons_zero_right hdps hq]
    rw [h1, h2, h3,
        derivList_add (SkewList.normalized_smul a hq)
          (SkewList.normalized_scons CoreRing.zero (SkewList.normalized_mul idE zeroD hps hq)),
        derivList_smul a hq, derivList_scons, ih hps hq]
    have hsc : SkewList.scons (CoreRing.zero : K)
        (SkewList.add (SkewList.mul idE zeroD ps (derivList q)) (SkewList.mul idE zeroD (derivList ps) q)) =
        SkewList.add (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps (derivList q)))
                     (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD (derivList ps) q)) := by
      rw [SkewList.add_scons_scons, CoreRing.zero_add]
    rw [hsc]
    have nA := SkewList.normalized_smul a hdq
    have nB := SkewList.normalized_mul idE zeroD hps hq
    have nC := SkewList.normalized_scons (CoreRing.zero : K) (SkewList.normalized_mul idE zeroD hps hdq)
    have nD := SkewList.normalized_scons (CoreRing.zero : K) (SkewList.normalized_mul idE zeroD hdps hq)
    rw [← SkewList.add_assoc nB nC nD,
        SkewList.add_comm (SkewList.mul idE zeroD ps q) (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps (derivList q))),
        SkewList.add_assoc nC nB nD,
        ← SkewList.add_assoc nA nC (SkewList.normalized_add nB nD)]

def deriv (p : Poly K) : Poly K := ⟨derivList p.coeffs, normalized_derivList p.norm⟩

theorem deriv_add (p q : Poly K) : deriv (CoreRing.add p q) = CoreRing.add (deriv p) (deriv q) :=
  SkewPoly.ext (derivList_add p.norm q.norm)

theorem deriv_mul (p q : Poly K) :
    deriv (CoreRing.mul p q) = CoreRing.add (CoreRing.mul p (deriv q)) (CoreRing.mul (deriv p) q) :=
  SkewPoly.ext (derivList_mul p.norm q.norm)

-- ---- Dilation automorphism substScale c (x ↦ c · x) on Poly K ----

def substScaleList (c : K) : List K → List K
  | [] => []
  | a :: ps => SkewList.scons a (SkewList.smul c (substScaleList c ps))

theorem normalized_substScaleList (c : K) {p : List K} (hp : SkewList.Normalized p) :
    SkewList.Normalized (substScaleList c p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    exact SkewList.normalized_scons a (SkewList.normalized_smul c (ih (SkewList.normalized_tail hp)))

theorem substScaleList_scons (c a : K) (ps : List K) :
    substScaleList c (SkewList.scons a ps) =
      SkewList.scons a (SkewList.smul c (substScaleList c ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then simp [ha, substScaleList, SkewList.smul_nil] else simp [ha, substScaleList, SkewList.smul_nil, SkewList.scons]
  | cons _ _ => rfl

theorem substScaleList_add (c : K) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    substScaleList c (SkewList.add p q) =
      SkewList.add (substScaleList c p) (substScaleList c q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add_nil_right, substScaleList]
    | cons b qs =>
      have hps := SkewList.normalized_tail hp
      have hqs := SkewList.normalized_tail hq
      show substScaleList c (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) = _
      rw [substScaleList_scons, ih hps hqs,
          SkewList.smul_add c (normalized_substScaleList c hps) (normalized_substScaleList c hqs),
          ← SkewList.add_scons_scons]
      rfl

theorem substScaleList_smul (c b : K) {p : List K} (hp : SkewList.Normalized p) :
    substScaleList c (SkewList.smul b p) = SkewList.smul b (substScaleList c p) := by
  induction p with
  | nil => simp [SkewList.smul_nil, substScaleList]
  | cons a ps ih =>
    have hpa : a :: ps = SkewList.scons a ps := (SkewList.scons_eq_cons_of_norm hp).symm
    have hps := SkewList.normalized_tail hp
    rw [hpa, SkewList.smul_scons, substScaleList_scons, substScaleList_scons,
        SkewList.smul_scons, ih hps, ← SkewList.mul_smul, CoreField.mul_comm c b, SkewList.mul_smul]

theorem substScaleList_mul (c : K) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    substScaleList c (SkewList.mul idE zeroD p q) =
      SkewList.mul idE zeroD (substScaleList c p) (substScaleList c q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hsq := normalized_substScaleList c hq
    have h1 : SkewList.mul idE zeroD (a :: ps) q =
        SkewList.add (SkewList.smul a q) (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps q)) := by
      show SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)) = _
      rw [mulT_eq_scons_zero hq, mul_scons_zero_right hps hq]
    rw [h1,
        substScaleList_add c (SkewList.normalized_smul a hq)
          (SkewList.normalized_scons CoreRing.zero (SkewList.normalized_mul idE zeroD hps hq)),
        substScaleList_smul c a hq, substScaleList_scons, ih hps hq]
    show SkewList.add (SkewList.smul a (substScaleList c q))
           (SkewList.scons CoreRing.zero (SkewList.smul c (SkewList.mul idE zeroD (substScaleList c ps) (substScaleList c q)))) =
         SkewList.mul idE zeroD (SkewList.scons a (SkewList.smul c (substScaleList c ps))) (substScaleList c q)
    rw [SkewList.mul_scons, mulT_eq_scons_zero hsq,
        SkewList.smul_mul idE zeroD c (normalized_substScaleList c hps) (SkewList.normalized_scons CoreRing.zero hsq),
        mul_scons_zero_right (normalized_substScaleList c hps) hsq,
        SkewList.smul_scons, CoreRing.mul_zero]

theorem substScaleList_inv {c : K} (hc : c ≠ CoreRing.zero) {p : List K} (hp : SkewList.Normalized p) :
    substScaleList (CoreDivRing.inv c) (substScaleList c p) = p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    show substScaleList (CoreDivRing.inv c) (SkewList.scons a (SkewList.smul c (substScaleList c ps))) = a :: ps
    rw [substScaleList_scons, substScaleList_smul (CoreDivRing.inv c) c (normalized_substScaleList c hps),
        ← SkewList.mul_smul, CoreDivRing.inv_mul_cancel hc, SkewList.smul_one, ih hps,
        SkewList.scons_eq_cons_of_norm hp]

def substScale (c : K) (p : Poly K) : Poly K :=
  ⟨substScaleList c p.coeffs, normalized_substScaleList c p.norm⟩

theorem substScale_zero (c : K) : substScale c SkewPoly.zero = SkewPoly.zero := SkewPoly.ext rfl

theorem substScale_one (c : K) : substScale c SkewPoly.one = SkewPoly.one :=
  SkewPoly.ext (by
    show SkewList.scons (CoreRing.one : K) (SkewList.smul c []) = [CoreRing.one]
    rw [SkewList.smul_nil]; simp [SkewList.scons, CoreDivRing.zero_ne_one.symm])

theorem substScale_add (c : K) (p q : Poly K) :
    substScale c (SkewPoly.add p q) = SkewPoly.add (substScale c p) (substScale c q) :=
  SkewPoly.ext (substScaleList_add c p.norm q.norm)

theorem substScale_mul (c : K) (p q : Poly K) :
    substScale c (SkewPoly.mul p q) = SkewPoly.mul (substScale c p) (substScale c q) :=
  SkewPoly.ext (substScaleList_mul c p.norm q.norm)

theorem substScale_injective {c : K} (hc : c ≠ CoreRing.zero) {p q : Poly K}
    (h : substScale c p = substScale c q) : p = q := by
  have h1 := congrArg (substScale (CoreDivRing.inv c)) h
  have hp : substScale (CoreDivRing.inv c) (substScale c p) = p :=
    SkewPoly.ext (substScaleList_inv hc p.norm)
  have hq : substScale (CoreDivRing.inv c) (substScale c q) = q :=
    SkewPoly.ext (substScaleList_inv hc q.norm)
  rw [hp, hq] at h1
  exact h1

def substScaleEndo (c : K) (hc : c ≠ CoreRing.zero) : InjRingEndo (Poly K) where
  toFun := substScale c
  map_zero := substScale_zero c
  map_one := substScale_one c
  map_add := substScale_add c
  map_mul := substScale_mul c
  injective := substScale_injective hc

-- ---- Mahler endomorphism substPow m (x ↦ x^m, m ≥ 1) on Poly K ----

theorem normalized_shift (k : Nat) {p : List K} (hp : SkewList.Normalized p) :
    SkewList.Normalized (SkewList.shift k p) := by
  induction k with
  | zero => exact hp
  | succ _ ih => exact SkewList.normalized_scons CoreRing.zero ih

theorem shift_add (k : Nat) (p q : List K) :
    SkewList.shift k (SkewList.add p q) = SkewList.add (SkewList.shift k p) (SkewList.shift k q) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    show SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.add p q)) =
         SkewList.add (SkewList.scons CoreRing.zero (SkewList.shift j p))
                      (SkewList.scons CoreRing.zero (SkewList.shift j q))
    rw [SkewList.add_scons_scons, CoreRing.zero_add, ih]

theorem shift_smul (k : Nat) (c : K) (p : List K) :
    SkewList.shift k (SkewList.smul c p) = SkewList.smul c (SkewList.shift k p) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    show SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.smul c p)) =
         SkewList.smul c (SkewList.scons CoreRing.zero (SkewList.shift j p))
    rw [SkewList.smul_scons, CoreRing.mul_zero, ih]

theorem mul_shift_left (k : Nat) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    SkewList.mul idE zeroD (SkewList.shift k p) q = SkewList.shift k (SkewList.mul idE zeroD p q) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    show SkewList.mul idE zeroD (SkewList.scons CoreRing.zero (SkewList.shift j p)) q =
         SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.mul idE zeroD p q))
    rw [SkewList.mul_scons, SkewList.smul_zero_coeff, SkewList.add_nil_left,
        mulT_eq_scons_zero hq, mul_scons_zero_right (normalized_shift j hp) hq, ih]

theorem scons_injective {a b : K} {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q)
    (h : SkewList.scons a p = SkewList.scons b q) : a = b ∧ p = q := by
  cases p with
  | nil =>
    cases q with
    | nil =>
      unfold SkewList.scons at h
      refine Decidable.byCases (p := a = CoreRing.zero) (fun ha => Decidable.byCases (p := b = CoreRing.zero) (fun hb => ?_) (fun hb => ?_)) (fun ha => Decidable.byCases (p := b = CoreRing.zero) (fun hb => ?_) (fun hb => ?_))
      · exact ⟨ha.trans hb.symm, rfl⟩
      · simp [ha, hb] at h
      · simp [ha, hb] at h
      · simp [ha, hb] at h; exact ⟨h, rfl⟩
    | cons _ _ =>
      unfold SkewList.scons at h
      if ha : a = CoreRing.zero then simp [ha] at h else simp [ha] at h
  | cons x xs =>
    cases q with
    | nil =>
      unfold SkewList.scons at h
      if hb : b = CoreRing.zero then simp [hb] at h else simp [hb] at h
    | cons y ys =>
      simp [SkewList.scons] at h
      exact ⟨h.1, by rw [h.2.1, h.2.2]⟩

theorem shift_injective (k : Nat) {p q : List K} (hp : SkewList.Normalized p) (hq : SkewList.Normalized q)
    (h : SkewList.shift k p = SkewList.shift k q) : p = q := by
  induction k with
  | zero => exact h
  | succ j ih =>
    exact ih (scons_injective (normalized_shift j hp) (normalized_shift j hq) h).2

/-- `substPowList m p` substitutes `x ↦ x^m` (for `m ≥ 1`, `m - 1` zeros inserted between terms). -/
def substPowList (m : Nat) : List K → List K
  | [] => []
  | a :: ps => SkewList.scons a (SkewList.shift (m - 1) (substPowList m ps))

theorem normalized_substPowList (m : Nat) {p : List K} (hp : SkewList.Normalized p) :
    SkewList.Normalized (substPowList m p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    exact SkewList.normalized_scons a (normalized_shift (m - 1) (ih (SkewList.normalized_tail hp)))

theorem substPowList_scons (m : Nat) (a : K) (ps : List K) :
    substPowList m (SkewList.scons a ps) =
      SkewList.scons a (SkewList.shift (m - 1) (substPowList m ps)) := by
  cases ps with
  | nil =>
    unfold SkewList.scons
    if ha : a = CoreRing.zero then simp [ha, substPowList, SkewList.shift_nil] else simp [ha, substPowList, SkewList.shift_nil, SkewList.scons]
  | cons _ _ => rfl

theorem substPowList_add (m : Nat) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    substPowList m (SkewList.add p q) =
      SkewList.add (substPowList m p) (substPowList m q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp [SkewList.add_nil_right, substPowList]
    | cons b qs =>
      have hps := SkewList.normalized_tail hp
      have hqs := SkewList.normalized_tail hq
      show substPowList m (SkewList.scons (CoreRing.add a b) (SkewList.add ps qs)) = _
      rw [substPowList_scons, ih hps hqs, shift_add, ← SkewList.add_scons_scons]
      rfl

theorem substPowList_smul (m : Nat) (c : K) {p : List K} (hp : SkewList.Normalized p) :
    substPowList m (SkewList.smul c p) = SkewList.smul c (substPowList m p) := by
  induction p with
  | nil => simp [SkewList.smul_nil, substPowList]
  | cons a ps ih =>
    have hpa : a :: ps = SkewList.scons a ps := (SkewList.scons_eq_cons_of_norm hp).symm
    have hps := SkewList.normalized_tail hp
    rw [hpa, SkewList.smul_scons, substPowList_scons, substPowList_scons,
        SkewList.smul_scons, ih hps, shift_smul]

theorem substPowList_mul (m : Nat) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q) :
    substPowList m (SkewList.mul idE zeroD p q) =
      SkewList.mul idE zeroD (substPowList m p) (substPowList m q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    have hps := SkewList.normalized_tail hp
    have hsq := normalized_substPowList m hq
    have h1 : SkewList.mul idE zeroD (a :: ps) q =
        SkewList.add (SkewList.smul a q) (SkewList.scons CoreRing.zero (SkewList.mul idE zeroD ps q)) := by
      show SkewList.add (SkewList.smul a q) (SkewList.mul idE zeroD ps (SkewList.mulT idE zeroD q)) = _
      rw [mulT_eq_scons_zero hq, mul_scons_zero_right hps hq]
    rw [h1,
        substPowList_add m (SkewList.normalized_smul a hq)
          (SkewList.normalized_scons CoreRing.zero (SkewList.normalized_mul idE zeroD hps hq)),
        substPowList_smul m a hq, substPowList_scons, ih hps hq]
    show SkewList.add (SkewList.smul a (substPowList m q))
           (SkewList.scons CoreRing.zero (SkewList.shift (m - 1) (SkewList.mul idE zeroD (substPowList m ps) (substPowList m q)))) =
         SkewList.mul idE zeroD (SkewList.scons a (SkewList.shift (m - 1) (substPowList m ps))) (substPowList m q)
    rw [SkewList.mul_scons, mulT_eq_scons_zero hsq,
        mul_shift_left (m - 1) (normalized_substPowList m hps) (SkewList.normalized_scons CoreRing.zero hsq),
        mul_scons_zero_right (normalized_substPowList m hps) hsq]
    have hcomm : ∀ (k : Nat) (r : List K),
        SkewList.scons (CoreRing.zero : K) (SkewList.shift k r) =
          SkewList.shift k (SkewList.scons CoreRing.zero r) := by
      intro k r
      induction k with
      | zero => rfl
      | succ j ihj =>
        show SkewList.scons CoreRing.zero (SkewList.scons CoreRing.zero (SkewList.shift j r)) =
             SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.scons CoreRing.zero r))
        rw [ihj]
    rw [hcomm]

theorem substPowList_ne_nil (m : Nat) {p : List K} (hp : SkewList.Normalized p) (hne : p ≠ []) :
    substPowList m p ≠ [] := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    cases ps with
    | nil =>
      have ha : a ≠ CoreRing.zero := hp
      show SkewList.scons a (SkewList.shift (m - 1) []) ≠ []
      rw [SkewList.shift_nil]; simp [SkewList.scons, ha]
    | cons b ys =>
      have hne' : substPowList m (b :: ys) ≠ [] := ih hp (by intro h; cases h)
      have hsh_ne : SkewList.shift (m - 1) (substPowList m (b :: ys)) ≠ [] := by
        intro h
        have hnil := shift_injective (m - 1) (normalized_substPowList m (SkewList.normalized_tail hp)) (show SkewList.Normalized ([] : List K) from trivial)
          (h.trans (SkewList.shift_nil (m - 1)).symm)
        exact hne' hnil
      show SkewList.scons a (SkewList.shift (m - 1) (substPowList m (b :: ys))) ≠ []
      cases hsh : SkewList.shift (m - 1) (substPowList m (b :: ys)) with
      | nil => exact absurd hsh hsh_ne
      | cons _ _ => intro h; cases h

theorem substPowList_injective (m : Nat) {p q : List K}
    (hp : SkewList.Normalized p) (hq : SkewList.Normalized q)
    (h : substPowList m p = substPowList m q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b qs => exact absurd h.symm (substPowList_ne_nil m hq (by intro hc; cases hc))
  | cons a ps ih =>
    cases q with
    | nil => exact absurd h (substPowList_ne_nil m hp (by intro hc; cases hc))
    | cons b qs =>
      have hps := SkewList.normalized_tail hp
      have hqs := SkewList.normalized_tail hq
      have ⟨hab, hsh⟩ := scons_injective
        (normalized_shift (m - 1) (normalized_substPowList m hps))
        (normalized_shift (m - 1) (normalized_substPowList m hqs)) h
      have hsub := shift_injective (m - 1)
        (normalized_substPowList m hps) (normalized_substPowList m hqs) hsh
      rw [hab, ih hps hqs hsub]

def substPow (m : Nat) (p : Poly K) : Poly K :=
  ⟨substPowList m p.coeffs, normalized_substPowList m p.norm⟩

def substPowEndo (m : Nat) (_hm : 1 ≤ m) : InjRingEndo (Poly K) where
  toFun := substPow m
  map_zero := SkewPoly.ext rfl
  map_one := SkewPoly.ext (by
    show SkewList.scons (CoreRing.one : K) (SkewList.shift (m - 1) []) = [CoreRing.one]
    rw [SkewList.shift_nil]; simp [SkewList.scons, CoreDivRing.zero_ne_one.symm])
  map_add := fun p q => SkewPoly.ext (substPowList_add m p.norm q.norm)
  map_mul := fun p q => SkewPoly.ext (substPowList_mul m p.norm q.norm)
  injective := fun {a b} h => SkewPoly.ext (substPowList_injective m a.norm b.norm (congrArg SkewPoly.coeffs h))

end Poly

-- ============================================================================
-- Fraction Field RatFunc K = K(x)
-- ============================================================================

structure FracPair (K : Type u) [CoreField K] where
  num : Poly K
  den : Poly K
  den_ne : den ≠ SkewPoly.zero

def FracRel {K : Type u} [CoreField K] (a b : FracPair K) : Prop :=
  SkewPoly.mul a.num b.den = SkewPoly.mul b.num a.den

/-- Rational functions `K(x)` as the field of fractions of `Poly K`. -/
def RatFunc (K : Type u) [CoreField K] : Type u := Quot (FracRel (K := K))

namespace RatFunc

variable {K : Type u} [CoreField K]

def mk (p q : Poly K) (hq : q ≠ SkewPoly.zero) : RatFunc K :=
  Quot.mk FracRel ⟨p, q, hq⟩

def ofPoly (p : Poly K) : RatFunc K :=
  mk p SkewPoly.one (fun h => by have := congrArg SkewPoly.coeffs h; simp [SkewPoly.one, SkewPoly.zero] at this)

def ofConst (c : K) : RatFunc K := ofPoly (SkewPoly.const c)

def var : RatFunc K := ofPoly SkewPoly.X

private theorem poly_one_ne_zero : (SkewPoly.one : Poly K) ≠ SkewPoly.zero :=
  fun h => by have := congrArg SkewPoly.coeffs h; simp [SkewPoly.one, SkewPoly.zero] at this

-- Equivalence relation properties of FracRel (needed for Quot.lift / DecidableEq)
private theorem fracRel_refl (a : FracPair K) : FracRel a a := rfl
private theorem fracRel_symm {a b : FracPair K} (h : FracRel a b) : FracRel b a := h.symm
private theorem fracRel_trans {a b c : FracPair K} (h1 : FracRel a b) (h2 : FracRel b c) :
    FracRel a c := by
  -- a.num * c.den * b.den = (a.num * b.den) * c.den = (b.num * a.den) * c.den = (b.num * c.den) * a.den = (c.num * b.den) * a.den = c.num * a.den * b.den
  apply Poly.mul_right_cancel b.den_ne
  show CoreRing.mul (CoreRing.mul a.num c.den) b.den = CoreRing.mul (CoreRing.mul c.num a.den) b.den
  have h1' : CoreRing.mul a.num b.den = CoreRing.mul b.num a.den := h1
  have h2' : CoreRing.mul b.num c.den = CoreRing.mul c.num b.den := h2
  calc
    CoreRing.mul (CoreRing.mul a.num c.den) b.den
        = CoreRing.mul (CoreRing.mul a.num b.den) c.den := by
            rw [CoreRing.mul_assoc, CoreCommRing.mul_comm c.den b.den, ← CoreRing.mul_assoc]
    _   = CoreRing.mul (CoreRing.mul b.num a.den) c.den := by rw [h1']
    _   = CoreRing.mul (CoreRing.mul b.num c.den) a.den := by
            rw [CoreRing.mul_assoc, CoreCommRing.mul_comm a.den c.den, ← CoreRing.mul_assoc]
    _   = CoreRing.mul (CoreRing.mul c.num b.den) a.den := by rw [h2']
    _   = CoreRing.mul (CoreRing.mul c.num a.den) b.den := by
            rw [CoreRing.mul_assoc, CoreCommRing.mul_comm b.den a.den, ← CoreRing.mul_assoc]

/-- Exact equality criterion for `Quot.mk FracRel`. -/
theorem mk_eq_iff {a b : FracPair K} :
    (Quot.mk FracRel a : RatFunc K) = Quot.mk FracRel b ↔ FracRel a b := by
  constructor
  · intro h
    -- Use Bool-valued indicator via Quot.lift
    let f : RatFunc K → Prop := Quot.lift (fun x => FracRel a x) (fun x y hxy =>
      propext ⟨fun hax => fracRel_trans hax hxy, fun hay => fracRel_trans hay (fracRel_symm hxy)⟩)
    have hf : f (Quot.mk FracRel a) = f (Quot.mk FracRel b) := congrArg f h
    exact hf.mp (fracRel_refl a)
  · exact Quot.sound


private def quotLift2 {α β γ : Sort _} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hr a))
    (fun a₁ a₂ ha => funext fun y => Quot.inductionOn y (fun b => hl a₁ a₂ b ha))

private def eqBool : RatFunc K → RatFunc K → Bool :=
  quotLift2 (fun a b => decide (SkewPoly.mul a.num b.den = SkewPoly.mul b.num a.den))
    (fun a b1 b2 hb => by
      simp only [decide_eq_decide]
      exact ⟨fun h => fracRel_trans h hb, fun h => fracRel_trans h (fracRel_symm hb)⟩)
    (fun a1 a2 b ha => by
      simp only [decide_eq_decide]
      exact ⟨fun h => fracRel_trans (fracRel_symm ha) h, fun h => fracRel_trans ha h⟩)

private theorem eqBool_eq_true_iff (x y : RatFunc K) : eqBool x y = true ↔ x = y := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
  show decide (SkewPoly.mul a.num b.den = SkewPoly.mul b.num a.den) = true ↔ Quot.mk FracRel a = Quot.mk FracRel b
  rw [decide_eq_true_eq, mk_eq_iff]; rfl

instance : DecidableEq (RatFunc K) := fun x y =>
  if h : eqBool x y = true then isTrue ((eqBool_eq_true_iff x y).mp h)
  else isFalse (fun heq => h ((eqBool_eq_true_iff x y).mpr heq))

def zero : RatFunc K := mk SkewPoly.zero SkewPoly.one poly_one_ne_zero
def one : RatFunc K := mk SkewPoly.one SkewPoly.one poly_one_ne_zero

private def addPair (a b : FracPair K) : FracPair K :=
  ⟨SkewPoly.add (SkewPoly.mul a.num b.den) (SkewPoly.mul b.num a.den),
   SkewPoly.mul a.den b.den,
   SkewPoly.mul_ne_zero a.den_ne b.den_ne⟩

private def negPair (a : FracPair K) : FracPair K :=
  ⟨SkewPoly.neg a.num, a.den, a.den_ne⟩

private def mulPair (a b : FracPair K) : FracPair K :=
  ⟨SkewPoly.mul a.num b.num, SkewPoly.mul a.den b.den, SkewPoly.mul_ne_zero a.den_ne b.den_ne⟩

private def invPair (a : FracPair K) : FracPair K :=
  if h : a.num = SkewPoly.zero then ⟨SkewPoly.zero, SkewPoly.one, poly_one_ne_zero⟩
  else ⟨a.den, a.num, h⟩

-- Ring helper for Poly K (commutative ring rearrangement)
private theorem add_well_defined {a1 a2 b1 b2 : FracPair K}
    (ha : FracRel a1 a2) (hb : FracRel b1 b2) : FracRel (addPair a1 b1) (addPair a2 b2) := by
  show CoreRing.mul (CoreRing.add (CoreRing.mul a1.num b1.den) (CoreRing.mul b1.num a1.den))
                    (CoreRing.mul a2.den b2.den) =
       CoreRing.mul (CoreRing.add (CoreRing.mul a2.num b2.den) (CoreRing.mul b2.num a2.den))
                    (CoreRing.mul a1.den b1.den)
  have ha' : CoreRing.mul a1.num a2.den = CoreRing.mul a2.num a1.den := ha
  have hb' : CoreRing.mul b1.num b2.den = CoreRing.mul b2.num b1.den := hb
  rw [CoreRing.right_distrib, CoreRing.right_distrib]
  congr 1
  · calc CoreRing.mul (CoreRing.mul a1.num b1.den) (CoreRing.mul a2.den b2.den)
        = CoreRing.mul (CoreRing.mul a1.num a2.den) (CoreRing.mul b1.den b2.den) := by
            rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc b1.den a2.den,
                CoreCommRing.mul_comm b1.den a2.den, CoreRing.mul_assoc a2.den b1.den, ← CoreRing.mul_assoc]
    _ = CoreRing.mul (CoreRing.mul a2.num a1.den) (CoreRing.mul b1.den b2.den) := by rw [ha']
    _ = CoreRing.mul (CoreRing.mul a2.num b2.den) (CoreRing.mul a1.den b1.den) := by
            rw [CoreCommRing.mul_comm b1.den b2.den, CoreRing.mul_assoc,
                ← CoreRing.mul_assoc a1.den b2.den, CoreCommRing.mul_comm a1.den b2.den,
                CoreRing.mul_assoc b2.den a1.den, ← CoreRing.mul_assoc]
  · calc CoreRing.mul (CoreRing.mul b1.num a1.den) (CoreRing.mul a2.den b2.den)
        = CoreRing.mul (CoreRing.mul b1.num b2.den) (CoreRing.mul a1.den a2.den) := by
            rw [CoreCommRing.mul_comm a2.den b2.den, CoreRing.mul_assoc,
                ← CoreRing.mul_assoc a1.den b2.den, CoreCommRing.mul_comm a1.den b2.den,
                CoreRing.mul_assoc b2.den a1.den, ← CoreRing.mul_assoc]
    _ = CoreRing.mul (CoreRing.mul b2.num b1.den) (CoreRing.mul a1.den a2.den) := by rw [hb']
    _ = CoreRing.mul (CoreRing.mul b2.num a2.den) (CoreRing.mul a1.den b1.den) := by
            rw [CoreCommRing.mul_comm a1.den a2.den, CoreRing.mul_assoc,
                ← CoreRing.mul_assoc b1.den a2.den, CoreCommRing.mul_comm b1.den a2.den,
                CoreRing.mul_assoc a2.den b1.den, ← CoreRing.mul_assoc,
                CoreCommRing.mul_comm b1.den a1.den]

private theorem mul_well_defined {a1 a2 b1 b2 : FracPair K}
    (ha : FracRel a1 a2) (hb : FracRel b1 b2) : FracRel (mulPair a1 b1) (mulPair a2 b2) := by
  show CoreRing.mul (CoreRing.mul a1.num b1.num) (CoreRing.mul a2.den b2.den) =
       CoreRing.mul (CoreRing.mul a2.num b2.num) (CoreRing.mul a1.den b1.den)
  have ha' : CoreRing.mul a1.num a2.den = CoreRing.mul a2.num a1.den := ha
  have hb' : CoreRing.mul b1.num b2.den = CoreRing.mul b2.num b1.den := hb
  calc CoreRing.mul (CoreRing.mul a1.num b1.num) (CoreRing.mul a2.den b2.den)
      = CoreRing.mul (CoreRing.mul a1.num a2.den) (CoreRing.mul b1.num b2.den) := by
          rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc b1.num a2.den,
              CoreCommRing.mul_comm b1.num a2.den, CoreRing.mul_assoc a2.den b1.num, ← CoreRing.mul_assoc]
  _ = CoreRing.mul (CoreRing.mul a2.num a1.den) (CoreRing.mul b2.num b1.den) := by rw [ha', hb']
  _ = CoreRing.mul (CoreRing.mul a2.num b2.num) (CoreRing.mul a1.den b1.den) := by
          rw [CoreRing.mul_assoc, ← CoreRing.mul_assoc a1.den b2.num,
              CoreCommRing.mul_comm a1.den b2.num, CoreRing.mul_assoc b2.num a1.den, ← CoreRing.mul_assoc]

def add : RatFunc K → RatFunc K → RatFunc K :=
  quotLift2 (fun a b => Quot.mk FracRel (addPair a b))
    (fun a _ _ hb => Quot.sound (add_well_defined (fracRel_refl a) hb))
    (fun _ _ b ha => Quot.sound (add_well_defined ha (fracRel_refl b)))

def neg : RatFunc K → RatFunc K :=
  Quot.lift (fun a => Quot.mk FracRel (negPair a))
    (fun a b hab => Quot.sound (by
      show CoreRing.mul (CoreRing.neg a.num) b.den = CoreRing.mul (CoreRing.neg b.num) a.den
      rw [CoreRing.neg_mul, CoreRing.neg_mul]
      exact congrArg CoreRing.neg hab))

def mul : RatFunc K → RatFunc K → RatFunc K :=
  quotLift2 (fun a b => Quot.mk FracRel (mulPair a b))
    (fun a _ _ hb => Quot.sound (mul_well_defined (fracRel_refl a) hb))
    (fun _ _ b ha => Quot.sound (mul_well_defined ha (fracRel_refl b)))

def inv : RatFunc K → RatFunc K :=
  Quot.lift (fun a => Quot.mk FracRel (invPair a))
    (fun a b hab => Quot.sound (by
      unfold invPair
      refine Decidable.byCases (p := a.num = SkewPoly.zero) (fun ha => ?_) (fun ha => ?_)
      · have hb : b.num = SkewPoly.zero := by
          have h1 : CoreRing.mul a.num b.den = CoreRing.mul b.num a.den := hab
          have h0 : a.num = CoreRing.zero := ha; rw [h0, CoreRing.zero_mul] at h1
          refine Decidable.byCases (p := b.num = SkewPoly.zero) (fun hbn => ?_) (fun hbn => ?_)
          · exact hbn
          · exact False.elim (SkewPoly.mul_ne_zero hbn a.den_ne h1.symm)
        simp [ha, hb, FracRel]
      · have hb : b.num ≠ SkewPoly.zero := by
          intro hbn
          have h1 : CoreRing.mul a.num b.den = CoreRing.mul b.num a.den := hab
          have h0 : b.num = CoreRing.zero := hbn; rw [h0, CoreRing.zero_mul] at h1
          exact SkewPoly.mul_ne_zero ha b.den_ne h1
        simp only [dite_eq_right ha, dite_eq_right hb]
        show CoreRing.mul a.den b.num = CoreRing.mul b.den a.num
        rw [CoreCommRing.mul_comm a.den b.num, CoreCommRing.mul_comm b.den a.num]
        exact hab.symm))

-- ---- Field axioms for RatFunc K ----

theorem add_comm (x y : RatFunc K) : add x y = add y x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den))
                      (CoreRing.mul b.den a.den) =
         CoreRing.mul (CoreRing.add (CoreRing.mul b.num a.den) (CoreRing.mul a.num b.den))
                      (CoreRing.mul a.den b.den)
    rw [CoreRing.add_comm (CoreRing.mul a.num b.den), CoreCommRing.mul_comm b.den a.den])

theorem add_assoc (x y z : RatFunc K) : add (add x y) z = add x (add y z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    show CoreRing.mul (CoreRing.add (CoreRing.mul (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den)) c.den)
                                    (CoreRing.mul c.num (CoreRing.mul a.den b.den)))
                      (CoreRing.mul a.den (CoreRing.mul b.den c.den)) =
         CoreRing.mul (CoreRing.add (CoreRing.mul a.num (CoreRing.mul b.den c.den))
                                    (CoreRing.mul (CoreRing.add (CoreRing.mul b.num c.den) (CoreRing.mul c.num b.den)) a.den))
                      (CoreRing.mul (CoreRing.mul a.den b.den) c.den)
    rw [CoreRing.mul_assoc a.den b.den c.den]
    congr 1
    rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.add_assoc]
    congr 1
    · rw [CoreRing.mul_assoc]
    · congr 1
      · rw [CoreRing.mul_assoc, CoreCommRing.mul_comm a.den c.den, ← CoreRing.mul_assoc]
      · rw [CoreCommRing.mul_comm a.den b.den, ← CoreRing.mul_assoc])

theorem zero_add (x : RatFunc K) : add zero x = x :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul (CoreRing.add (CoreRing.mul CoreRing.zero a.den) (CoreRing.mul a.num CoreRing.one)) a.den =
         CoreRing.mul a.num (CoreRing.mul CoreRing.one a.den)
    rw [CoreRing.zero_mul, CoreRing.zero_add, CoreRing.mul_one, CoreRing.one_mul])

theorem add_zero (x : RatFunc K) : add x zero = x := by rw [add_comm, zero_add]

theorem add_left_neg (x : RatFunc K) : add (neg x) x = zero :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul (CoreRing.add (CoreRing.mul (CoreRing.neg a.num) a.den) (CoreRing.mul a.num a.den)) CoreRing.one =
         CoreRing.mul CoreRing.zero (CoreRing.mul a.den a.den)
    rw [CoreRing.neg_mul, CoreRing.add_left_neg, CoreRing.zero_mul, CoreRing.zero_mul])

theorem mul_comm (x y : RatFunc K) : mul x y = mul y x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul (CoreRing.mul a.num b.num) (CoreRing.mul b.den a.den) =
         CoreRing.mul (CoreRing.mul b.num a.num) (CoreRing.mul a.den b.den)
    rw [CoreCommRing.mul_comm a.num b.num, CoreCommRing.mul_comm b.den a.den])

theorem mul_assoc (x y z : RatFunc K) : mul (mul x y) z = mul x (mul y z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    show CoreRing.mul (CoreRing.mul (CoreRing.mul a.num b.num) c.num)
                      (CoreRing.mul a.den (CoreRing.mul b.den c.den)) =
         CoreRing.mul (CoreRing.mul a.num (CoreRing.mul b.num c.num))
                      (CoreRing.mul (CoreRing.mul a.den b.den) c.den)
    rw [CoreRing.mul_assoc a.num b.num c.num, CoreRing.mul_assoc a.den b.den c.den])

theorem one_mul (x : RatFunc K) : mul one x = x :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul (CoreRing.mul CoreRing.one a.num) a.den =
         CoreRing.mul a.num (CoreRing.mul CoreRing.one a.den)
    rw [CoreRing.one_mul, CoreRing.one_mul])

theorem mul_one (x : RatFunc K) : mul x one = x := by rw [mul_comm, one_mul]

theorem left_distrib (x y z : RatFunc K) : mul x (add y z) = add (mul x y) (mul x z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    show CoreRing.mul (CoreRing.mul a.num (CoreRing.add (CoreRing.mul b.num c.den) (CoreRing.mul c.num b.den)))
                      (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den c.den)) =
         CoreRing.mul (CoreRing.add (CoreRing.mul (CoreRing.mul a.num b.num) (CoreRing.mul a.den c.den))
                                    (CoreRing.mul (CoreRing.mul a.num c.num) (CoreRing.mul a.den b.den)))
                      (CoreRing.mul a.den (CoreRing.mul b.den c.den))
    rw [CoreRing.left_distrib, CoreRing.right_distrib, CoreRing.right_distrib]
    congr 1
    · -- a.num*(b.num*c.den) * ((a.den*b.den)*(a.den*c.den)) = (a.num*b.num)*(a.den*c.den) * (a.den*(b.den*c.den))
      have hL : CoreRing.mul (CoreRing.mul a.num (CoreRing.mul b.num c.den))
                             (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den c.den)) =
                CoreRing.mul (CoreRing.mul (CoreRing.mul a.num b.num) (CoreRing.mul a.den c.den))
                             (CoreRing.mul c.den (CoreRing.mul a.den b.den)) := by
        rw [← CoreRing.mul_assoc a.num b.num c.den, CoreRing.mul_assoc (CoreRing.mul a.num b.num),
            CoreCommRing.mul_comm (CoreRing.mul a.den b.den) (CoreRing.mul a.den c.den),
            ← CoreRing.mul_assoc c.den (CoreRing.mul a.den c.den),
            CoreCommRing.mul_comm c.den (CoreRing.mul a.den c.den),
            CoreRing.mul_assoc (CoreRing.mul a.den c.den) c.den, ← CoreRing.mul_assoc]
      rw [hL]
      congr 1
      rw [CoreCommRing.mul_comm c.den (CoreRing.mul a.den b.den),
          CoreRing.mul_assoc a.den b.den c.den]
    · have hR : CoreRing.mul (CoreRing.mul a.num (CoreRing.mul c.num b.den))
                             (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den c.den)) =
                CoreRing.mul (CoreRing.mul (CoreRing.mul a.num c.num) (CoreRing.mul a.den b.den))
                             (CoreRing.mul b.den (CoreRing.mul a.den c.den)) := by
        rw [← CoreRing.mul_assoc a.num c.num b.den, CoreRing.mul_assoc (CoreRing.mul a.num c.num),
            ← CoreRing.mul_assoc b.den (CoreRing.mul a.den b.den),
            CoreCommRing.mul_comm b.den (CoreRing.mul a.den b.den),
            CoreRing.mul_assoc (CoreRing.mul a.den b.den) b.den, ← CoreRing.mul_assoc]
      rw [hR]
      congr 1
      rw [← CoreRing.mul_assoc b.den a.den c.den, CoreCommRing.mul_comm b.den a.den,
          CoreRing.mul_assoc a.den b.den c.den])

theorem right_distrib (x y z : RatFunc K) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem zero_ne_one : (zero : RatFunc K) ≠ one := by
  intro h
  have hrel : FracRel ⟨SkewPoly.zero, SkewPoly.one, poly_one_ne_zero⟩
                      ⟨SkewPoly.one, SkewPoly.one, poly_one_ne_zero⟩ := mk_eq_iff.mp h
  have h1 : CoreRing.mul (CoreRing.zero : Poly K) CoreRing.one = CoreRing.mul CoreRing.one CoreRing.one := hrel
  rw [CoreRing.zero_mul, CoreRing.one_mul] at h1
  exact poly_one_ne_zero h1.symm

theorem inv_zero : inv (zero : RatFunc K) = zero := by
  apply Quot.sound; simp [invPair, FracRel]

theorem mul_inv_cancel {x : RatFunc K} (hx : x ≠ zero) : mul x (inv x) = one := by
  refine Quot.inductionOn x (fun a ha => ?_) hx
  have hnum : a.num ≠ SkewPoly.zero := by
    intro h0
    apply ha
    apply Quot.sound
    show CoreRing.mul a.num CoreRing.one = CoreRing.mul CoreRing.zero a.den
    have h0' : a.num = CoreRing.zero := h0; rw [h0', CoreRing.zero_mul, CoreRing.zero_mul]
  apply Quot.sound
  unfold invPair
  rw [dite_eq_right hnum]
  show CoreRing.mul (CoreRing.mul a.num a.den) CoreRing.one =
       CoreRing.mul CoreRing.one (CoreRing.mul a.den a.num)
  rw [CoreRing.mul_one, CoreRing.one_mul, CoreCommRing.mul_comm a.num a.den]

theorem inv_mul_cancel {x : RatFunc K} (hx : x ≠ zero) : mul (inv x) x = one := by
  rw [mul_comm]; exact mul_inv_cancel hx

instance : CoreField (RatFunc K) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  mul_comm := mul_comm
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  inv_mul_cancel := inv_mul_cancel
  decEq := inferInstance

-- ============================================================================
-- Lifting an injective ring endomorphism of Poly K to RatFunc K
-- ============================================================================

private def liftEndoPair (φ : InjRingEndo (Poly K)) (a : FracPair K) : FracPair K :=
  ⟨φ.toFun a.num, φ.toFun a.den, φ.map_ne_zero a.den_ne⟩

def liftEndo (φ : InjRingEndo (Poly K)) : InjRingEndo (RatFunc K) where
  toFun := Quot.lift (fun a => Quot.mk FracRel (liftEndoPair φ a))
    (fun a b hab => Quot.sound (by
      show CoreRing.mul (φ.toFun a.num) (φ.toFun b.den) = CoreRing.mul (φ.toFun b.num) (φ.toFun a.den)
      rw [← φ.map_mul, ← φ.map_mul]
      exact congrArg φ.toFun hab))
  map_zero := Quot.sound (by
    show CoreRing.mul (φ.toFun CoreRing.zero) CoreRing.one = CoreRing.mul CoreRing.zero (φ.toFun CoreRing.one)
    rw [φ.map_zero, CoreRing.zero_mul, CoreRing.zero_mul])
  map_one := Quot.sound (by
    show CoreRing.mul (φ.toFun CoreRing.one) CoreRing.one = CoreRing.mul CoreRing.one (φ.toFun CoreRing.one)
    rw [φ.map_one, CoreRing.one_mul])
  map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul (φ.toFun (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den)))
                      (CoreRing.mul (φ.toFun a.den) (φ.toFun b.den)) =
         CoreRing.mul (CoreRing.add (CoreRing.mul (φ.toFun a.num) (φ.toFun b.den))
                                    (CoreRing.mul (φ.toFun b.num) (φ.toFun a.den)))
                      (φ.toFun (CoreRing.mul a.den b.den))
    rw [φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul])
  map_mul := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul (φ.toFun (CoreRing.mul a.num b.num)) (CoreRing.mul (φ.toFun a.den) (φ.toFun b.den)) =
         CoreRing.mul (CoreRing.mul (φ.toFun a.num) (φ.toFun b.num)) (φ.toFun (CoreRing.mul a.den b.den))
    rw [φ.map_mul, φ.map_mul])
  injective := fun {x y} h => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => by
    have hrel : FracRel (liftEndoPair φ a) (liftEndoPair φ b) := mk_eq_iff.mp hab
    have h1 : φ.toFun (CoreRing.mul a.num b.den) = φ.toFun (CoreRing.mul b.num a.den) := by
      rw [φ.map_mul, φ.map_mul]; exact hrel
    exact Quot.sound (φ.injective h1))) h

/-- Dilation endomorphism `x ↦ c · x` on `RatFunc K` for any `c ≠ 0`. -/
def substScale (c : K) (hc : c ≠ CoreRing.zero) : InjRingEndo (RatFunc K) :=
  liftEndo (Poly.substScaleEndo c hc)

/-- Mahler endomorphism `x ↦ x^m` on `RatFunc K` for any `m ≥ 1`. -/
def substPow (m : Nat) (hm : 1 ≤ m) : InjRingEndo (RatFunc K) :=
  liftEndo (Poly.substPowEndo m hm)

-- ============================================================================
-- Lifting formal derivation d/dx from Poly K to RatFunc K
-- ============================================================================

private def derivPair (a : FracPair K) : FracPair K :=
  ⟨CoreRing.sub (SkewPoly.mul (Poly.deriv a.num) a.den) (SkewPoly.mul a.num (Poly.deriv a.den)),
   SkewPoly.mul a.den a.den,
   SkewPoly.mul_ne_zero a.den_ne a.den_ne⟩


private theorem sub_eq_sub_of_add_eq_add {R : Type u} [CoreRing R] {x y z w : R}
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

private instance {R : Type u} [CoreCommRing R] : Std.Associative (CoreRing.add (R := R)) where
  assoc := CoreRing.add_assoc

private instance {R : Type u} [CoreCommRing R] : Std.Commutative (CoreRing.add (R := R)) where
  comm := CoreRing.add_comm

private instance {R : Type u} [CoreCommRing R] : Std.Associative (CoreRing.mul (R := R)) where
  assoc := CoreRing.mul_assoc

private instance {R : Type u} [CoreCommRing R] : Std.Commutative (CoreRing.mul (R := R)) where
  comm := CoreCommRing.mul_comm

private theorem derivPair_well_defined {a b : FracPair K} (hab : FracRel a b) :
    FracRel (derivPair a) (derivPair b) := by
  have hd : CoreRing.add (CoreRing.mul a.num (Poly.deriv b.den)) (CoreRing.mul (Poly.deriv a.num) b.den) =
            CoreRing.add (CoreRing.mul b.num (Poly.deriv a.den)) (CoreRing.mul (Poly.deriv b.num) a.den) := by
    have h : Poly.deriv (CoreRing.mul a.num b.den) = Poly.deriv (CoreRing.mul b.num a.den) := congrArg Poly.deriv hab
    rw [Poly.deriv_mul, Poly.deriv_mul] at h
    exact h
  have hab' : CoreRing.mul a.num b.den = CoreRing.mul b.num a.den := hab
  show CoreRing.mul (CoreRing.sub (CoreRing.mul (Poly.deriv a.num) a.den) (CoreRing.mul a.num (Poly.deriv a.den)))
                    (CoreRing.mul b.den b.den) =
       CoreRing.mul (CoreRing.sub (CoreRing.mul (Poly.deriv b.num) b.den) (CoreRing.mul b.num (Poly.deriv b.den)))
                    (CoreRing.mul a.den a.den)
  rw [CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
  apply sub_eq_sub_of_add_eq_add
  have h1 : CoreRing.mul (CoreRing.mul (Poly.deriv a.num) a.den) (CoreRing.mul b.den b.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul (Poly.deriv a.num) b.den) := by ac_rfl
  have h2 : CoreRing.mul (CoreRing.mul b.num (Poly.deriv b.den)) (CoreRing.mul a.den a.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.num (Poly.deriv b.den)) := by
    calc CoreRing.mul (CoreRing.mul b.num (Poly.deriv b.den)) (CoreRing.mul a.den a.den)
        = CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul a.den (Poly.deriv b.den)) := by ac_rfl
    _ = CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul a.den (Poly.deriv b.den)) := by rw [← hab']
    _ = CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.num (Poly.deriv b.den)) := by ac_rfl
  have h3 : CoreRing.mul (CoreRing.mul (Poly.deriv b.num) b.den) (CoreRing.mul a.den a.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul (Poly.deriv b.num) a.den) := by ac_rfl
  have h4 : CoreRing.mul (CoreRing.mul a.num (Poly.deriv a.den)) (CoreRing.mul b.den b.den) =
            CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul b.num (Poly.deriv a.den)) := by
    calc CoreRing.mul (CoreRing.mul a.num (Poly.deriv a.den)) (CoreRing.mul b.den b.den)
        = CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul b.den (Poly.deriv a.den)) := by ac_rfl
    _ = CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul b.den (Poly.deriv a.den)) := by rw [hab']
    _ = CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul b.num (Poly.deriv a.den)) := by ac_rfl
  rw [h1, h2, h3, h4, ← CoreRing.left_distrib, ← CoreRing.left_distrib]
  congr 1
  rw [CoreRing.add_comm (CoreRing.mul (Poly.deriv a.num) b.den),
      CoreRing.add_comm (CoreRing.mul (Poly.deriv b.num) a.den)]
  exact hd

private def derivFun : RatFunc K → RatFunc K :=
  Quot.lift (fun a => Quot.mk FracRel (derivPair a))
    (fun _ _ hab => Quot.sound (derivPair_well_defined hab))

private theorem derivFun_add (x y : RatFunc K) :
    derivFun (add x y) = add (derivFun x) (derivFun y) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub
             (CoreRing.mul (Poly.deriv (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den)))
                           (CoreRing.mul a.den b.den))
             (CoreRing.mul (CoreRing.add (CoreRing.mul a.num b.den) (CoreRing.mul b.num a.den))
                           (Poly.deriv (CoreRing.mul a.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den a.den) (CoreRing.mul b.den b.den)) =
         CoreRing.mul
           (CoreRing.add
             (CoreRing.mul (CoreRing.sub (CoreRing.mul (Poly.deriv a.num) a.den) (CoreRing.mul a.num (Poly.deriv a.den)))
                           (CoreRing.mul b.den b.den))
             (CoreRing.mul (CoreRing.sub (CoreRing.mul (Poly.deriv b.num) b.den) (CoreRing.mul b.num (Poly.deriv b.den)))
                           (CoreRing.mul a.den a.den)))
           (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den))
    -- Note (a.den*a.den)*(b.den*b.den) = (a.den*b.den)*(a.den*b.den), so just match the first factors!
    have hden : CoreRing.mul (CoreRing.mul a.den a.den) (CoreRing.mul b.den b.den) =
                CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den) := by ac_rfl
    rw [hden]
    congr 1
    rw [Poly.deriv_add, Poly.deriv_mul, Poly.deriv_mul, Poly.deriv_mul]
    rw [CoreRing.right_distrib, CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.left_distrib, CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
    -- Expand sub on RHS: (X1 - Y1) + (X2 - Y2) = (X1 + X2) - (Y1 + Y2)
    have hsub_add : ∀ x1 y1 x2 y2 : Poly K,
        CoreRing.add (CoreRing.sub x1 y1) (CoreRing.sub x2 y2) =
          CoreRing.sub (CoreRing.add x1 x2) (CoreRing.add y1 y2) := by
      intro x1 y1 x2 y2
      unfold CoreRing.sub
      rw [CoreRing.neg_add]; ac_rfl
    rw [hsub_add]
    apply sub_eq_sub_of_add_eq_add
    -- Now both sides are pure sums of 6 monomials in the commutative ring Poly K!
    have t1 : CoreRing.mul (CoreRing.mul a.num (Poly.deriv b.den)) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul a.den (Poly.deriv b.den)) := by ac_rfl
    have t2 : CoreRing.mul (CoreRing.mul (Poly.deriv a.num) b.den) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul (Poly.deriv a.num) a.den) (CoreRing.mul b.den b.den) := by ac_rfl
    have t3 : CoreRing.mul (CoreRing.mul b.num (Poly.deriv a.den)) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul (Poly.deriv a.den) b.den) := by ac_rfl
    have t4 : CoreRing.mul (CoreRing.mul (Poly.deriv b.num) a.den) (CoreRing.mul a.den b.den) =
              CoreRing.mul (CoreRing.mul (Poly.deriv b.num) b.den) (CoreRing.mul a.den a.den) := by ac_rfl
    have t5 : CoreRing.mul (CoreRing.mul a.num b.den) (CoreRing.mul (Poly.deriv a.den) b.den) =
              CoreRing.mul (CoreRing.mul a.num (Poly.deriv a.den)) (CoreRing.mul b.den b.den) := by ac_rfl
    have t6 : CoreRing.mul (CoreRing.mul b.num a.den) (CoreRing.mul a.den (Poly.deriv b.den)) =
              CoreRing.mul (CoreRing.mul b.num (Poly.deriv b.den)) (CoreRing.mul a.den a.den) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
    ac_rfl)

private theorem derivFun_mul (x y : RatFunc K) :
    derivFun (mul x y) = add (mul x (derivFun y)) (mul (derivFun x) y) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub
             (CoreRing.mul (Poly.deriv (CoreRing.mul a.num b.num)) (CoreRing.mul a.den b.den))
             (CoreRing.mul (CoreRing.mul a.num b.num) (Poly.deriv (CoreRing.mul a.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den (CoreRing.mul b.den b.den))
                         (CoreRing.mul (CoreRing.mul a.den a.den) b.den)) =
         CoreRing.mul
           (CoreRing.add
             (CoreRing.mul (CoreRing.mul a.num (CoreRing.sub (CoreRing.mul (Poly.deriv b.num) b.den) (CoreRing.mul b.num (Poly.deriv b.den))))
                           (CoreRing.mul (CoreRing.mul a.den a.den) b.den))
             (CoreRing.mul (CoreRing.mul (CoreRing.sub (CoreRing.mul (Poly.deriv a.num) a.den) (CoreRing.mul a.num (Poly.deriv a.den))) b.num)
                           (CoreRing.mul a.den (CoreRing.mul b.den b.den))))
           (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den))
    -- Factor out (a.den*b.den)*(a.den*b.den) from LHS denominator!
    have hden : CoreRing.mul (CoreRing.mul a.den (CoreRing.mul b.den b.den))
                             (CoreRing.mul (CoreRing.mul a.den a.den) b.den) =
                CoreRing.mul (CoreRing.mul a.den b.den)
                             (CoreRing.mul (CoreRing.mul a.den b.den) (CoreRing.mul a.den b.den)) := by ac_rfl
    rw [hden, ← CoreRing.mul_assoc]
    congr 1
    rw [Poly.deriv_mul, Poly.deriv_mul]
    rw [CoreRing.right_distrib_sub, CoreRing.right_distrib, CoreRing.left_distrib,
        CoreRing.right_distrib, CoreRing.right_distrib,
        CoreRing.left_distrib_sub, CoreRing.right_distrib_sub,
        CoreRing.right_distrib_sub, CoreRing.right_distrib_sub]
    have hsub_add : ∀ x1 y1 x2 y2 : Poly K,
        CoreRing.add (CoreRing.sub x1 y1) (CoreRing.sub x2 y2) =
          CoreRing.sub (CoreRing.add x1 x2) (CoreRing.add y1 y2) := by
      intro x1 y1 x2 y2
      unfold CoreRing.sub
      rw [CoreRing.neg_add]; ac_rfl
    rw [hsub_add]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1 <;> ac_rfl)

/-- Formal derivation `d/dx` on `RatFunc K`. -/
def deriv : SkewDeriv (InjRingEndo.id (RatFunc K)) where
  toFun := derivFun
  map_add := derivFun_add
  map_mul := derivFun_mul


-- ============================================================================
-- Chain rules and commutativity for dilations and Mahler substitutions
-- ============================================================================

theorem deriv_liftEndo (φ : InjRingEndo (Poly K)) (u : Poly K)
    (hchain : ∀ p : Poly K, Poly.deriv (φ.toFun p) = CoreRing.mul u (φ.toFun (Poly.deriv p)))
    (x : RatFunc K) :
    deriv.toFun ((liftEndo φ).toFun x) =
    CoreRing.mul (ofPoly u) ((liftEndo φ).toFun (deriv.toFun x)) :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul
           (CoreRing.sub
             (CoreRing.mul (Poly.deriv (φ.toFun a.num)) (φ.toFun a.den))
             (CoreRing.mul (φ.toFun a.num) (Poly.deriv (φ.toFun a.den))))
           (CoreRing.mul CoreRing.one (φ.toFun (CoreRing.mul a.den a.den))) =
         CoreRing.mul
           (CoreRing.mul u
             (φ.toFun (CoreRing.sub
               (CoreRing.mul (Poly.deriv a.num) a.den)
               (CoreRing.mul a.num (Poly.deriv a.den)))))
           (CoreRing.mul (φ.toFun a.den) (φ.toFun a.den))
    rw [CoreRing.one_mul, φ.map_mul, φ.map_sub, φ.map_mul, φ.map_mul,
        hchain a.num, hchain a.den, CoreRing.left_distrib_sub]
    congr 1; congr 1
    · exact CoreRing.mul_assoc u (φ.toFun (Poly.deriv a.num)) (φ.toFun a.den)
    · rw [← CoreRing.mul_assoc (φ.toFun a.num) u,
          CoreCommRing.mul_comm (φ.toFun a.num) u,
          CoreRing.mul_assoc u (φ.toFun a.num)])

theorem liftEndo_comm (φ₁ φ₂ : InjRingEndo (Poly K))
    (hcomm : ∀ p : Poly K, φ₁.toFun (φ₂.toFun p) = φ₂.toFun (φ₁.toFun p))
    (x : RatFunc K) :
    (liftEndo φ₁).toFun ((liftEndo φ₂).toFun x) =
    (liftEndo φ₂).toFun ((liftEndo φ₁).toFun x) :=
  Quot.inductionOn x fun a => Quot.sound (by
    show CoreRing.mul (φ₁.toFun (φ₂.toFun a.num)) (φ₂.toFun (φ₁.toFun a.den)) =
         CoreRing.mul (φ₂.toFun (φ₁.toFun a.num)) (φ₁.toFun (φ₂.toFun a.den))
    rw [hcomm a.num, hcomm a.den])

theorem Poly.deriv_substScale (c : K) (p : Poly K) :
    Poly.deriv (Poly.substScale c p) =
    CoreRing.mul (SkewPoly.const c) (Poly.substScale c (Poly.deriv p)) := by
  -- Prove on lists: derivList (substScaleList c p) = smul c (substScaleList c (derivList p))
  have hlist : ∀ (q : List K), SkewList.Normalized q →
      Poly.derivList (Poly.substScaleList c q) =
      SkewList.smul c (Poly.substScaleList c (Poly.derivList q)) := by
    intro q
    induction q with
    | nil => intro _; simp [Poly.substScaleList, Poly.derivList, SkewList.smul_nil]
    | cons a ps ih =>
      intro hq
      have hps := SkewList.normalized_tail hq
      have hsc_ps := Poly.normalized_substScaleList c hps
      have hd_ps := Poly.normalized_derivList hps
      have hsc_d_ps := Poly.normalized_substScaleList c hd_ps
      show Poly.derivList (SkewList.scons a (SkewList.smul c (Poly.substScaleList c ps))) =
           SkewList.smul c (Poly.substScaleList c
             (SkewList.add ps (SkewList.scons CoreRing.zero (Poly.derivList ps))))
      rw [Poly.derivList_scons, Poly.derivList_smul c hsc_ps, ih hps,
          Poly.substScaleList_add c hps (SkewList.normalized_scons CoreRing.zero hd_ps),
          Poly.substScaleList_scons,
          SkewList.smul_add c hsc_ps (SkewList.normalized_scons CoreRing.zero (SkewList.normalized_smul c hsc_d_ps)),
          SkewList.smul_scons, CoreRing.mul_zero]
  apply SkewPoly.ext
  show Poly.derivList (Poly.substScaleList c p.coeffs) =
       SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) (SkewList.const c)
         (Poly.substScaleList c (Poly.derivList p.coeffs))
  rw [hlist p.coeffs p.norm]
  unfold SkewList.const
  if hc : c = CoreRing.zero then
    subst hc; simp [SkewList.mul, SkewList.smul_zero_coeff]
  else
    simp [hc, SkewList.mul, SkewList.add_nil_right]

theorem Poly.substScale_comm (c₁ c₂ : K) (p : Poly K) :
    Poly.substScale c₁ (Poly.substScale c₂ p) = Poly.substScale c₂ (Poly.substScale c₁ p) := by
  have hlist : ∀ (q : List K), SkewList.Normalized q →
      Poly.substScaleList c₁ (Poly.substScaleList c₂ q) =
      Poly.substScaleList c₂ (Poly.substScaleList c₁ q) := by
    intro q
    induction q with
    | nil => intro _; rfl
    | cons a ps ih =>
      intro hq
      have hps := SkewList.normalized_tail hq
      show Poly.substScaleList c₁ (SkewList.scons a (SkewList.smul c₂ (Poly.substScaleList c₂ ps))) =
           Poly.substScaleList c₂ (SkewList.scons a (SkewList.smul c₁ (Poly.substScaleList c₁ ps)))
      rw [Poly.substScaleList_scons, Poly.substScaleList_scons,
          Poly.substScaleList_smul c₁ c₂ (Poly.normalized_substScaleList c₂ hps),
          Poly.substScaleList_smul c₂ c₁ (Poly.normalized_substScaleList c₁ hps),
          ← SkewList.mul_smul, ← SkewList.mul_smul, CoreField.mul_comm c₁ c₂, ih hps]
  exact SkewPoly.ext (hlist p.coeffs p.norm)

theorem deriv_substScale (c : K) (hc : c ≠ CoreRing.zero) (x : RatFunc K) :
    deriv.toFun ((substScale c hc).toFun x) =
    CoreRing.mul (ofConst c) ((substScale c hc).toFun (deriv.toFun x)) :=
  deriv_liftEndo (Poly.substScaleEndo c hc) (SkewPoly.const c) (Poly.deriv_substScale c) x

theorem substScale_comm (c₁ c₂ : K) (hc₁ : c₁ ≠ CoreRing.zero) (hc₂ : c₂ ≠ CoreRing.zero)
    (x : RatFunc K) :
    (substScale c₁ hc₁).toFun ((substScale c₂ hc₂).toFun x) =
    (substScale c₂ hc₂).toFun ((substScale c₁ hc₁).toFun x) :=
  liftEndo_comm (Poly.substScaleEndo c₁ hc₁) (Poly.substScaleEndo c₂ hc₂)
    (Poly.substScale_comm c₁ c₂) x

theorem Poly.deriv_substPow (m : Nat) (hm : 1 ≤ m) (p : Poly K) :
    Poly.deriv (Poly.substPow m p) =
    CoreRing.mul (SkewPoly.monomial (m - 1) (CoreRing.natCast m))
      (Poly.substPow m (Poly.deriv p)) := by
  -- Helper: derivList (shift k q) = add (smul (natCast k) (shift (k - 1) q)) (shift k (derivList q))
  -- For k = m ≥ 1, prove by induction on k!
  have hderiv_shift : ∀ (k : Nat) (q : List K), SkewList.Normalized q →
      Poly.derivList (SkewList.shift k q) =
      SkewList.add
        (match k with | 0 => [] | j + 1 => SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift j q))
        (SkewList.shift k (Poly.derivList q)) := by
    intro k
    induction k with
    | zero => intro q _; simp [SkewList.shift, SkewList.add]
    | succ j ih =>
      intro q hq
      show Poly.derivList (SkewList.scons CoreRing.zero (SkewList.shift j q)) =
           SkewList.add (SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift j q))
             (SkewList.scons CoreRing.zero (SkewList.shift j (Poly.derivList q)))
      rw [Poly.derivList_scons, ih q hq]
      have hsh_q := Poly.normalized_shift j hq
      have hsh_dq := Poly.normalized_shift j (Poly.normalized_derivList hq)
      cases j with
      | zero =>
        simp only [SkewList.shift, SkewList.add_nil_left, CoreRing.natCast, CoreRing.zero_add, SkewList.smul_one]
      | succ i =>
        have hadd_smul : ∀ (a b : K) (r : List K), SkewList.Normalized r →
            SkewList.add (SkewList.smul a r) (SkewList.smul b r) = SkewList.smul (CoreRing.add a b) r := by
          intro a b r hr
          induction r with
          | nil => simp [SkewList.smul_nil, SkewList.add]
          | cons x xs ihr =>
            have hxs := SkewList.normalized_tail hr
            have hx : x :: xs = SkewList.scons x xs := (SkewList.scons_eq_cons_of_norm hr).symm
            rw [hx, SkewList.smul_scons, SkewList.smul_scons, SkewList.smul_scons,
                SkewList.add_scons_scons, ihr hxs, ← CoreRing.right_distrib]
        have hshift_scons : ∀ (r : List K),
            SkewList.scons CoreRing.zero (SkewList.add (SkewList.smul (CoreRing.natCast (i + 1)) (SkewList.shift i q))
              (SkewList.shift (i + 1) (Poly.derivList q))) =
            SkewList.add (SkewList.smul (CoreRing.natCast (i + 1)) (SkewList.shift (i + 1) q))
              (SkewList.scons CoreRing.zero (SkewList.shift (i + 1) (Poly.derivList q))) := by
          intro _
          have h1 : SkewList.smul (CoreRing.natCast (i + 1)) (SkewList.shift (i + 1) q) =
                    SkewList.scons CoreRing.zero (SkewList.smul (CoreRing.natCast (i + 1)) (SkewList.shift i q)) := by
            show SkewList.smul (CoreRing.natCast (i + 1)) (SkewList.scons CoreRing.zero (SkewList.shift i q)) = _
            rw [SkewList.smul_scons, CoreRing.mul_zero]
          rw [h1, SkewList.add_scons_scons, CoreRing.zero_add]
        rw [hshift_scons q, ← SkewList.add_assoc hsh_q
              (SkewList.normalized_smul _ hsh_q) (SkewList.normalized_scons CoreRing.zero hsh_dq)]
        congr 1
        have h1 : SkewList.shift (i + 1) q = SkewList.smul CoreRing.one (SkewList.shift (i + 1) q) :=
          (SkewList.smul_one _).symm
        conv => lhs; arg 1; rw [h1]
        rw [hadd_smul CoreRing.one (CoreRing.natCast (i + 1)) _ hsh_q,
            CoreRing.add_comm CoreRing.one (CoreRing.natCast (i + 1))]
        rfl
  -- Now prove on lists for m = m' + 1
  cases m with
  | zero => cases hm
  | succ m' =>
    have hlist : ∀ (q : List K), SkewList.Normalized q →
        Poly.derivList (Poly.substPowList (m' + 1) q) =
        SkewList.smul (CoreRing.natCast (m' + 1))
          (SkewList.shift m' (Poly.substPowList (m' + 1) (Poly.derivList q))) := by
      intro q
      induction q with
      | nil => intro _; simp [Poly.substPowList, Poly.derivList, SkewList.shift_nil, SkewList.smul_nil]
      | cons a ps ih =>
        intro hq
        have hps := SkewList.normalized_tail hq
        have hsp_ps := Poly.normalized_substPowList (m' + 1) hps
        have hd_ps := Poly.normalized_derivList hps
        have hsp_dps := Poly.normalized_substPowList (m' + 1) hd_ps
        show Poly.derivList (SkewList.scons a (SkewList.shift m' (Poly.substPowList (m' + 1) ps))) =
             SkewList.smul (CoreRing.natCast (m' + 1))
               (SkewList.shift m' (Poly.substPowList (m' + 1)
                 (SkewList.add ps (SkewList.scons CoreRing.zero (Poly.derivList ps)))))
        rw [Poly.derivList_scons,
            Poly.substPowList_add (m' + 1) hps (SkewList.normalized_scons CoreRing.zero hd_ps),
            Poly.substPowList_scons,
            Nat.add_sub_cancel m' 1,
            Poly.shift_add m',
            SkewList.smul_add _ (Poly.normalized_shift m' hsp_ps)
              (Poly.normalized_shift m' (SkewList.normalized_scons CoreRing.zero (Poly.normalized_shift m' hsp_dps)))]
        -- LHS: shift m' (sp ps) + scons 0 (derivList (shift m' (sp ps)))
        rw [hderiv_shift m' (Poly.substPowList (m' + 1) ps) hsp_ps, ih hps]
        have hshift_scons_add : ∀ (x y : List K),
            SkewList.scons CoreRing.zero (SkewList.add x y) =
            SkewList.add (SkewList.scons CoreRing.zero x) (SkewList.scons CoreRing.zero y) := by
          intro x y; rw [SkewList.add_scons_scons, CoreRing.zero_add]
        rw [hshift_scons_add]
        -- Combine first two terms on LHS: shift m' (sp ps) + scons 0 (smul m' (shift (m'-1) (sp ps))) = smul (m'+1) (shift m' (sp ps))
        have hcomb : ∀ (n : Nat) (r : List K), SkewList.Normalized r →
            SkewList.add (SkewList.shift n r)
              (SkewList.scons CoreRing.zero
                (match n with | 0 => [] | j + 1 => SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift j r))) =
            SkewList.smul (CoreRing.natCast (n + 1)) (SkewList.shift n r) := by
          intro n r hr
          cases n with
          | zero =>
            simp only [SkewList.shift, SkewList.scons, ↓reduceIte, SkewList.add_nil_right,
                       CoreRing.natCast, CoreRing.zero_add, SkewList.smul_one]
          | succ j =>
            have h1 : SkewList.scons CoreRing.zero (SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift j r)) =
                      SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift (j + 1) r) := by
              show _ = SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.scons CoreRing.zero (SkewList.shift j r))
              rw [SkewList.smul_scons, CoreRing.mul_zero]
            rw [h1]
            have hadd_smul : ∀ (c1 c2 : K) (s : List K), SkewList.Normalized s →
                SkewList.add (SkewList.smul c1 s) (SkewList.smul c2 s) = SkewList.smul (CoreRing.add c1 c2) s := by
              intro c1 c2 s hs
              induction s with
              | nil => simp [SkewList.smul_nil, SkewList.add]
              | cons x xs ihs =>
                have hxs := SkewList.normalized_tail hs
                have hx : x :: xs = SkewList.scons x xs := (SkewList.scons_eq_cons_of_norm hs).symm
                rw [hx, SkewList.smul_scons, SkewList.smul_scons, SkewList.smul_scons,
                    SkewList.add_scons_scons, ihs hxs, ← CoreRing.right_distrib]
            have hsh := Poly.normalized_shift (j + 1) hr
            have hone : SkewList.shift (j + 1) r = SkewList.smul CoreRing.one (SkewList.shift (j + 1) r) :=
              (SkewList.smul_one _).symm
            conv => lhs; arg 1; rw [hone]
            rw [hadd_smul CoreRing.one (CoreRing.natCast (j + 1)) _ hsh,
                CoreRing.add_comm CoreRing.one (CoreRing.natCast (j + 1))]
            rfl
        have hnorm_mid : SkewList.Normalized
            (SkewList.scons CoreRing.zero
              (match m' with | 0 => [] | j + 1 => SkewList.smul (CoreRing.natCast (j + 1)) (SkewList.shift j (Poly.substPowList (m' + 1) ps)))) := by
          apply SkewList.normalized_scons
          cases m' with
          | zero => trivial
          | succ j => exact SkewList.normalized_smul _ (Poly.normalized_shift j hsp_ps)
        have hnorm_tail : SkewList.Normalized
            (SkewList.scons CoreRing.zero
              (SkewList.shift m' (SkewList.smul (CoreRing.natCast (m' + 1))
                (SkewList.shift m' (Poly.substPowList (m' + 1) (Poly.derivList ps)))))) :=
          SkewList.normalized_scons _ (Poly.normalized_shift m'
            (SkewList.normalized_smul _ (Poly.normalized_shift m' hsp_dps)))
        rw [← SkewList.add_assoc (Poly.normalized_shift m' hsp_ps) hnorm_mid hnorm_tail, hcomb m' _ hsp_ps]
        congr 1
        -- Show scons 0 (shift m' (smul (m'+1) (shift m' r))) = smul (m'+1) (shift m' (scons 0 (shift m' r)))
        rw [Poly.shift_smul m']
        have hscons_shift : ∀ (k : Nat) (r : List K),
            SkewList.scons CoreRing.zero (SkewList.shift k r) = SkewList.shift k (SkewList.scons CoreRing.zero r) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ j ihj =>
            intro r
            show SkewList.scons CoreRing.zero (SkewList.scons CoreRing.zero (SkewList.shift j r)) =
                 SkewList.scons CoreRing.zero (SkewList.shift j (SkewList.scons CoreRing.zero r))
            exact congrArg (SkewList.scons CoreRing.zero) (ihj r)
        rw [← hscons_shift m', SkewList.smul_scons, CoreRing.mul_zero]
    apply SkewPoly.ext
    show Poly.derivList (Poly.substPowList (m' + 1) p.coeffs) =
         SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _)
           (SkewList.monomial m' (CoreRing.natCast (m' + 1)))
           (Poly.substPowList (m' + 1) (Poly.derivList p.coeffs))
    rw [hlist p.coeffs p.norm]
    -- Show mul (monomial m' c) r = smul c (shift m' r)
    have hmul_mon : ∀ (k : Nat) (c : K) (r : List K), SkewList.Normalized r →
        SkewList.mul (InjRingEndo.id K) (SkewDeriv.zero _) (SkewList.monomial k c) r =
        SkewList.smul c (SkewList.shift k r) := by
      intro k
      induction k with
      | zero =>
        intro c r _
        unfold SkewList.monomial SkewList.const SkewList.shift
        if hc : c = CoreRing.zero then subst hc; simp [SkewList.mul, SkewList.smul_zero_coeff]
        else simp [hc, SkewList.mul, SkewList.add_nil_right]
      | succ j ihj =>
        intro c r hr
        unfold SkewList.monomial
        if hc : c = CoreRing.zero then
          subst hc; simp [SkewList.mul, SkewList.smul_zero_coeff]
        else
          simp only [hc, ↓reduceIte, SkewList.mul, SkewList.smul_zero_coeff, SkewList.add_nil_left]
          rw [Poly.mulT_eq_scons_zero hr, ihj c _ (SkewList.normalized_scons CoreRing.zero hr)]
          have hscons_shift : ∀ (n : Nat) (s : List K),
              SkewList.shift n (SkewList.scons CoreRing.zero s) = SkewList.scons CoreRing.zero (SkewList.shift n s) := by
            intro n
            induction n with
            | zero => intro _; rfl
            | succ l ihl => intro s; exact congrArg (SkewList.scons CoreRing.zero) (ihl s)
          rw [hscons_shift j r]; rfl
    exact (hmul_mon m' (CoreRing.natCast (m' + 1)) _ (Poly.normalized_substPowList (m' + 1) (Poly.normalized_derivList p.norm))).symm

theorem deriv_substPow (m : Nat) (hm : 1 ≤ m) (x : RatFunc K) :
    deriv.toFun ((substPow m hm).toFun x) =
    CoreRing.mul (ofPoly (SkewPoly.monomial (m - 1) (CoreRing.natCast m)))
      ((substPow m hm).toFun (deriv.toFun x)) :=
  deriv_liftEndo (Poly.substPowEndo m hm)
    (SkewPoly.monomial (m - 1) (CoreRing.natCast m)) (Poly.deriv_substPow m hm) x

end RatFunc

end CoreConcrete
