import EllipticOre

/-!
# Genus-2 Hyperelliptic Function Fields K = Q(x)[Y]/(Y² - H(x)) and Left Ore Algebras K⟨δ⟩
(Pure Lean 4 Core — Zero Mathlib, Zero Std/Batteries, Zero sorry, Zero Classical.choice)
-/

namespace CoreConcrete

-- ============================================================================
-- 1. Sign lemmas for exact rationals Q (zero Classical.choice)
-- ============================================================================

private theorem Q_num_ne_zero_of_ne_zero {x : Q} (hx : x ≠ CoreRing.zero) : x.num ≠ 0 := by
  intro hnum
  apply hx
  apply Q.eq_iff.mpr
  change x.num * (1 : Int) = 0 * (x.den : Int)
  rw [hnum]; omega

private theorem Q_mul_num_pos_of_pos_pos {x y : Q} (hx : 0 < x.num) (hy : 0 < y.num) :
    0 < (CoreRing.mul x y).num := by
  have heq : (CoreRing.mul x y).num * ((x.den * y.den : Nat) : Int) =
             (x.num * y.num) * ((CoreRing.mul x y).den : Int) := by
    change (Q.mk' (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)).num *
           ((x.den * y.den : Nat) : Int) =
           (x.num * y.num) *
           ((Q.mk' (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)).den : Int)
    unfold Q.mk'
    simp only
    let g := Nat.gcd (x.num * y.num).natAbs (x.den * y.den)
    have hg_pos : 0 < g := by
      have hne : g ≠ 0 := by
        intro hz
        have h0 := Nat.eq_zero_of_gcd_eq_zero_right hz
        have hpos := Nat.mul_pos x.den_pos y.den_pos
        omega
      omega
    have hd1 : (g : Int) ∣ (x.num * y.num) :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : g ∣ x.den * y.den := Nat.gcd_dvd_right _ _
    have h1' : (x.num * y.num) / (g : Int) * (g : Int) = x.num * y.num := Int.ediv_mul_cancel hd1
    have h2' : (x.den * y.den) / g * g = x.den * y.den := Nat.div_mul_cancel hd2
    have h2i : (((x.den * y.den / g : Nat) : Int) * (g : Int)) = ((x.den * y.den : Nat) : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) h2'
      simpa [Int.natCast_mul] using this
    have hg_ne : (g : Int) ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_right hg_ne
    calc (x.num * y.num / (g : Int)) * ((x.den * y.den : Nat) : Int) * (g : Int)
        = ((x.num * y.num / (g : Int)) * (g : Int)) * ((x.den * y.den : Nat) : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((x.den * y.den : Nat) : Int), ← Int.mul_assoc]
      _ = (x.num * y.num) * ((x.den * y.den : Nat) : Int) := by rw [h1']
      _ = (x.num * y.num) * (((x.den * y.den / g : Nat) : Int) * (g : Int)) := by rw [h2i]
      _ = (x.num * y.num) * ((x.den * y.den / g : Nat) : Int) * (g : Int) := by rw [← Int.mul_assoc]
  have hden_xy : 0 < ((x.den * y.den : Nat) : Int) := by
    have := Nat.mul_pos x.den_pos y.den_pos; omega
  have hden_m : 0 < ((CoreRing.mul x y).den : Int) := by
    have := (CoreRing.mul x y).den_pos; omega
  have hrhs : 0 < (x.num * y.num) * ((CoreRing.mul x y).den : Int) :=
    Int.mul_pos (Int.mul_pos hx hy) hden_m
  rw [← heq] at hrhs
  by_cases h : 0 < (CoreRing.mul x y).num
  · exact h
  · have hle : (CoreRing.mul x y).num ≤ 0 := by omega
    have hprod : (CoreRing.mul x y).num * ((x.den * y.den : Nat) : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega

private theorem Q_sq_num_pos {x : Q} (hx : x ≠ CoreRing.zero) :
    0 < (CoreRing.mul x x).num := by
  have hne : x.num ≠ 0 := Q_num_ne_zero_of_ne_zero hx
  by_cases hp : 0 < x.num
  · exact Q_mul_num_pos_of_pos_pos hp hp
  · have hn : x.num < 0 := by omega
    have hneg : 0 < (CoreRing.neg x).num := by
      change 0 < -x.num; omega
    have hsq : CoreRing.mul (CoreRing.neg x) (CoreRing.neg x) = CoreRing.mul x x := by
      rw [CoreRing.neg_mul, CoreRing.mul_neg, CoreRing.neg_neg]
    rw [← hsq]
    exact Q_mul_num_pos_of_pos_pos hneg hneg

private theorem Q_mul_num_neg_of_neg_pos {x y : Q} (hx : x.num < 0) (hy : 0 < y.num) :
    (CoreRing.mul x y).num < 0 := by
  have hnegx : 0 < (CoreRing.neg x).num := by change 0 < -x.num; omega
  have hpos := Q_mul_num_pos_of_pos_pos hnegx hy
  rw [CoreRing.neg_mul] at hpos
  change 0 < -(CoreRing.mul x y).num at hpos
  omega

-- ============================================================================
-- 2. Lowest-order nonzero coefficient of a polynomial in Poly Q
-- ============================================================================

private abbrev idQ : InjRingEndo Q := InjRingEndo.id Q
private abbrev zDerQ : SkewDeriv idQ := SkewDeriv.zero idQ

private def firstNonzero : List Q → Q
  | [] => CoreRing.zero
  | a :: xs => if a = CoreRing.zero then firstNonzero xs else a

private theorem firstNonzero_cons_zero (xs : List Q) :
    firstNonzero (CoreRing.zero :: xs) = firstNonzero xs := by
  simp [firstNonzero]

private theorem firstNonzero_cons_ne {a : Q} (ha : a ≠ CoreRing.zero) (xs : List Q) :
    firstNonzero (a :: xs) = a := by
  simp [firstNonzero, ha]

private theorem firstNonzero_ne_zero {p : List Q} (hp : SkewList.Normalized p) (hne : p ≠ []) :
    firstNonzero p ≠ CoreRing.zero := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    by_cases ha : a = CoreRing.zero
    · subst ha
      rw [firstNonzero_cons_zero]
      cases xs with
      | nil => exact absurd rfl hp
      | cons b ys => exact ih hp (by intro h; cases h)
    · rw [firstNonzero_cons_ne ha]; exact ha

private theorem mulT_poly_eq (q : List Q) (hq : SkewList.Normalized q) (hne : q ≠ []) :
    SkewList.mulT idQ zDerQ q = CoreRing.zero :: q := by
  induction q with
  | nil => exact absurd rfl hne
  | cons b qs ih =>
    unfold SkewList.mulT
    change SkewList.scons CoreRing.zero (SkewList.addConst b (SkewList.mulT idQ zDerQ qs)) = CoreRing.zero :: b :: qs
    cases qs with
    | nil =>
      have hb : b ≠ CoreRing.zero := hq
      simp [SkewList.mulT, SkewList.addConst, SkewList.scons, hb]
    | cons c cs =>
      rw [ih hq (by intro h; cases h)]
      simp only [SkewList.addConst, SkewList.scons]
      rw [CoreRing.add_zero]

private theorem mul_cons_zero_right (p q : List Q) (hq : SkewList.Normalized q) (hne : q ≠ []) :
    SkewList.mul idQ zDerQ p (CoreRing.zero :: q) =
    SkewList.scons CoreRing.zero (SkewList.mul idQ zDerQ p q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    unfold SkewList.mul
    have hsmul : SkewList.smul a (CoreRing.zero :: q) =
                 SkewList.scons CoreRing.zero (SkewList.smul a q) := by
      unfold SkewList.smul
      by_cases ha : a = CoreRing.zero
      · simp [ha, SkewList.scons]
      · simp only [ha, ↓reduceIte, List.map_cons, CoreRing.mul_zero]
        cases q with
        | nil => exact absurd rfl hne
        | cons b qs => rfl
    have hnorm0 : SkewList.Normalized (CoreRing.zero :: q) := by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => exact hq
    rw [hsmul, mulT_poly_eq (CoreRing.zero :: q) hnorm0 (by intro h; cases h),
        mulT_poly_eq q hq hne, ih (CoreRing.zero :: q) hnorm0 (by intro h; cases h)]
    generalize SkewList.smul a q = X
    generalize SkewList.mul idQ zDerQ ps (CoreRing.zero :: q) = Y
    cases X with
    | nil =>
      cases Y with
      | nil => rfl
      | cons y ys =>
        show SkewList.add [] (CoreRing.zero :: y :: ys) = CoreRing.zero :: SkewList.add [] (y :: ys)
        rfl
    | cons x xs =>
      cases Y with
      | nil =>
        show SkewList.add (CoreRing.zero :: x :: xs) [] = CoreRing.zero :: SkewList.add (x :: xs) []
        rfl
      | cons y ys =>
        show SkewList.scons (CoreRing.add CoreRing.zero CoreRing.zero) (SkewList.add (x :: xs) (y :: ys)) =
             SkewList.scons CoreRing.zero (SkewList.add (x :: xs) (y :: ys))
        rw [CoreRing.add_zero]

private theorem firstNonzero_scons_zero (l : List Q) :
    firstNonzero (SkewList.scons CoreRing.zero l) = firstNonzero l := by
  cases l with
  | nil => rfl
  | cons a xs => exact firstNonzero_cons_zero (a :: xs)

private theorem firstNonzero_mul {p q : List Q}
    (hp : SkewList.Normalized p) (hpne : p ≠ [])
    (hq : SkewList.Normalized q) (hqne : q ≠ []) :
    firstNonzero (SkewList.mul idQ zDerQ p q) = CoreRing.mul (firstNonzero p) (firstNonzero q) := by
  induction p generalizing q with
  | nil => exact absurd rfl hpne
  | cons a ps ih =>
    by_cases ha : a = CoreRing.zero
    · subst ha
      have hps_ne : ps ≠ [] := by
        intro h; subst h; exact hp rfl
      have hps_norm : SkewList.Normalized ps := SkewList.normalized_tail hp
      unfold SkewList.mul SkewList.smul
      simp only [↓reduceIte]
      change firstNonzero (SkewList.mul idQ zDerQ ps (SkewList.mulT idQ zDerQ q)) = _
      rw [mulT_poly_eq q hq hqne]
      have hnorm0 : SkewList.Normalized (CoreRing.zero :: q) := by
        cases q with
        | nil => exact absurd rfl hqne
        | cons _ _ => exact hq
      rw [ih hps_norm hps_ne hnorm0 (by intro h; cases h)]
      rw [firstNonzero_cons_zero, firstNonzero_cons_zero]
    · clear ih
      induction q with
      | nil => exact absurd rfl hqne
      | cons b qs ihq =>
        by_cases hb : b = CoreRing.zero
        · subst hb
          have hqs_ne : qs ≠ [] := by
            intro h; subst h; exact hq rfl
          have hqs_norm : SkewList.Normalized qs := SkewList.normalized_tail hq
          rw [mul_cons_zero_right (a :: ps) qs hqs_norm hqs_ne, firstNonzero_scons_zero]
          rw [ihq hqs_norm hqs_ne, firstNonzero_cons_zero]
        · unfold SkewList.mul
          have hsmul : SkewList.smul a (b :: qs) = CoreRing.mul a b :: qs.map (CoreRing.mul a) := by
            simp [SkewList.smul, ha]
          rw [hsmul, mulT_poly_eq (b :: qs) hq (by intro h; cases h)]
          rw [mul_cons_zero_right ps (b :: qs) hq (by intro h; cases h)]
          have hab : CoreRing.mul a b ≠ CoreRing.zero := CoreDivRing.mul_ne_zero ha hb
          rw [firstNonzero_cons_ne ha, firstNonzero_cons_ne hb]
          cases htail : SkewList.mul idQ zDerQ ps (b :: qs) with
          | nil =>
            show firstNonzero (SkewList.add (CoreRing.mul a b :: qs.map (CoreRing.mul a)) []) = CoreRing.mul a b
            exact firstNonzero_cons_ne hab _
          | cons t ts =>
            show firstNonzero (SkewList.scons (CoreRing.add (CoreRing.mul a b) CoreRing.zero)
                   (SkewList.add (qs.map (CoreRing.mul a)) (t :: ts))) = CoreRing.mul a b
            rw [CoreRing.add_zero]
            cases hadd : SkewList.add (qs.map (CoreRing.mul a)) (t :: ts) with
            | nil =>
              simp [SkewList.scons, hab, firstNonzero]
            | cons u us =>
              exact firstNonzero_cons_ne hab _

-- ============================================================================
-- 3. General Non-Square Theorem for H(x) ∈ Q[x] with H(0) < 0
-- ============================================================================

theorem neg_const_not_square_poly (H : Poly Q)
    (hHne : H ≠ SkewPoly.zero) (hHneg : (firstNonzero H.coeffs).num < 0)
    (a b : Poly Q) (heq : SkewPoly.mul a a = SkewPoly.mul H (SkewPoly.mul b b)) :
    a = SkewPoly.zero ∧ b = SkewPoly.zero := by
  by_cases hb : b = SkewPoly.zero
  · subst hb
    have hbb : SkewPoly.mul (SkewPoly.zero : Poly Q) SkewPoly.zero = SkewPoly.zero :=
      CoreRing.zero_mul _
    rw [hbb] at heq
    have hHz : SkewPoly.mul H SkewPoly.zero = SkewPoly.zero := CoreRing.mul_zero _
    rw [hHz] at heq
    by_cases ha : a = SkewPoly.zero
    · exact ⟨ha, rfl⟩
    · exact absurd heq (SkewPoly.mul_ne_zero ha ha)
  · have hbb_ne : SkewPoly.mul b b ≠ SkewPoly.zero := SkewPoly.mul_ne_zero hb hb
    have hrhs_ne : SkewPoly.mul H (SkewPoly.mul b b) ≠ SkewPoly.zero :=
      SkewPoly.mul_ne_zero hHne hbb_ne
    have ha : a ≠ SkewPoly.zero := by
      intro haz; subst haz
      have h0 : SkewPoly.mul (SkewPoly.zero : Poly Q) SkewPoly.zero = SkewPoly.zero :=
        CoreRing.zero_mul _
      rw [h0] at heq
      exact hrhs_ne heq.symm
    have hane : a.coeffs ≠ [] := fun h => ha (SkewPoly.ext h)
    have hbne : b.coeffs ≠ [] := fun h => hb (SkewPoly.ext h)
    have hHne' : H.coeffs ≠ [] := fun h => hHne (SkewPoly.ext h)
    have hbbne' : (SkewPoly.mul b b).coeffs ≠ [] := fun h => hbb_ne (SkewPoly.ext h)
    have hfn := congrArg (fun p : Poly Q => firstNonzero p.coeffs) heq
    change firstNonzero (SkewList.mul idQ zDerQ a.coeffs a.coeffs) =
           firstNonzero (SkewList.mul idQ zDerQ H.coeffs (SkewPoly.mul b b).coeffs) at hfn
    rw [firstNonzero_mul a.norm hane a.norm hane,
        firstNonzero_mul H.norm hHne' (SkewPoly.mul b b).norm hbbne'] at hfn
    change CoreRing.mul (firstNonzero a.coeffs) (firstNonzero a.coeffs) =
           CoreRing.mul (firstNonzero H.coeffs) (firstNonzero (SkewList.mul idQ zDerQ b.coeffs b.coeffs)) at hfn
    rw [firstNonzero_mul b.norm hbne b.norm hbne] at hfn
    have hfa_ne : firstNonzero a.coeffs ≠ CoreRing.zero := firstNonzero_ne_zero a.norm hane
    have hfb_ne : firstNonzero b.coeffs ≠ CoreRing.zero := firstNonzero_ne_zero b.norm hbne
    have hlhs_pos : 0 < (CoreRing.mul (firstNonzero a.coeffs) (firstNonzero a.coeffs)).num :=
      Q_sq_num_pos hfa_ne
    have hfb_sq_pos : 0 < (CoreRing.mul (firstNonzero b.coeffs) (firstNonzero b.coeffs)).num :=
      Q_sq_num_pos hfb_ne
    have hrhs_neg : (CoreRing.mul (firstNonzero H.coeffs)
                      (CoreRing.mul (firstNonzero b.coeffs) (firstNonzero b.coeffs))).num < 0 :=
      Q_mul_num_neg_of_neg_pos hHneg hfb_sq_pos
    rw [hfn] at hlhs_pos
    omega

theorem neg_const_not_square_ratFunc (H : Poly Q)
    (hHne : H ≠ SkewPoly.zero) (hHneg : (firstNonzero H.coeffs).num < 0)
    (a b : RatFunc Q)
    (heq : CoreRing.mul a a = CoreRing.mul (RatFunc.ofPoly H) (CoreRing.mul b b)) :
    a = CoreRing.zero ∧ b = CoreRing.zero := by
  refine Quot.inductionOn a (fun fa => Quot.inductionOn b (fun fb heq => ?_)) heq
  have hrel : CoreRing.mul (SkewPoly.mul fa.num fa.num) (SkewPoly.mul fb.den fb.den) =
              CoreRing.mul (SkewPoly.mul H (SkewPoly.mul fb.num fb.num)) (SkewPoly.mul fa.den fa.den) := by
    have h1 := RatFunc.mk_eq_iff.mp heq
    change CoreRing.mul (SkewPoly.mul fa.num fa.num) (SkewPoly.mul SkewPoly.one (SkewPoly.mul fb.den fb.den)) =
           CoreRing.mul (SkewPoly.mul H (SkewPoly.mul fb.num fb.num)) (SkewPoly.mul fa.den fa.den) at h1
    have hone : SkewPoly.mul (SkewPoly.one : Poly Q) (SkewPoly.mul fb.den fb.den) =
                SkewPoly.mul fb.den fb.den := CoreRing.one_mul _
    rw [hone] at h1
    exact h1
  have hl : SkewPoly.mul (SkewPoly.mul fa.num fb.den) (SkewPoly.mul fa.num fb.den) =
            CoreRing.mul (SkewPoly.mul fa.num fa.num) (SkewPoly.mul fb.den fb.den) := by
    show CoreRing.mul (CoreRing.mul fa.num fb.den) (CoreRing.mul fa.num fb.den) =
         CoreRing.mul (CoreRing.mul fa.num fa.num) (CoreRing.mul fb.den fb.den)
    rw [CoreRing.mul_assoc fa.num fb.den, ← CoreRing.mul_assoc fb.den fa.num fb.den,
        CoreCommRing.mul_comm fb.den fa.num, CoreRing.mul_assoc fa.num fb.den fb.den,
        ← CoreRing.mul_assoc]
  have hr : SkewPoly.mul H (SkewPoly.mul (SkewPoly.mul fb.num fa.den) (SkewPoly.mul fb.num fa.den)) =
            CoreRing.mul (SkewPoly.mul H (SkewPoly.mul fb.num fb.num)) (SkewPoly.mul fa.den fa.den) := by
    show CoreRing.mul H (CoreRing.mul (CoreRing.mul fb.num fa.den) (CoreRing.mul fb.num fa.den)) =
         CoreRing.mul (CoreRing.mul H (CoreRing.mul fb.num fb.num)) (CoreRing.mul fa.den fa.den)
    rw [CoreRing.mul_assoc H, CoreRing.mul_assoc fb.num fa.den,
        ← CoreRing.mul_assoc fa.den fb.num fa.den, CoreCommRing.mul_comm fa.den fb.num,
        CoreRing.mul_assoc fb.num fa.den fa.den, ← CoreRing.mul_assoc fb.num fb.num]
  have hsq : SkewPoly.mul (SkewPoly.mul fa.num fb.den) (SkewPoly.mul fa.num fb.den) =
             SkewPoly.mul H (SkewPoly.mul (SkewPoly.mul fb.num fa.den) (SkewPoly.mul fb.num fa.den)) := by
    rw [hl, hrel, ← hr]
  have ⟨h1, h2⟩ := neg_const_not_square_poly H hHne hHneg _ _ hsq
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
-- 4. Concrete Genus-2 Hyperelliptic Instantiations: X₀(23) and X₀(31)
-- ============================================================================

private def qInt2 (n : Int) : Q := Q.ofInt n

private def sexticPoly (c0 c1 c2 c3 c4 c5 c6 : Int) (hc6 : qInt2 c6 ≠ CoreRing.zero) : Poly Q :=
  ⟨[qInt2 c0, qInt2 c1, qInt2 c2, qInt2 c3, qInt2 c4, qInt2 c5, qInt2 c6], hc6⟩

def H23_poly : Poly Q := sexticPoly (-7) 10 (-11) 2 2 (-8) 1 (by decide)
def H23 : RatFunc Q := RatFunc.ofPoly H23_poly

def H31_poly : Poly Q := sexticPoly (-3) (-14) (-11) 18 6 (-8) 1 (by decide)
def H31 : RatFunc Q := RatFunc.ofPoly H31_poly

theorem H23_not_square : ∀ a b : RatFunc Q,
    CoreRing.mul a a = CoreRing.mul H23 (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero :=
  neg_const_not_square_ratFunc H23_poly (by decide) (by decide)

theorem H31_not_square : ∀ a b : RatFunc Q,
    CoreRing.mul a a = CoreRing.mul H31 (CoreRing.mul b b) → a = CoreRing.zero ∧ b = CoreRing.zero :=
  neg_const_not_square_ratFunc H31_poly (by decide) (by decide)

abbrev HyperellipticField23 := QuadExt (RatFunc Q) H23
abbrev HyperellipticField31 := QuadExt (RatFunc Q) H31

instance instField23 : CoreField HyperellipticField23 := QuadExt.toCoreField H23_not_square
instance instField31 : CoreField HyperellipticField31 := QuadExt.toCoreField H31_not_square

def deltaH23 : SkewDeriv (InjRingEndo.id HyperellipticField23) :=
  QuadExt.deltaE RatFunc.deriv inv2RatFunc two_mul_inv2RatFunc

def deltaH31 : SkewDeriv (InjRingEndo.id HyperellipticField31) :=
  QuadExt.deltaE RatFunc.deriv inv2RatFunc two_mul_inv2RatFunc

abbrev HyperellipticOp23 := SkewPoly HyperellipticField23 (InjRingEndo.id HyperellipticField23) deltaH23
abbrev HyperellipticOp31 := SkewPoly HyperellipticField31 (InjRingEndo.id HyperellipticField31) deltaH31

def hyperellipticOp23LeftOre : CorePushforward.LeftOreAlgebra HyperellipticOp23 :=
  SkewPoly.toLeftOreAlgebra HyperellipticField23 (InjRingEndo.id HyperellipticField23) deltaH23

def hyperellipticOp31LeftOre : CorePushforward.LeftOreAlgebra HyperellipticOp31 :=
  SkewPoly.toLeftOreAlgebra HyperellipticField31 (InjRingEndo.id HyperellipticField31) deltaH31

theorem pushforward_all_words_X0_23
    {Elem : Type} (act : CorePushforward.OreAction hyperellipticOp23LeftOre Elem)
    {s : CorePushforward.Step hyperellipticOp23LeftOre}
    {w : List (CorePushforward.Step hyperellipticOp23LeftOre)}
    {f₀ f₁ fₙ R₀ : Elem} {L₀ : HyperellipticOp23}
    (hL₀ : L₀ ≠ hyperellipticOp23LeftOre.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hstep : CorePushforward.StepRel act s f₀ f₁)
    (hword : CorePushforward.WordRel act w f₁ fₙ) :
    ∃ (Lₙ Qₙ : HyperellipticOp23),
      Lₙ ≠ hyperellipticOp23LeftOre.zero ∧ Qₙ ≠ hyperellipticOp23LeftOre.zero ∧
      act.eval Lₙ fₙ = act.eval Qₙ R₀ :=
  CorePushforward.pushforward_word_seed act hL₀ hseed hstep hword

theorem pushforward_all_words_X0_31
    {Elem : Type} (act : CorePushforward.OreAction hyperellipticOp31LeftOre Elem)
    {s : CorePushforward.Step hyperellipticOp31LeftOre}
    {w : List (CorePushforward.Step hyperellipticOp31LeftOre)}
    {f₀ f₁ fₙ R₀ : Elem} {L₀ : HyperellipticOp31}
    (hL₀ : L₀ ≠ hyperellipticOp31LeftOre.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hstep : CorePushforward.StepRel act s f₀ f₁)
    (hword : CorePushforward.WordRel act w f₁ fₙ) :
    ∃ (Lₙ Qₙ : HyperellipticOp31),
      Lₙ ≠ hyperellipticOp31LeftOre.zero ∧ Qₙ ≠ hyperellipticOp31LeftOre.zero ∧
      act.eval Lₙ fₙ = act.eval Qₙ R₀ :=
  CorePushforward.pushforward_word_seed act hL₀ hseed hstep hword

end CoreConcrete
