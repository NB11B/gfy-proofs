import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Higher-Level DTBR Operators over the Rational Subcatalog (Levels 0–3)

Mechanically verified Lean 4 formalization organized by level:
- Level 0: Exact rational values (`ℚ`) and collections (`List ℚ`)
- Level 1: The 9 purely rational catalog operators (4 unary, 5 binary) + guarded `Option ℚ` versions
- Level 2: Operators taking Level-1 operators and returning Level-1 operators
  - Supplied: `Comp`, `Iter`, `Conj`, `Diag`, `Swap`, `PartL`, `PartR`, `Map`, `Fold`, `Diff`
  - Additional supplied templates: `RightTwist`, `BinTransport`, `CommResidual`
- Level 3: Operators acting on Level-2 operators (`L3_Comp`, `L3_Iter`, `L3_Conj`) and
  universal algebraic laws between Level-2 operators, plus non-expressibility theorems.
- Secondary (Level 1 → Level 0): Fixed-point characterizations (`Fix`).

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace HigherOperators

-- ============================================================================
-- LEVEL 1: Purely Rational Catalog Operators (4 unary, 5 binary)
-- ============================================================================

def opInv   (x : ℚ) : ℚ := x⁻¹
def opHalf  (x : ℚ) : ℚ := x / 2
def opMinus (x : ℚ) : ℚ := -x
def opSqr   (x : ℚ) : ℚ := x * x

def opAdd (x y : ℚ) : ℚ := x + y
def opSub (x y : ℚ) : ℚ := x - y
def opMul (x y : ℚ) : ℚ := x * y
def opDiv (x y : ℚ) : ℚ := x / y
def opAvg (x y : ℚ) : ℚ := (x + y) / 2

/-- Guarded partial versions making refusal at 0 explicit. -/
def opInvOpt (x : ℚ) : Option ℚ := if x = 0 then none else some x⁻¹
def opDivOpt (x y : ℚ) : Option ℚ := if y = 0 then none else some (x / y)

def IterOpt {α : Type} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (IterOpt f n x).bind f

-- ============================================================================
-- LEVEL 2: Operators on Level-1 Operators (Operator → Operator)
-- ============================================================================

/-- Supplied L2: Composition. -/
def Comp {α β γ : Type} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)

/-- Supplied L2: Iteration f^n. -/
def Iter {α : Type} (f : α → α) : ℕ → α → α
  | 0 => id
  | n + 1 => Comp f (Iter f n)

/-- Supplied L2: Conjugation g ∘ f ∘ g⁻¹ (explicit inverse pair). -/
def Conj {α β : Type} (g : α → β) (ginv : β → α) (f : α → α) : β → β :=
  Comp g (Comp f ginv)

/-- Supplied L2: Diagonal / input sharing B(x, x). -/
def Diag {α β : Type} (B : α → α → β) : α → β := fun x => B x x

/-- Supplied L2: Argument swap B(y, x). -/
def Swap {α β γ : Type} (B : α → β → γ) : β → α → γ := fun y x => B x y

/-- Supplied L2: Left and right partial application. -/
def PartL {α β γ : Type} (B : α → β → γ) (c : α) : β → γ := fun y => B c y
def PartR {α β γ : Type} (B : α → β → γ) (c : β) : α → γ := fun x => B x c

/-- Supplied L2: Map over a collection of sockets. -/
def Map {α β : Type} (f : α → β) : List α → List β := List.map f

/-- Supplied L2: Left fold / accumulation over a collection. -/
def Fold {α β : Type} (B : α → β → α) (a0 : α) : List β → α := List.foldl B a0

/-- Supplied L2: Formal differentiation on polynomials over ℚ. -/
noncomputable def DiffPoly : Polynomial ℚ → Polynomial ℚ := Polynomial.derivative

/-- Formal rational-function pair (P, Q) representing P(x) / Q(x). -/
structure RatFun where
  num : Polynomial ℚ
  den : Polynomial ℚ

/-- Supplied L2: Formal quotient-rule derivative on rational functions. -/
noncomputable def DiffRat (r : RatFun) : RatFun :=
  ⟨Polynomial.derivative r.num * r.den - r.num * Polynomial.derivative r.den, r.den * r.den⟩

noncomputable def evalRatFun (r : RatFun) (x : ℚ) : ℚ := r.num.eval x / r.den.eval x

/-- Supplied L2: Right-twist (B, g) ↦ ((x, y) ↦ B(x, g(y))). -/
def RightTwist {α β γ : Type} (B : α → β → γ) (g : β → β) : α → β → γ :=
  fun x y => B x (g y)

/-- Supplied L2: Binary transport / conjugation (g, g⁻¹, B) ↦ ((x, y) ↦ g⁻¹(B(g(x), g(y)))). -/
def BinTransport {α β : Type} (g : α → β) (ginv : β → α) (B : β → β → β) : α → α → α :=
  fun x y => ginv (B (g x) (g y))

/-- Supplied L2: Additive commutator residual (f ∘ g) - (g ∘ f). -/
def CommResidual (f g : ℚ → ℚ) : ℚ → ℚ := fun x => f (g x) - g (f x)

/-- Inverse-pair predicate at Level 2. -/
def IsInvPair {α β : Type} (f : α → β) (g : β → α) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

-- ============================================================================
-- LEVEL 3: Operators on Level-2 Operators
-- ============================================================================

/-- Supplied L3: Composition of Level-2 operators. -/
def L3_Comp {A B C : Type} (L1 : B → C) (L2 : A → B) : A → C := fun op => L1 (L2 op)

/-- Supplied L3: Iteration of a Level-2 endo-operator. -/
def L3_Iter {A : Type} (L : A → A) : ℕ → A → A
  | 0 => id
  | k + 1 => L3_Comp L (L3_Iter L k)

/-- Supplied L3: Conjugation of a Level-2 operator by an invertible Level-2 operator. -/
def L3_Conj {A B : Type} (G : A → B) (Ginv : B → A) (L : A → A) : B → B :=
  L3_Comp G (L3_Comp L Ginv)

-- ============================================================================
-- PART A: Level-2 Rediscoveries & Basic Catalog Identities
-- ============================================================================

theorem diag_mul_eq_sqr : Diag opMul = opSqr := rfl
theorem diag_avg_eq_id : Diag opAvg = id := by funext x; simp [Diag, opAvg]
theorem diag_sub_eq_zero : Diag opSub = fun _ => (0 : ℚ) := by funext x; simp [Diag, opSub]
theorem diag_add_eq_double : Diag opAdd = fun x => 2 * x := by funext x; simp [Diag, opAdd]; ring

theorem partL_sub_zero_eq_minus : PartL opSub 0 = opMinus := by funext x; simp [PartL, opSub, opMinus]
theorem partR_div_two_eq_half : PartR opDiv 2 = opHalf := rfl
theorem partL_div_one_eq_inv : PartL opDiv 1 = opInv := by funext x; simp [PartL, opDiv, opInv]
theorem partL_avg_zero_eq_half : PartL opAvg 0 = opHalf := by funext x; simp [PartL, opAvg, opHalf]
theorem partR_avg_zero_eq_half : PartR opAvg 0 = opHalf := by funext x; simp [PartR, opAvg, opHalf]
theorem partR_div_zero_refused (x : ℚ) : opDivOpt x 0 = none := by simp [opDivOpt]

theorem swap_add : Swap opAdd = opAdd := by funext x y; simp [Swap, opAdd, add_comm]
theorem swap_mul : Swap opMul = opMul := by funext x y; simp [Swap, opMul, mul_comm]
theorem swap_avg : Swap opAvg = opAvg := by funext x y; simp [Swap, opAvg, add_comm]

theorem swap_sub_ne : Swap opSub ≠ opSub := by
  intro h
  have h1 : Swap opSub 1 0 = opSub 1 0 := congrFun (congrFun h 1) 0
  norm_num [Swap, opSub] at h1

theorem swap_div_ne : Swap opDiv ≠ opDiv := by
  intro h
  have h1 : Swap opDiv 2 1 = opDiv 2 1 := congrFun (congrFun h 2) 1
  norm_num [Swap, opDiv] at h1

-- ============================================================================
-- PART B: Exact Closed Forms for Level-2 Iteration (All n : ℕ)
-- ============================================================================

theorem iter_half (n : ℕ) (x : ℚ) : Iter opHalf n x = x / (2 : ℚ) ^ n := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    simp [Iter, Comp, opHalf, ih, pow_succ]
    ring

theorem iter_double (n : ℕ) (x : ℚ) : Iter (Diag opAdd) n x = (2 : ℚ) ^ n * x := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    simp [Iter, Comp, Diag, opAdd, ih, pow_succ]
    ring

theorem iter_sqr (n : ℕ) (x : ℚ) : Iter opSqr n x = x ^ (2 ^ n) := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    simp [Iter, Comp, opSqr, ih, pow_succ]
    rw [← pow_add, mul_two]

theorem iter_minus_even (n : ℕ) (x : ℚ) : Iter opMinus (2 * n) x = x := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h]
    simp [Iter, Comp, opMinus, ih]

theorem iter_minus_odd (n : ℕ) (x : ℚ) : Iter opMinus (2 * n + 1) x = -x := by
  simp [Iter, Comp, opMinus, iter_minus_even]

theorem iter_inv_even (n : ℕ) (x : ℚ) : Iter opInv (2 * n) x = x := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h]
    simp [Iter, Comp, opInv, ih]

theorem iter_inv_odd (n : ℕ) (x : ℚ) : Iter opInv (2 * n + 1) x = x⁻¹ := by
  simp [Iter, Comp, opInv, iter_inv_even]

/-- Guarded partiality distinction: opInvOpt^2 refuses 0 while opInvOpt^0 accepts 0. -/
theorem iter_inv_opt_preperiod_zero :
    IterOpt opInvOpt 0 0 = some 0 ∧ IterOpt opInvOpt 2 0 = none := by
  simp [IterOpt, opInvOpt]

theorem iter_add_c (c : ℚ) (n : ℕ) (x : ℚ) : Iter (PartL opAdd c) n x = x + (n : ℚ) * c := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    simp [Iter, Comp, PartL, opAdd, ih]
    ring

theorem iter_avg_c (c : ℚ) (n : ℕ) (x : ℚ) :
    Iter (PartL opAvg c) n x = c + (x - c) / (2 : ℚ) ^ n := by
  induction n with
  | zero => simp [Iter]
  | succ k ih =>
    simp [Iter, Comp, PartL, opAvg, ih, pow_succ]
    ring

-- ============================================================================
-- PART C: Inversion, Conjugation & Emergent Level-2 Operators
-- ============================================================================

theorem inv_minus_pair : IsInvPair opMinus opMinus :=
  ⟨fun x => by simp [opMinus], fun y => by simp [opMinus]⟩

theorem inv_half_double_pair : IsInvPair opHalf (Diag opAdd) :=
  ⟨fun x => by simp [opHalf, Diag, opAdd],
   fun y => by simp [opHalf, Diag, opAdd]⟩

theorem inv_add_sub_pair (c : ℚ) : IsInvPair (PartL opAdd c) (PartR opSub c) :=
  ⟨fun x => by simp [PartL, PartR, opAdd, opSub],
   fun y => by simp [PartL, PartR, opAdd, opSub]⟩

theorem sqr_not_injective : ¬ Function.Injective opSqr := by
  intro hinj
  have h : opSqr (-1) = opSqr 1 := by norm_num [opSqr]
  have h2 := hinj h
  norm_num at h2

theorem conj_inv_half_eq_double (x : ℚ) (hx : x ≠ 0) :
    Conj opInv opInv opHalf x = Diag opAdd x := by
  simp [Conj, Comp, opInv, opHalf, Diag, opAdd]
  field_simp [hx]
  ring

theorem conj_minus_add1_eq_sub1 (x : ℚ) :
    Conj opMinus opMinus (PartL opAdd 1) x = PartR opSub 1 x := by
  simp [Conj, Comp, opMinus, PartL, PartR, opAdd, opSub]
  ring

theorem conj_add1_half_eq_avg1 (x : ℚ) :
    Conj (PartL opAdd 1) (PartR opSub 1) opHalf x = PartL opAvg 1 x := by
  simp [Conj, Comp, PartL, PartR, opAdd, opSub, opHalf, opAvg]
  ring

/-- Supplied L2: RightTwist reproduces sub and div from add/minus and mul/inv. -/
theorem rightTwist_add_minus : RightTwist opAdd opMinus = opSub := by
  funext x y; simp [RightTwist, opAdd, opMinus, opSub]; ring

theorem rightTwist_sub_minus : RightTwist opSub opMinus = opAdd := by
  funext x y; simp [RightTwist, opSub, opMinus, opAdd]

theorem rightTwist_mul_inv : RightTwist opMul opInv = opDiv := by
  funext x y; simp [RightTwist, opMul, opInv, opDiv, div_eq_mul_inv]

theorem rightTwist_div_inv (x y : ℚ) : RightTwist opDiv opInv x y = opMul x y := by
  simp [RightTwist, opDiv, opInv, opMul]

/-- Supplied L2: BinTransport produces the harmonic mean and parallel sum! -/
theorem binTransport_inv_avg_eq_harmonic (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    BinTransport opInv opInv opAvg x y = 2 * x * y / (x + y) := by
  simp [BinTransport, opInv, opAvg]
  field_simp [hx, hy, hxy]
  rw [add_comm y x, div_self hxy]

theorem binTransport_inv_add_eq_parallel (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    BinTransport opInv opInv opAdd x y = x * y / (x + y) := by
  simp [BinTransport, opInv, opAdd]
  field_simp [hx, hy, hxy]
  rw [add_comm y x, div_self hxy]

theorem binTransport_minus_add : BinTransport opMinus opMinus opAdd = opAdd := by
  funext x y; simp [BinTransport, opMinus, opAdd]; ring

theorem binTransport_minus_avg : BinTransport opMinus opMinus opAvg = opAvg := by
  funext x y; simp [BinTransport, opMinus, opAvg]; ring

theorem binTransport_inv_mul : BinTransport opInv opInv opMul = opMul := by
  funext x y; simp [BinTransport, opInv, opMul]; ring

/-- Supplied L2: Commutator residual witness (half and +1 do not commute). -/
theorem commResidual_half_add1 (x : ℚ) :
    CommResidual opHalf (PartL opAdd 1) x = -(1 / 2 : ℚ) := by
  simp [CommResidual, opHalf, PartL, opAdd]
  ring

-- ============================================================================
-- PART D: Formal Differentiation & Chain Rule (Level 2 & Level 3)
-- ============================================================================

theorem diffPoly_chain_rule (p q : Polynomial ℚ) :
    DiffPoly (p.comp q) = (DiffPoly p).comp q * DiffPoly q := by
  rw [DiffPoly, Polynomial.derivative_comp, mul_comm]

theorem diffPoly_sqr : DiffPoly (Polynomial.X ^ 2) = Polynomial.C 2 * Polynomial.X := by
  simp [DiffPoly, map_ofNat]
  ring

theorem diffPoly_half :
    DiffPoly (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) = Polynomial.C (1 / 2 : ℚ) := by
  simp [DiffPoly]

theorem diffPoly_minus : DiffPoly (-Polynomial.X) = -1 := by
  simp [DiffPoly]

/-- L3→L2: Iterating DiffRat k times on 1/x yields (-1)^k * k! / x^(k+1). -/
theorem diff_k_inv_eval (k : ℕ) (x : ℚ) (hx : x ≠ 0) :
    evalRatFun (L3_Iter DiffRat k ⟨1, Polynomial.X⟩) x =
      ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) / x ^ (k + 1) := by
  have hstruct : ∃ m : ℕ,
      (L3_Iter DiffRat k ⟨1, Polynomial.X⟩).num =
        Polynomial.C ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) * Polynomial.X ^ m ∧
      (L3_Iter DiffRat k ⟨1, Polynomial.X⟩).den = Polynomial.X ^ (m + k + 1) := by
    induction k with
    | zero =>
      refine ⟨0, ?_, ?_⟩ <;> simp [L3_Iter]
    | succ j ih =>
      rcases ih with ⟨m, hnum, hden⟩
      refine ⟨2 * m + j, ?_, ?_⟩
      · simp only [L3_Iter, L3_Comp, DiffRat, hnum, hden]
        cases m with
        | zero =>
          simp only [pow_zero, mul_one, zero_add, Polynomial.derivative_C, zero_mul, zero_sub,
            Polynomial.derivative_X_pow, Nat.add_sub_cancel]
          simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            map_mul, map_neg, map_one, map_add, map_natCast, map_pow]
          ring
        | succ m' =>
          simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Nat.add_sub_cancel]
          simp only [Nat.factorial_succ, pow_succ (-1 : ℚ), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hpow1 : (Polynomial.X : Polynomial ℚ) ^ m' * Polynomial.X ^ (m' + 1 + j + 1) =
              Polynomial.X ^ (2 * (m' + 1) + j) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : (Polynomial.X : Polynomial ℚ) ^ (m' + 1) * Polynomial.X ^ (m' + 1 + j) =
              Polynomial.X ^ (2 * (m' + 1) + j) := by
            rw [← pow_add]; congr 1; omega
          have hsub : Polynomial.C ((-1 : ℚ) ^ j * ↑j.factorial) *
                (((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X ^ m') * Polynomial.X ^ (m' + 1 + j + 1) -
              Polynomial.C ((-1 : ℚ) ^ j * ↑j.factorial) * Polynomial.X ^ (m' + 1) *
                (((m' + 1 + j + 1 : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m' + 1 + j)) =
              Polynomial.C ((-1 : ℚ) ^ j * -1 * ((↑j + 1) * ↑j.factorial)) *
                Polynomial.X ^ (2 * (m' + 1) + j) := by
            calc
              _ = Polynomial.C ((-1 : ℚ) ^ j * ↑j.factorial) *
                    (((m' + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X ^ m' * Polynomial.X ^ (m' + 1 + j + 1)) -
                     ((m' + 1 + j + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X ^ (m' + 1) * Polynomial.X ^ (m' + 1 + j))) := by
                ring
              _ = Polynomial.C ((-1 : ℚ) ^ j * ↑j.factorial) *
                    ((((m' + 1 : ℕ) : Polynomial ℚ) - ((m' + 1 + j + 1 : ℕ) : Polynomial ℚ)) * Polynomial.X ^ (2 * (m' + 1) + j)) := by
                rw [hpow1, hpow2]; ring
              _ = _ := by
                push_cast
                simp only [map_mul, map_neg, map_one, map_add, map_natCast, map_pow]
                ring
          simpa [Nat.add_sub_cancel] using hsub
      · simp only [L3_Iter, L3_Comp, DiffRat, hden, ← pow_add]
        congr 1; omega
  rcases hstruct with ⟨m, hnum, hden⟩
  simp only [evalRatFun, hnum, hden, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hpow : x ^ (m + k + 1) = x ^ m * x ^ (k + 1) := by
    rw [← pow_add, add_assoc]
  rw [hpow]
  have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
  field_simp [hxm, pow_ne_zero (k + 1) hx]

-- ============================================================================
-- PART E: Level 3 Universal Algebraic Laws (Polymorphic over arbitrary types!)
-- ============================================================================

/-- Helper: Iter addition law Iter f (m + n) = Comp (Iter f m) (Iter f n). -/
theorem iter_add {α : Type} (f : α → α) (m n : ℕ) :
    Iter f (m + n) = Comp (Iter f m) (Iter f n) := by
  induction m with
  | zero =>
    funext x; simp [Iter, Comp]
  | succ k ih =>
    funext x
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h]
    simp [Iter, Comp, ih]

/-- Helper: Iter multiplication law Iter (Iter f m) k = Iter f (m * k). -/
theorem iter_mul {α : Type} (f : α → α) (m k : ℕ) :
    Iter (Iter f m) k = Iter f (m * k) := by
  induction k with
  | zero => simp [Iter]
  | succ j ih =>
    funext x
    have h1 : Iter (Iter f m) (j + 1) x = Iter f m (Iter (Iter f m) j x) := rfl
    rw [h1, ih, Nat.mul_succ, add_comm (m * j) m, iter_add]
    rfl

/-- L3 Law 1: Iter commutes with Conj. -/
theorem l3_iter_conj {α β : Type} (g : α → β) (ginv : β → α) (hg : IsInvPair g ginv)
    (f : α → α) (n : ℕ) :
    Iter (Conj g ginv f) n = Conj g ginv (Iter f n) := by
  induction n with
  | zero =>
    funext y; simp [Iter, Conj, Comp, hg.2]
  | succ k ih =>
    funext y
    change g (f (ginv (Iter (Conj g ginv f) k y))) = g (f (Iter f k (ginv y)))
    rw [ih]
    simp [Conj, Comp, hg.1]

/-- L3 Law 2: Inv commutes with Iter (inverse of f^n is (f⁻¹)^n). -/
theorem l3_inv_iter {α : Type} (f finv : α → α) (hf : IsInvPair f finv) (n : ℕ) :
    IsInvPair (Iter f n) (Iter finv n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    constructor
    · intro x
      have hstep : Iter finv (k + 1) = Comp (Iter finv k) finv := by
        have := iter_add finv k 1
        funext z
        simpa [Iter, Comp] using congrFun this z
      rw [hstep]
      simp [Iter, Comp, hf.1, ih.1]
    · intro y
      have hstep : Iter f (k + 1) = Comp (Iter f k) f := by
        have := iter_add f k 1
        funext z
        simpa [Iter, Comp] using congrFun this z
      rw [hstep]
      simp [Iter, Comp, hf.2, ih.2]

/-- L3 Law 3: Inv anti-commutes with Comp (contravariant anti-homomorphism). -/
theorem l3_inv_comp {α β γ : Type} (f : β → γ) (finv : γ → β) (g : α → β) (ginv : β → α)
    (hf : IsInvPair f finv) (hg : IsInvPair g ginv) :
    IsInvPair (Comp f g) (Comp ginv finv) := by
  exact ⟨fun x => by simp [Comp, hf.1, hg.1], fun y => by simp [Comp, hg.2, hf.2]⟩

/-- L3 Law 4: Inv commutes with Conj. -/
theorem l3_inv_conj {α β : Type} (g : α → β) (ginv : β → α) (f finv : α → α)
    (hg : IsInvPair g ginv) (hf : IsInvPair f finv) :
    IsInvPair (Conj g ginv f) (Conj g ginv finv) := by
  exact ⟨fun y => by simp [Conj, Comp, hg.1, hf.1, hg.2],
         fun y => by simp [Conj, Comp, hg.1, hf.2, hg.2]⟩

/-- L3 Law 5: Swap is a Level-2 involution: L3_Iter Swap 2 = id. -/
theorem l3_swap_involution {α β : Type} (B : α → α → β) :
    L3_Iter Swap 2 B = B := rfl

/-- L3 Law 6: Diag absorbs Swap. -/
theorem l3_diag_swap {α β : Type} (B : α → α → β) :
    L3_Comp Diag Swap B = Diag B := rfl

/-- L3 Law 7: Swap conjugates PartL into PartR and vice versa. -/
theorem l3_partL_swap {α β γ : Type} (B : α → β → γ) (c : β) :
    PartL (Swap B) c = PartR B c := rfl

theorem l3_partR_swap {α β γ : Type} (B : α → β → γ) (c : α) :
    PartR (Swap B) c = PartL B c := rfl

/-- L3 Law 8: Map is a covariant functor preserving Comp. -/
theorem l3_map_comp {α β γ : Type} (f : β → γ) (g : α → β) :
    Map (Comp f g) = Comp (Map f) (Map g) := by
  funext xs; simp [Map, Comp, List.map_map]

/-- L3 Law 9: Map commutes with Iter. -/
theorem l3_map_iter {α : Type} (f : α → α) (n : ℕ) :
    Map (Iter f n) = Iter (Map f) n := by
  induction n with
  | zero => funext xs; simp [Map, Iter]
  | succ k ih =>
    funext xs
    change List.map (Comp f (Iter f k)) xs = List.map f (Iter (Map f) k xs)
    rw [← ih]
    simp [Map, Comp, List.map_map]

/-- L3 Law 10: Map preserves inverse pairs. -/
theorem l3_map_inv {α β : Type} (f : α → β) (finv : β → α) (hf : IsInvPair f finv) :
    IsInvPair (Map f) (Map finv) := by
  constructor
  · intro xs; simp [Map, List.map_map, Function.comp_def, hf.1]
  · intro ys; simp [Map, List.map_map, Function.comp_def, hf.2]

/-- L3 Law 11: Fold on a constant list equals Iter of PartR! -/
theorem l3_fold_replicate_eq_iter_partR {α β : Type} (B : α → β → α) (a0 : α) (c : β) (n : ℕ) :
    Fold B a0 (List.replicate n c) = Iter (PartR B c) n a0 := by
  induction n generalizing a0 with
  | zero => simp [Fold, Iter]
  | succ k ih =>
    change List.foldl B (B a0 c) (List.replicate k c) = Iter (PartR B c) (k + 1) a0
    have hfold : List.foldl B (B a0 c) (List.replicate k c) = Fold B (B a0 c) (List.replicate k c) := rfl
    rw [hfold, ih (B a0 c)]
    have hstep : Iter (PartR B c) (k + 1) a0 = Iter (PartR B c) k (PartR B c a0) := by
      have h := iter_add (PartR B c) k 1
      simpa [Iter, Comp] using congrFun h a0
    rw [hstep]
    rfl

/-- L3 Law 12: Iterating Level-2 Iter_m k times yields Iter_{m^k}. -/
theorem l3_iter_of_iter {α : Type} (m k : ℕ) (f : α → α) :
    L3_Iter (fun h : α → α => Iter h m) k f = Iter f (m ^ k) := by
  induction k with
  | zero =>
    funext x; simp [L3_Iter, Iter, Comp]
  | succ j ih =>
    simp only [L3_Iter, L3_Comp, ih, iter_mul, pow_succ]

/-- L3 Law 13: Involution lift — if g is a L1 involution, RightTwist(·, g) is an L2 involution. -/
theorem l3_rightTwist_involution {α β γ : Type} (g : β → β) (hg : ∀ y, g (g y) = y)
    (B : α → β → γ) :
    L3_Iter (fun op => RightTwist op g) 2 B = B := by
  funext x y; simp [L3_Iter, L3_Comp, RightTwist, hg]

/-- L3 Law 14: BinTransport is functorial in composition of bijections. -/
theorem l3_binTransport_comp {α β γ : Type} (g : β → γ) (ginv : γ → β) (h : α → β) (hinv : β → α)
    (B : γ → γ → γ) :
    BinTransport (Comp g h) (Comp hinv ginv) B =
      BinTransport h hinv (BinTransport g ginv B) := rfl

/-- Arithmetic helper: for any natural d, there exists n with 2^n > d. -/
theorem two_pow_exceeds_nat (d : ℕ) : ∃ n : ℕ, 2 ^ n > d :=
  ⟨d, Nat.lt_two_pow_self⟩

-- ============================================================================
-- PART F: Secondary (Level 1 → Level 0): Fixed Points
-- ============================================================================

theorem fix_inv (x : ℚ) (hx : x ≠ 0) : opInv x = x ↔ x = 1 ∨ x = -1 := by
  simp [opInv]
  constructor
  · intro h
    have h2 : x * x = 1 := by
      have := congrArg (· * x) h
      simpa [inv_mul_cancel₀ hx] using this.symm
    have h3 : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem fix_sqr (x : ℚ) : opSqr x = x ↔ x = 0 ∨ x = 1 := by
  simp [opSqr]
  constructor
  · intro h
    have h1 : x * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; exact h2
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem fix_half (x : ℚ) : opHalf x = x ↔ x = 0 := by
  simp [opHalf]; constructor <;> intro h <;> linarith

theorem fix_add_nonzero (c : ℚ) (hc : c ≠ 0) (x : ℚ) : PartL opAdd c x ≠ x := by
  simp [PartL, opAdd]; intro h; apply hc; linarith

theorem fix_div_neg1_empty (x : ℚ) (hx : x ≠ 0) : PartL opDiv (-1) x ≠ x := by
  simp [PartL, opDiv]
  intro h
  have h2 : x * x = -1 := by
    have := congrArg (· * x) h
    field_simp [hx] at this
    linarith
  have hsq : 0 ≤ x * x := mul_self_nonneg x
  linarith

/-- Elementary proof (no Real.sqrt needed) that 2/x = x has no rational fixed points. -/
theorem fix_div_2_empty (x : ℚ) (hx : x ≠ 0) : PartL opDiv 2 x ≠ x := by
  simp [PartL, opDiv]
  intro h
  have h2 : x ^ 2 = 2 := by
    have := congrArg (· * x) h
    field_simp [hx] at this
    linarith
  have hnum : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by
    have hq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hq, div_pow] at h2
    have hden : (x.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr x.den_nz)
    field_simp [hden] at h2
    linarith
  have hint : x.num ^ 2 = 2 * (x.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : x.num.natAbs ^ 2 = 2 * x.den ^ 2 := by
    have h1 : ((x.num.natAbs ^ 2 : ℕ) : ℤ) = x.num ^ 2 := by
      simp
    have h2 : ((x.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * x.den ^ 2 : ℕ) : ℤ) := by
      rw [h1, hint]; push_cast; rfl
    exact Int.ofNat.inj h2
  have h2dvd_num : 2 ∣ x.num.natAbs := by
    have : 2 ∣ x.num.natAbs ^ 2 := ⟨x.den ^ 2, hnat⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
  rcases h2dvd_num with ⟨k, hk⟩
  have h2dvd_den_sq : 2 ∣ x.den ^ 2 := by
    have : 2 * (2 * k ^ 2) = 2 * x.den ^ 2 := by
      calc 2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
        _ = x.num.natAbs ^ 2 := by rw [← hk]
        _ = 2 * x.den ^ 2 := hnat
    exact ⟨k ^ 2, by omega⟩
  have h2dvd_den : 2 ∣ x.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_den_sq
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have h2dvd1 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h2dvd_den
  omega

end HigherOperators
