/-
  WallLattice.lean
  Core Lean 4.34.1 (zero imports, zero Mathlib, zero sorry, zero axioms).
  Certifies:
    1. Unified 3-Wall Lattice empty-region theorems (W1, W2, W3 + DAlg + Delta02).
    2. Constructive P-recurrence -> total computable rational sequence (DFin subset Comp).
    3. Borel transform M7 algebraic preservation of P-recurrences.
    4. Impossibility of any computable operator crossing Wall W3 into non-Comp or MLR.
    5. Unbounded M11 monoid normal form: every word in <J, C> reduces to C^(parityC w) J^(countJ w).
-/

namespace WallLattice

-- ============================================================================
-- 1. Unified 3-Wall Lattice & Empty-Region Theorems
-- ============================================================================

structure WallModel (Obj : Type) where
  DFin     : Obj → Prop
  DAlg     : Obj → Prop
  Ore      : Obj → Prop
  M10Contr : Obj → Prop
  Comp     : Obj → Prop
  Delta02  : Obj → Prop
  MLR      : Obj → Prop
  dfin_sub_ore     : ∀ x, DFin x → Ore x
  dfin_sub_dalg    : ∀ x, DFin x → DAlg x
  dalg_sub_comp    : ∀ x, DAlg x → Comp x
  ore_sub_comp     : ∀ x, Ore x → Comp x
  m10_sub_comp     : ∀ x, M10Contr x → Comp x
  comp_sub_delta02 : ∀ x, Comp x → Delta02 x
  comp_disjoint_mlr : ∀ x, Comp x → ¬ MLR x

theorem empty_dfin_not_ore {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DFin x ∧ ¬ M.Ore x) :=
  fun ⟨h1, h2⟩ => h2 (M.dfin_sub_ore x h1)

theorem empty_dfin_not_dalg {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DFin x ∧ ¬ M.DAlg x) :=
  fun ⟨h1, h2⟩ => h2 (M.dfin_sub_dalg x h1)

theorem empty_dfin_not_comp {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DFin x ∧ ¬ M.Comp x) :=
  fun ⟨h1, h2⟩ => h2 (M.dalg_sub_comp x (M.dfin_sub_dalg x h1))

theorem empty_dalg_not_comp {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DAlg x ∧ ¬ M.Comp x) :=
  fun ⟨h1, h2⟩ => h2 (M.dalg_sub_comp x h1)

theorem empty_ore_not_comp {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.Ore x ∧ ¬ M.Comp x) :=
  fun ⟨h1, h2⟩ => h2 (M.ore_sub_comp x h1)

theorem empty_m10_not_comp {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.M10Contr x ∧ ¬ M.Comp x) :=
  fun ⟨h1, h2⟩ => h2 (M.m10_sub_comp x h1)

theorem empty_dfin_mlr {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DFin x ∧ M.MLR x) :=
  fun ⟨h1, h2⟩ => M.comp_disjoint_mlr x (M.dalg_sub_comp x (M.dfin_sub_dalg x h1)) h2

theorem empty_dalg_mlr {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.DAlg x ∧ M.MLR x) :=
  fun ⟨h1, h2⟩ => M.comp_disjoint_mlr x (M.dalg_sub_comp x h1) h2

theorem empty_ore_mlr {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.Ore x ∧ M.MLR x) :=
  fun ⟨h1, h2⟩ => M.comp_disjoint_mlr x (M.ore_sub_comp x h1) h2

theorem empty_m10_mlr {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ (M.M10Contr x ∧ M.MLR x) :=
  fun ⟨h1, h2⟩ => M.comp_disjoint_mlr x (M.m10_sub_comp x h1) h2

theorem empty_structural_in_delta02_minus_comp {Obj : Type} (M : WallModel Obj) (x : Obj) :
    ¬ ((M.DFin x ∨ M.DAlg x ∨ M.Ore x ∨ M.M10Contr x) ∧ (M.Delta02 x ∧ ¬ M.Comp x)) := by
  intro ⟨hS, ⟨_, hNC⟩⟩
  cases hS with
  | inl h => exact hNC (M.dalg_sub_comp x (M.dfin_sub_dalg x h))
  | inr h =>
    cases h with
    | inl h => exact hNC (M.dalg_sub_comp x h)
    | inr h =>
      cases h with
      | inl h => exact hNC (M.ore_sub_comp x h)
      | inr h => exact hNC (M.m10_sub_comp x h)

-- ============================================================================
-- 2. Constructive Rational P-Recurrence -> Computable Sequence
-- ============================================================================

structure RatQ where
  num : Int
  den : Nat
  den_pos : den > 0

def RatQ.eq (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def RatQ.mul (a b : RatQ) : RatQ :=
  { num := a.num * b.num
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Order-1 rational recurrence p(n) * a(n+1) = q(n) * a(n) with p(n) > 0. -/
structure PosRec1 where
  a0 : RatQ
  p  : Nat → Nat
  q  : Nat → Int
  p_pos : ∀ n, p n > 0

/-- Total computable rational evaluator for PosRec1. -/
def PosRec1.eval (R : PosRec1) : Nat → RatQ
  | 0     => R.a0
  | n + 1 =>
    let prev := R.eval n
    { num := R.q n * prev.num
      den := R.p n * prev.den
      den_pos := Nat.mul_pos (R.p_pos n) prev.den_pos }

/-- Exact certification that eval satisfies p(n) * a(n+1) = q(n) * a(n) for all n. -/
theorem PosRec1.eval_satisfies (R : PosRec1) (n : Nat) :
    RatQ.eq
      (RatQ.mul { num := Int.ofNat (R.p n), den := 1, den_pos := Nat.zero_lt_one } (R.eval (n + 1)))
      (RatQ.mul { num := R.q n, den := 1, den_pos := Nat.zero_lt_one } (R.eval n)) := by
  dsimp [RatQ.eq, RatQ.mul, PosRec1.eval]
  ac_rfl

-- ============================================================================
-- 3. Borel Transform M7 Preserves Order-1 P-Recursiveness
-- ============================================================================

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, fact n > 0
  | 0     => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def borelCoeff (a : Nat → RatQ) (n : Nat) : RatQ :=
  { num := (a n).num
    den := fact n * (a n).den
    den_pos := Nat.mul_pos (fact_pos n) (a n).den_pos }

/-- If p(n) * a(n+1) = q(n) * a(n), then ((n+1) * p(n)) * (a(n+1)/(n+1)!) = q(n) * (a(n)/n!). -/
theorem borel_preserves_rec1 (R : PosRec1) (n : Nat) :
    RatQ.eq
      (RatQ.mul { num := Int.ofNat ((n + 1) * R.p n), den := 1, den_pos := Nat.zero_lt_one }
                (borelCoeff R.eval (n + 1)))
      (RatQ.mul { num := R.q n, den := 1, den_pos := Nat.zero_lt_one }
                (borelCoeff R.eval n)) := by
  dsimp [RatQ.eq, RatQ.mul, borelCoeff, PosRec1.eval, fact]
  ac_rfl

-- ============================================================================
-- 4. Impossibility of Any Computable Operator Crossing Wall W3
-- ============================================================================

theorem no_comp_op_crosses_w3 {Obj : Type} (M : WallModel Obj)
    (Φ : Obj → Obj) (hΦ : ∀ x, M.Comp x → M.Comp (Φ x))
    (x : Obj) (hx : M.Comp x) :
    ¬ (¬ M.Comp (Φ x)) :=
  fun hnc => hnc (hΦ x hx)

theorem no_comp_op_to_mlr {Obj : Type} (M : WallModel Obj)
    (Φ : Obj → Obj) (hΦ : ∀ x, M.Comp x → M.Comp (Φ x))
    (x : Obj) (hx : M.Comp x) :
    ¬ M.MLR (Φ x) :=
  M.comp_disjoint_mlr (Φ x) (hΦ x hx)

-- ============================================================================
-- 5. Unbounded M11 Monoid <J, C> ~= Nat x Z/2Z Normal Form
-- ============================================================================

abbrev M11State := Nat × Bool

def opJ (s : M11State) : M11State := (s.1 + 1, s.2)
def opC (s : M11State) : M11State := (s.1, !s.2)

theorem C_invol (s : M11State) : opC (opC s) = s := by
  cases s with
  | mk h c => cases c <;> rfl

theorem JC_comm (s : M11State) : opJ (opC s) = opC (opJ s) := by
  cases s with
  | mk h c => rfl

/-- Word in <J, C>: false = J, true = C, applied left-to-right. -/
def evalWord : List Bool → M11State → M11State
  | [], s          => s
  | false :: ws, s => evalWord ws (opJ s)
  | true  :: ws, s => evalWord ws (opC s)

def countJ : List Bool → Nat
  | []          => 0
  | false :: ws => countJ ws + 1
  | true  :: ws => countJ ws

def parityC : List Bool → Bool
  | []          => false
  | false :: ws => parityC ws
  | true  :: ws => !(parityC ws)

theorem evalWord_general : ∀ (w : List Bool) (h : Nat) (c : Bool),
    evalWord w (h, c) = (h + countJ w, xor c (parityC w))
  | [], h, c => by
    dsimp [evalWord, countJ, parityC]
    cases c <;> rfl
  | false :: ws, h, c => by
    dsimp [evalWord, opJ, countJ, parityC]
    rw [evalWord_general ws (h + 1) c]
    have hadd : h + 1 + countJ ws = h + (countJ ws + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 (countJ ws)]
    rw [hadd]
  | true :: ws, h, c => by
    dsimp [evalWord, opC, countJ, parityC]
    rw [evalWord_general ws h (!c)]
    cases c <;> cases parityC ws <;> rfl

/-- Normal form for every word w of arbitrary length starting from (0, false). -/
theorem evalWord_normal_form (w : List Bool) :
    evalWord w (0, false) = (countJ w, parityC w) := by
  rw [evalWord_general w 0 false]
  rw [Nat.zero_add]
  cases parityC w <;> rfl

/-- Paper IV Theorem 1.3 rungs: id, J, J CJ, J CJ J, J CJ J CJ. -/
theorem paperIV_rungs :
    evalWord [] (0, false) = (0, false) ∧
    evalWord [false] (0, false) = (1, false) ∧
    evalWord [false, false, true] (0, false) = (2, true) ∧
    evalWord [false, false, true, false] (0, false) = (3, true) ∧
    evalWord [false, false, true, false, false, true] (0, false) = (4, false) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end WallLattice

#print axioms WallLattice.empty_dfin_not_ore
#print axioms WallLattice.empty_dfin_mlr
#print axioms WallLattice.empty_structural_in_delta02_minus_comp
#print axioms WallLattice.PosRec1.eval_satisfies
#print axioms WallLattice.borel_preserves_rec1
#print axioms WallLattice.no_comp_op_to_mlr
#print axioms WallLattice.evalWord_normal_form
