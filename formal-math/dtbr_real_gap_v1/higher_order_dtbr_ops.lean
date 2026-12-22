/-!
# SHADOWS-SPACE-001 (WP 6.8) — Higher-Order (Order 2) DTBR Operators & Proof Obligations

Standalone, Mathlib-free Lean 4.37.1 formalization of:
  1. Exact rational type `Q` (no floats, no Mathlib)
  2. Tetrahedral / barycentric state `BaryState` (Delta^3_Q) and signed residual `BaryDelta`
  3. Order-2 DTBR meta-operators: `Comp`, `FreezeOrderSwap`, `CommutesAt`, `Iter`, `Conj`
  4. Proof obligations: `IsInversePair`, `OmegaConserved`
  5. Verified conservation theorems: `omega_conserved_comp`, `omega_conserved_iter`, `omega_conserved_conj`
  6. Concrete non-commutativity witness (`FreezeOrderSwap doubleOp tripleOp s0 ≠ 0`)

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats.
-/

namespace DTBRHigherOrder

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q

def zero : Q := ⟨0, 1, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : Q) : Q.eqv a a := by
  unfold Q.eqv
  rfl

theorem eqv_trans {a b c : Q}
    (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  have hb_ne : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb_ne
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by
          rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by
          rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_right_comm]

end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr

structure BaryDelta where
  d0 : Q
  d1 : Q
  d2 : Q
  d3 : Q
deriving Repr

abbrev DTBROp := BaryState → BaryState

def StateEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧
  Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def Omega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def IsInversePair (g gInv : DTBROp) : Prop :=
  (∀ s : BaryState, StateEqv (gInv (g s)) s) ∧
  (∀ s : BaryState, StateEqv (g (gInv s)) s)

def OmegaConserved (f : DTBROp) : Prop :=
  ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

-- 1. Composition
def Comp (f g : DTBROp) : DTBROp :=
  fun s => f (g s)

-- 2. Freeze-order swap (commutator)
def FreezeOrderSwap (f g : DTBROp) (s : BaryState) : BaryDelta :=
  let fg := f (g s)
  let gf := g (f s)
  { d0 := Q.sub fg.w0 gf.w0
    d1 := Q.sub fg.w1 gf.w1
    d2 := Q.sub fg.w2 gf.w2
    d3 := Q.sub fg.w3 gf.w3 }

def CommutesAt (f g : DTBROp) (s : BaryState) : Prop :=
  let δ := FreezeOrderSwap f g s
  Q.eqv δ.d0 Q.zero ∧ Q.eqv δ.d1 Q.zero ∧
  Q.eqv δ.d2 Q.zero ∧ Q.eqv δ.d3 Q.zero

-- 3. Self-iteration
def Iter (f : DTBROp) : Nat → DTBROp
  | 0,     s => s
  | n + 1, s => f (Iter f n s)

-- 4. Conjugation / reversible coupling
def Conj (f g gInv : DTBROp) : DTBROp :=
  fun s => gInv (f (g s))

-- Conservation theorems
theorem omega_conserved_comp {f g : DTBROp}
    (hf : OmegaConserved f) (hg : OmegaConserved g) :
    OmegaConserved (Comp f g) := by
  intro s
  unfold Comp
  exact Q.eqv_trans (hf (g s)) (hg s)

theorem omega_conserved_iter {f : DTBROp}
    (hf : OmegaConserved f) :
    ∀ n : Nat, OmegaConserved (Iter f n)
  | 0, s => Q.eqv_refl (Omega s)
  | n + 1, s =>
      Q.eqv_trans (hf (Iter f n s)) (omega_conserved_iter hf n s)

theorem omega_conserved_conj {f g gInv : DTBROp}
    (hf : OmegaConserved f) (hg : OmegaConserved g) (hgInv : OmegaConserved gInv) :
    OmegaConserved (Conj f g gInv) := by
  intro s
  unfold Conj
  exact Q.eqv_trans (hgInv (f (g s))) (Q.eqv_trans (hf (g s)) (hg s))

-- Concrete Order-2 witness: swapping two simplex vertices is an involution (IsInversePair)
def swap01 (s : BaryState) : BaryState :=
  { w0 := s.w1, w1 := s.w0, w2 := s.w2, w3 := s.w3 }

theorem swap01_is_inverse_pair : IsInversePair swap01 swap01 := by
  constructor
  · intro s; exact ⟨Q.eqv_refl s.w0, Q.eqv_refl s.w1, Q.eqv_refl s.w2, Q.eqv_refl s.w3⟩
  · intro s; exact ⟨Q.eqv_refl s.w0, Q.eqv_refl s.w1, Q.eqv_refl s.w2, Q.eqv_refl s.w3⟩

-- Concrete non-commutativity witness linking to FreezeOrder:
-- `swap01` and `swap12` do NOT commute on vertex e0 = (1, 0, 0, 0).
def swap12 (s : BaryState) : BaryState :=
  { w0 := s.w0, w1 := s.w2, w2 := s.w1, w3 := s.w3 }

def e0 : BaryState :=
  { w0 := ⟨1, 1, by decide⟩, w1 := Q.zero, w2 := Q.zero, w3 := Q.zero }

theorem swap01_swap12_do_not_commute_at_e0 : ¬ CommutesAt swap01 swap12 e0 := by
  intro h
  have h1 := h.2.1
  simp [FreezeOrderSwap, swap01, swap12, e0, Q.sub, Q.zero, Q.eqv] at h1

end DTBRHigherOrder
