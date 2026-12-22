/-!
# SHADOWS-SPACE-001 (WP 6.34) — `leakyOp` Falsification of Right-Reset Law (`dtbr_order_n_v8`)

Proves that dropping `OmegaConserved` breaks `tripleFace23 ∘ g = tripleFace23`:
  1. `leakyOp_not_omega_conserved`: `leakyOp` fails total-weight conservation at `e0`.
  2. `tripleFace23_leakyOp_ne_tripleFace23_at_e0`: `tripleFace23 (leakyOp e0) ≢ tripleFace23 e0`
     (`(4/3, 2/3, 0, 0)` vs `(2/3, 1/3, 0, 0)`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV8

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr, DecidableEq

def BaryEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧ Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def totalOmega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def OmegaConserved (g : BaryState → BaryState) : Prop :=
  ∀ s : BaryState, Q.eqv (totalOmega (g s)) (totalOmega s)

def qTwoThirds : Q := ⟨2, 3, by decide⟩
def qOneThird  : Q := ⟨1, 3, by decide⟩

def tripleFace23 (s : BaryState) : BaryState :=
  let om := totalOmega s
  ⟨Q.mul om qTwoThirds, Q.mul om qOneThird, Q.zero, Q.zero⟩

/-- Deliberately non-`OmegaConserved` operator adding `1` to `w0`. -/
def leakyOp (s : BaryState) : BaryState :=
  ⟨Q.add s.w0 Q.one, s.w1, s.w2, s.w3⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

/-- 1. `leakyOp` violates `OmegaConserved` at `e0` (`Ω = 2` vs `Ω = 1`). -/
theorem leakyOp_not_omega_conserved : ¬ OmegaConserved leakyOp := by
  intro h
  have h0 := h e0
  simp [totalOmega, leakyOp, e0, Q.eqv, Q.add, Q.one, Q.zero] at h0

/-- 2. Dropping `OmegaConserved` genuinely breaks right-reset:
    `tripleFace23 (leakyOp e0) ≢ tripleFace23 e0` (`4/3` vs `2/3` on `w0`). -/
theorem tripleFace23_leakyOp_ne_tripleFace23_at_e0 :
    ¬ BaryEqv (tripleFace23 (leakyOp e0)) (tripleFace23 e0) := by
  intro h
  have h0 := h.1
  simp [tripleFace23, totalOmega, leakyOp, e0, qTwoThirds, Q.eqv, Q.mul, Q.add, Q.one, Q.zero] at h0

end DTBROrderNV8
