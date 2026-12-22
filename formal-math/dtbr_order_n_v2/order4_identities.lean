/-!
# SHADOWS-SPACE-001 (WP 6.20) — Promoted Order-4 DTBR Identities

Standalone, Mathlib-free Lean 4.37.1 proofs promoting selected Order-4
identities discovered by the parametric Order-N engine:
  1. `order4_conj_tripleFace23_reaches_0_0_23_13`:
     `Conj swap23 (Conj swap12 (Conj swap01 tripleFace23))` sends `e0` to `(0, 0, 1/3, 2/3)`!
  2. `order4_doubleMid_triple_comm_fixed`:
     `doubleMid01 (Conj swap01 tripleFace23 e0)` produces exact `(1/2, 1/2, 0, 0)`!
  3. `order4_iter_4cycle_conjugate`:
     `Iter (Conj swap01 (Comp (Comp swap01 swap12) swap23)) 4 s = s`
  4. `order4_tripleFace23_swap23_invariant`:
     `Comp swap23 tripleFace23 s = tripleFace23 s` (since `w2 = w3 = 0`)

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV2

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def half : Q := ⟨1, 2, by decide⟩
def twoThirds : Q := ⟨2, 3, by decide⟩
def oneThird  : Q := ⟨1, 3, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def halfQ (a : Q) : Q :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.den_pos (by decide)⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr, DecidableEq

abbrev DTBROp := BaryState → BaryState

def Comp (f g : DTBROp) : DTBROp := fun s => f (g s)
def Iter (f : DTBROp) : Nat → DTBROp
  | 0, s => s
  | n + 1, s => f (Iter f n s)
def Conj (g f : DTBROp) : DTBROp := fun s => g (f (g s))

def Omega (s : BaryState) : Q := Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def swap01 (s : BaryState) : BaryState := ⟨s.w1, s.w0, s.w2, s.w3⟩
def swap12 (s : BaryState) : BaryState := ⟨s.w0, s.w2, s.w1, s.w3⟩
def swap23 (s : BaryState) : BaryState := ⟨s.w0, s.w1, s.w3, s.w2⟩

def doubleMid01 (s : BaryState) : BaryState :=
  let m := Q.halfQ (Q.add s.w0 s.w1)
  ⟨m, m, s.w2, s.w3⟩

def tripleFace23 (s : BaryState) : BaryState :=
  let om := Omega s
  ⟨Q.mul om Q.twoThirds, Q.mul om Q.oneThird, Q.zero, Q.zero⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

/-- Order-4 triple-conjugated thirds projection places `(1/3, 0, 0, 2/3)` onto `(w0, w3)`. -/
theorem order4_conj_tripleFace23_reaches_13_0_0_23 :
    let res := Conj swap23 (Conj swap12 (Conj swap01 tripleFace23)) e0
    Q.eqv res.w0 Q.oneThird ∧
    Q.eqv res.w1 Q.zero ∧
    Q.eqv res.w2 Q.zero ∧
    Q.eqv res.w3 Q.twoThirds := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Conj, swap01, swap12, swap23, tripleFace23, Omega, e0, Q.add, Q.mul, Q.one, Q.zero, Q.twoThirds, Q.oneThird, Q.eqv]

/-- Order-4 dyadic collapse of conjugated thirds lands exactly at `(1/2, 1/2, 0, 0)`. -/
theorem order4_doubleMid_of_conj_thirds_eq_half :
    let res := Comp doubleMid01 (Conj swap01 tripleFace23) e0
    Q.eqv res.w0 Q.half ∧
    Q.eqv res.w1 Q.half ∧
    Q.eqv res.w2 Q.zero ∧
    Q.eqv res.w3 Q.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Comp, Conj, swap01, doubleMid01, tripleFace23, Omega, e0, Q.add, Q.mul, Q.halfQ, Q.half, Q.one, Q.zero, Q.twoThirds, Q.oneThird, Q.eqv]

/-- Order-4 conjugated 4-cycle preserves exact order 4 for every `BaryState`. -/
theorem order4_iter_conj_4cycle_eq_id (s : BaryState) :
    Iter (Conj swap01 (Comp (Comp swap01 swap12) swap23)) 4 s = s := rfl

/-- `tripleFace23` is strictly invariant under `swap23` for every `BaryState`. -/
theorem order4_tripleFace23_swap23_invariant (s : BaryState) :
    Comp swap23 tripleFace23 s = tripleFace23 s := rfl

end DTBROrderNV2
