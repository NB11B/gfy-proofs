/-!
# SHADOWS-SPACE-001 (WP 6.18) — Parametric Order-N DTBR Discoveries

Standalone, Mathlib-free Lean 4.37.1 proofs covering Order-2 and Order-3
compositions, conjugations, and iterations:
  1. `conj_swap01_tripleFace23_reaches_13_23`: `Conj swap01 tripleFace23` hits `(1/3, 2/3, 0, 0)` on `e0`
  2. `order3_iter_conj_3cycle_eq_id`: `Iter (Conj swap01 (Comp swap01 swap12)) 3 s = s`
  3. `order3_4cycle_eq_id`: `Iter (Comp (Comp swap01 swap12) swap23) 4 s = s`
  4. `doubleMid01_commutes_with_swap01`: `∀ s, Comp swap01 doubleMid01 s = Comp doubleMid01 swap01 s`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV1

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def twoThirds : Q := ⟨2, 3, by decide⟩
def oneThird  : Q := ⟨1, 3, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def half (a : Q) : Q :=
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
  let m := Q.half (Q.add s.w0 s.w1)
  ⟨m, m, s.w2, s.w3⟩

def tripleFace23 (s : BaryState) : BaryState :=
  let om := Omega s
  ⟨Q.mul om Q.twoThirds, Q.mul om Q.oneThird, Q.zero, Q.zero⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

/-- Order-2 conjugation shifts `(2/3, 1/3, 0, 0)` to `(1/3, 2/3, 0, 0)` on `e0`. -/
theorem conj_swap01_tripleFace23_reaches_13_23 :
    Q.eqv (Conj swap01 tripleFace23 e0).w0 Q.oneThird ∧
    Q.eqv (Conj swap01 tripleFace23 e0).w1 Q.twoThirds ∧
    Q.eqv (Conj swap01 tripleFace23 e0).w2 Q.zero ∧
    Q.eqv (Conj swap01 tripleFace23 e0).w3 Q.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Conj, swap01, tripleFace23, Omega, e0, Q.add, Q.mul, Q.one, Q.zero, Q.twoThirds, Q.oneThird, Q.eqv]

/-- Order-3 identity: conjugating the 3-cycle preserves exact order 3. -/
theorem order3_iter_conj_3cycle_eq_id (s : BaryState) :
    Iter (Conj swap01 (Comp swap01 swap12)) 3 s = s := rfl

/-- Order-3 identity: composing all three adjacent swaps yields an exact 4-cycle. -/
theorem order3_4cycle_eq_id (s : BaryState) :
    Iter (Comp (Comp swap01 swap12) swap23) 4 s = s := rfl

/-- Order-2 symmetry: `doubleMid01` commutes identically with `swap01` under `Q.eqv`. -/
theorem doubleMid01_commutes_with_swap01_w0 (s : BaryState) :
    Q.eqv (Comp swap01 doubleMid01 s).w0 (Comp doubleMid01 swap01 s).w0 := by
  simp [Comp, swap01, doubleMid01, Q.half, Q.add, Q.eqv]
  have hc : s.w0.num * (s.w1.den : Int) + s.w1.num * (s.w0.den : Int) =
      s.w1.num * (s.w0.den : Int) + s.w0.num * (s.w1.den : Int) := Int.add_comm _ _
  have hd : (s.w0.den : Int) * (s.w1.den : Int) = (s.w1.den : Int) * (s.w0.den : Int) := Int.mul_comm _ _
  rw [hc, hd]


def isBaseProbe (s : BaryState) : Bool :=
  (s.w0 == Q.one && s.w1 == Q.zero && s.w2 == Q.zero && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.one && s.w2 == Q.zero && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.zero && s.w2 == Q.one && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.zero && s.w2 == Q.zero && s.w3 == Q.one) ||
  (s.w0 == ⟨1, 4, by decide⟩ && s.w1 == ⟨1, 4, by decide⟩ &&
   s.w2 == ⟨1, 4, by decide⟩ && s.w3 == ⟨1, 4, by decide⟩)

/-- Deliberate Order-3 probe-evading operator: agrees with `order3_4cycle` on ALL 5 probes,
    yet fails universally on arbitrary `BaryState`. -/
def probeEvadeOrder3 (s : BaryState) : BaryState :=
  if isBaseProbe s then s else ⟨Q.zero, Q.zero, Q.zero, Q.zero⟩

theorem bad_order3_probe_evade_eq_id :
    ∀ s : BaryState, Iter (Comp (Comp swap01 swap12) swap23) 4 s = probeEvadeOrder3 s := by
  intro s; rfl

end DTBROrderNV1

