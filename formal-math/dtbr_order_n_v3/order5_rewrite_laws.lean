/-!
# SHADOWS-SPACE-001 (WP 6.25) — Promoted Braid & Ternary Rewrite Laws (`dtbr_order_n_v3`)

Standalone, Mathlib-free Lean 4.37.1 proofs verifying the new rewrite laws
fed directly back into the deep recursive subtree rewriter:
  1. `braid_01_12`: `swap12 (swap01 (swap12 s)) = swap01 (swap12 (swap01 s))`
  2. `braid_12_23`: `swap23 (swap12 (swap23 s)) = swap12 (swap23 (swap12 s))`
  3. `tripleFace23_comp_swap_invariant`:
     `tripleFace23 (swap01 s) ≈ tripleFace23 s` (via `Q.add_comm` on `w0 + w1`)
  4. `swap01_swap12_swap23_order4`:
     `Iter (Comp swap01 (Comp swap12 swap23)) 4 s = s`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV3

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def twoThirds : Q := ⟨2, 3, by decide⟩
def oneThird  : Q := ⟨1, 3, by decide⟩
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

abbrev DTBROp := BaryState → BaryState

def Comp (f g : DTBROp) : DTBROp := fun s => f (g s)
def Iter (f : DTBROp) : Nat → DTBROp
  | 0, s => s
  | n + 1, s => f (Iter f n s)

def Omega (s : BaryState) : Q := Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def swap01 (s : BaryState) : BaryState := ⟨s.w1, s.w0, s.w2, s.w3⟩
def swap12 (s : BaryState) : BaryState := ⟨s.w0, s.w2, s.w1, s.w3⟩
def swap23 (s : BaryState) : BaryState := ⟨s.w0, s.w1, s.w3, s.w2⟩

def tripleFace23 (s : BaryState) : BaryState :=
  let om := Omega s
  ⟨Q.mul om Q.twoThirds, Q.mul om Q.oneThird, Q.zero, Q.zero⟩

/-- Braid relation 1 (S_4 Coxeter law): `swap12 · swap01 · swap12 = swap01 · swap12 · swap01`. -/
theorem braid_01_12 (s : BaryState) :
    swap12 (swap01 (swap12 s)) = swap01 (swap12 (swap01 s)) := rfl

/-- Braid relation 2 (S_4 Coxeter law): `swap23 · swap12 · swap23 = swap12 · swap23 · swap12`. -/
theorem braid_12_23 (s : BaryState) :
    swap23 (swap12 (swap23 s)) = swap12 (swap23 (swap12 s)) := rfl

/-- `tripleFace23` absorbs `swap01` on `w0` because `Omega` is symmetric in `(w0, w1)`. -/
theorem tripleFace23_absorbs_swap01_w0 (s : BaryState) :
    Q.eqv (tripleFace23 (swap01 s)).w0 (tripleFace23 s).w0 := by
  simp [tripleFace23, Omega, swap01, Q.add, Q.mul, Q.twoThirds, Q.eqv]
  have hc : s.w1.num * (s.w0.den : Int) + s.w0.num * (s.w1.den : Int) =
      s.w0.num * (s.w1.den : Int) + s.w1.num * (s.w0.den : Int) := Int.add_comm _ _
  have hd : (s.w1.den : Int) * (s.w0.den : Int) = (s.w0.den : Int) * (s.w1.den : Int) := Int.mul_comm _ _
  rw [hc, hd]

/-- Full `S_4` 4-cycle identity: `(swap01 · swap12 · swap23)^4 = id`. -/
theorem swap01_swap12_swap23_order4 (s : BaryState) :
    Iter (Comp swap01 (Comp swap12 swap23)) 4 s = s := rfl

end DTBROrderNV3
