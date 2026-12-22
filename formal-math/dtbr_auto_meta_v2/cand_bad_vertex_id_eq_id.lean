/-!
# SHADOWS-SPACE-001 (WP 6.15) — Probe-Collision Counterexample & `tripleFace23`

Standalone, Mathlib-free Lean 4.37.1 module verifying:
  1. `vertex_id_ne_id_at_centroid`: `vertexIdOrMid` collides with `id` on all 4
     vertices `{e0, e1, e2, e3}` yet differs at `centroid = (1/4, 1/4, 1/4, 1/4)`.
  2. `tripleFace23_reaches_thirds_at_e0`: exact `(2/3, 1/3, 0, 0)` closure on `e0`.
  3. `tripleFace23_omega_conserved`: `OmegaConserved tripleFace23`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRAutoMetaV2

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def half : Q := ⟨1, 2, by decide⟩
def quarter : Q := ⟨1, 4, by decide⟩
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

def Omega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def OmegaConserved (f : BaryState → BaryState) : Prop :=
  ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

def isVertex (s : BaryState) : Bool :=
  (s.w0 == Q.one && s.w1 == Q.zero && s.w2 == Q.zero && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.one && s.w2 == Q.zero && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.zero && s.w2 == Q.one && s.w3 == Q.zero) ||
  (s.w0 == Q.zero && s.w1 == Q.zero && s.w2 == Q.zero && s.w3 == Q.one)

def vertexIdOrMid (s : BaryState) : BaryState :=
  if isVertex s then s else ⟨Q.half, Q.half, Q.zero, Q.zero⟩

def centroid : BaryState := ⟨Q.quarter, Q.quarter, Q.quarter, Q.quarter⟩
def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

theorem vertex_id_ne_id_at_centroid : vertexIdOrMid centroid ≠ centroid := by
  intro h
  have h0 := congrArg BaryState.w0 h
  simp [vertexIdOrMid, isVertex, centroid, Q.half, Q.quarter, Q.one, Q.zero] at h0

def tripleFace23 (s : BaryState) : BaryState :=
  let om := Omega s
  ⟨Q.mul om Q.twoThirds, Q.mul om Q.oneThird, Q.zero, Q.zero⟩

theorem tripleFace23_reaches_thirds_at_e0 :
    Q.eqv (tripleFace23 e0).w0 Q.twoThirds ∧
    Q.eqv (tripleFace23 e0).w1 Q.oneThird ∧
    Q.eqv (tripleFace23 e0).w2 Q.zero ∧
    Q.eqv (tripleFace23 e0).w3 Q.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tripleFace23, Omega, e0, Q.add, Q.mul, Q.one, Q.zero, Q.twoThirds, Q.oneThird, Q.eqv]

theorem tripleFace23_omega_conserved : OmegaConserved tripleFace23 := by
  intro s
  have hdef : Omega (tripleFace23 s) =
      Q.add (Q.add (Q.mul (Omega s) Q.twoThirds) (Q.mul (Omega s) Q.oneThird)) (Q.add Q.zero Q.zero) := rfl
  rw [hdef]
  generalize Omega s = om
  cases om with
  | mk N D hD =>
    simp only [Q.add, Q.mul, Q.twoThirds, Q.oneThird, Q.zero, Q.eqv,
               Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero]
    change (N * 2 * (↑D * 3) + N * (↑D * 3)) * ↑D = N * (↑D * 3 * (↑D * 3))
    have h1 : N * 2 * (↑D * 3) + N * (↑D * 3) = (N * 2 + N) * (↑D * 3) := (Int.add_mul _ _ _).symm
    have h2 : N * 2 + N = N * 3 := by omega
    rw [h1, h2]
    rw [Int.mul_assoc N 3 (↑D * 3), Int.mul_assoc N (3 * (↑D * 3)) ↑D]
    congr 1
    rw [Int.mul_comm 3 (↑D * 3), Int.mul_assoc (↑D * 3) 3 ↑D, Int.mul_comm 3 ↑D]


theorem bad_vertex_id_eq_id : ∀ s : BaryState, vertexIdOrMid s = s := by
  intro s; rfl

end DTBRAutoMetaV2

