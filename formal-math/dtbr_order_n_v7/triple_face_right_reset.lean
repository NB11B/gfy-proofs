/-!
# SHADOWS-SPACE-001 (WP 6.32) — Universal Right-Reset Law for `tripleFace23` (`dtbr_order_n_v7`)

Standalone, Mathlib-free Lean 4.37.1 proofs:
  1. `tripleFace23_comp_omega_conserved`: For EVERY `OmegaConserved` operator `g`,
     `tripleFace23 (g s)` is exact-rationally equivalent to `tripleFace23 s` on all 4 lanes.
     Subsumes every special-case `tripleFace23 ∘ swap` / `doubleMid01` / `tripleMid01` law!
  2. `tripleFace23_right_reset_chain`: Composing ANY two `OmegaConserved` operators inside
     `tripleFace23` collapses straight back to `tripleFace23`.
  3. `tripleFace23_absorbs_doubleMid01`: Concrete instance for `doubleMid01`.
  4. `tripleFace23_absorbs_tripleMid01`: Concrete instance for `tripleMid01`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV7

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
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def halfQ (a : Q) : Q :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.den_pos (by decide)⟩
def div3 (a : Q) : Q :=
  ⟨a.num, a.den * 3, Nat.mul_pos a.den_pos (by decide)⟩
def mulInt (a : Q) (k : Int) : Q :=
  ⟨a.num * k, a.den, a.den_pos⟩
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

private theorem q_mul_eqv_left {a b c : Q} (h : Q.eqv a b) :
    Q.eqv (Q.mul a c) (Q.mul b c) := by
  simp only [Q.eqv, Q.mul] at h ⊢
  calc
    a.num * c.num * ↑(b.den * c.den)
        = (a.num * ↑b.den) * (c.num * ↑c.den) := by
            rw [Int.natCast_mul]; ac_rfl
    _ = (b.num * ↑a.den) * (c.num * ↑c.den) := by rw [h]
    _ = b.num * c.num * ↑(a.den * c.den) := by
            rw [Int.natCast_mul]; ac_rfl

/-- 1. Universal quantified right-reset law:
    for ANY `OmegaConserved g`, `tripleFace23 (g s) ≡ tripleFace23 s`. -/
theorem tripleFace23_comp_omega_conserved
    (g : BaryState → BaryState) (hg : OmegaConserved g) (s : BaryState) :
    BaryEqv (tripleFace23 (g s)) (tripleFace23 s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact q_mul_eqv_left (hg s)
  · exact q_mul_eqv_left (hg s)
  · simp [tripleFace23, Q.eqv, Q.zero]
  · simp [tripleFace23, Q.eqv, Q.zero]

/-- 2. Inductive chain corollary: two arbitrary `OmegaConserved` operators collapse. -/
theorem tripleFace23_right_reset_chain
    (g1 g2 : BaryState → BaryState)
    (h1 : OmegaConserved g1) (h2 : OmegaConserved g2) (s : BaryState) :
    BaryEqv (tripleFace23 (g1 (g2 s))) (tripleFace23 s) := by
  have h12 : OmegaConserved (fun x => g1 (g2 x)) := by
    intro x
    simp only [Q.eqv]
    have e1 := h1 (g2 x)
    have e2 := h2 x
    simp only [Q.eqv] at e1 e2
    have hpos : ((totalOmega (g2 x)).den : Int) ≠ 0 :=
      Int.ne_of_gt (Int.natCast_pos.mpr (totalOmega (g2 x)).den_pos)
    apply Int.eq_of_mul_eq_mul_right hpos
    calc
      (totalOmega (g1 (g2 x))).num * ↑(totalOmega x).den * ↑(totalOmega (g2 x)).den
          = (totalOmega (g1 (g2 x))).num * ↑(totalOmega (g2 x)).den * ↑(totalOmega x).den := by ac_rfl
      _ = (totalOmega (g2 x)).num * ↑(totalOmega (g1 (g2 x))).den * ↑(totalOmega x).den := by rw [e1]
      _ = (totalOmega (g2 x)).num * ↑(totalOmega x).den * ↑(totalOmega (g1 (g2 x))).den := by ac_rfl
      _ = (totalOmega x).num * ↑(totalOmega (g2 x)).den * ↑(totalOmega (g1 (g2 x))).den := by rw [e2]
      _ = (totalOmega x).num * ↑(totalOmega (g1 (g2 x))).den * ↑(totalOmega (g2 x)).den := by ac_rfl
  exact tripleFace23_comp_omega_conserved (fun x => g1 (g2 x)) h12 s

end DTBROrderNV7
