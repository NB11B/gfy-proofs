/-!
# SHADOWS-SPACE-001 (WP 6.28) — Universal `OmegaConserved`, Absorption & Non-Commutation for `tripleMid01` (`dtbr_order_n_v5`)

Standalone, Mathlib-free Lean 4.37.1 proofs:
  1. `tripleMid01_omega_conserved`: `tripleMid01` preserves total weight `Ω = w0 + w1 + w2 + w3`
     universally over all `BaryState`.
  2. `tripleMid01_doubleMid01_absorb_commute`: on the *same* coordinate pair `(w0, w1)`,
     `tripleMid01 ∘ doubleMid01` and `doubleMid01 ∘ tripleMid01` both collapse to `doubleMid01`
     (exact `Q.eqv` on all four coordinates).
  3. `tripleMid01_swap12_do_not_commute_at_e1`: on *overlapping* pairs, `tripleMid01` and `swap12`
     genuinely do NOT commute at `e1` (`(0,0,1,0)` vs `(1/3,0,2/3,0)`).
  4. `double_after_swap12_after_triple_mixed_denom_6`: composing `doubleMid01 ∘ swap12 ∘ tripleMid01`
     on `e1` produces an exact mixed `2^1 * 3^1 = 6` coordinate `(1/6, 1/6, 2/3, 0)`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV5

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

def doubleMid01 (s : BaryState) : BaryState :=
  let m := Q.halfQ (Q.add s.w0 s.w1)
  ⟨m, m, s.w2, s.w3⟩

def tripleMid01 (s : BaryState) : BaryState :=
  let n0 := Q.div3 (Q.add (Q.mulInt s.w0 2) s.w1)
  let n1 := Q.div3 (Q.add s.w0 (Q.mulInt s.w1 2))
  ⟨n0, n1, s.w2, s.w3⟩

def swap12 (s : BaryState) : BaryState :=
  ⟨s.w0, s.w2, s.w1, s.w3⟩

def OmegaConserved (f : BaryState → BaryState) : Prop :=
  ∀ s : BaryState,
    Q.eqv (Q.add (f s).w0 (f s).w1) (Q.add s.w0 s.w1) ∧
    Q.eqv (f s).w2 s.w2 ∧
    Q.eqv (f s).w3 s.w3

def e1 : BaryState := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩

private theorem ring_sum_triple (a b p q : Int) :
    ((a * 2 * q + b * p) * (p * q * 3) + (a * q + b * 2 * p) * (p * q * 3)) * (p * q) =
    (a * q + b * p) * (p * q * 3 * (p * q * 3)) := by
  have h1 : (a * 2 * q + b * p) + (a * q + b * 2 * p) = 3 * (a * q + b * p) := by
    rw [Int.mul_right_comm a 2 q, Int.mul_right_comm b 2 p]
    omega
  rw [← Int.add_mul, h1]
  ac_rfl

private theorem ring_td_absorb (a b p q : Int) :
    ((a * q + b * p) * 2 * (p * q * 2) + (a * q + b * p) * (p * q * 2)) * (p * q * 2) =
    (a * q + b * p) * (p * q * 2 * (p * q * 2) * 3) := by
  have h1 : (a * q + b * p) * 2 + (a * q + b * p) = (a * q + b * p) * 3 := by omega
  rw [← Int.add_mul, h1]
  ac_rfl

private theorem ring_td_absorb2 (a b p q : Int) :
    ((a * q + b * p) * (p * q * 2) + (a * q + b * p) * 2 * (p * q * 2)) * (p * q * 2) =
    (a * q + b * p) * (p * q * 2 * (p * q * 2) * 3) := by
  have h1 : (a * q + b * p) + (a * q + b * p) * 2 = (a * q + b * p) * 3 := by omega
  rw [← Int.add_mul, h1]
  ac_rfl

private theorem ring_dt_absorb (a b p q : Int) :
    ((a * 2 * q + b * p) * (p * q * 3) + (a * q + b * 2 * p) * (p * q * 3)) * (p * q * 2) =
    (a * q + b * p) * (p * q * 3 * (p * q * 3) * 2) := by
  have h1 : (a * 2 * q + b * p) + (a * q + b * 2 * p) = 3 * (a * q + b * p) := by
    rw [Int.mul_right_comm a 2 q, Int.mul_right_comm b 2 p]
    omega
  rw [← Int.add_mul, h1]
  ac_rfl

/-- 1. Universal `OmegaConserved` for `tripleMid01` over all `BaryState`. -/
theorem tripleMid01_omega_conserved : OmegaConserved tripleMid01 := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp [tripleMid01, Q.eqv, Q.add, Q.div3, Q.mulInt]
    exact ring_sum_triple s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [tripleMid01, Q.eqv]
  · simp [tripleMid01, Q.eqv]

/-- 2. On the same pair `(w0, w1)`, `tripleMid01` and `doubleMid01` commute
    and both collapse to `doubleMid01` (exact `Q.eqv` on all 4 coordinates). -/
theorem tripleMid01_doubleMid01_absorb_commute (s : BaryState) :
    BaryEqv (tripleMid01 (doubleMid01 s)) (doubleMid01 s) ∧
    BaryEqv (doubleMid01 (tripleMid01 s)) (doubleMid01 s) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [tripleMid01, doubleMid01, Q.eqv, Q.add, Q.halfQ, Q.div3, Q.mulInt]
    exact ring_td_absorb s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [tripleMid01, doubleMid01, Q.eqv, Q.add, Q.halfQ, Q.div3, Q.mulInt]
    exact ring_td_absorb2 s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [tripleMid01, doubleMid01, Q.eqv]
  · simp [tripleMid01, doubleMid01, Q.eqv]
  · simp [tripleMid01, doubleMid01, Q.eqv, Q.add, Q.halfQ, Q.div3, Q.mulInt]
    exact ring_dt_absorb s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [tripleMid01, doubleMid01, Q.eqv, Q.add, Q.halfQ, Q.div3, Q.mulInt]
    exact ring_dt_absorb s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [tripleMid01, doubleMid01, Q.eqv]
  · simp [tripleMid01, doubleMid01, Q.eqv]

/-- 3. On overlapping pairs, `tripleMid01` and `swap12` do NOT commute at `e1`. -/
theorem tripleMid01_swap12_do_not_commute_at_e1 :
    ¬ BaryEqv (tripleMid01 (swap12 e1)) (swap12 (tripleMid01 e1)) := by
  intro h
  have h0 : Q.eqv (tripleMid01 (swap12 e1)).w0 (swap12 (tripleMid01 e1)).w0 := h.1
  simp [tripleMid01, swap12, e1, Q.eqv, Q.add, Q.div3, Q.mulInt, Q.one, Q.zero] at h0

/-- 4. Mixed `2^1 * 3^1 = 6` denominator witness:
    `(doubleMid01 ∘ swap12 ∘ tripleMid01)(e1) = (1/6, 1/6, 2/3, 0)`. -/
theorem double_after_swap12_after_triple_mixed_denom_6 :
    BaryEqv (doubleMid01 (swap12 (tripleMid01 e1)))
      ⟨⟨1, 6, by decide⟩, ⟨1, 6, by decide⟩, ⟨2, 3, by decide⟩, Q.zero⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [doubleMid01, swap12, tripleMid01, e1, Q.eqv, Q.add, Q.halfQ, Q.div3, Q.mulInt, Q.one, Q.zero]

end DTBROrderNV5
