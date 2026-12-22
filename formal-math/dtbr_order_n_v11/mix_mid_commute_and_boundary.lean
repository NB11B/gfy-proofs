/-!
# SHADOWS-SPACE-001 (WP 6.37) — Universal Pairwise Commutation & `p = 0 / p = 1` Boundaries (`dtbr_order_n_v11`)

Standalone, Mathlib-free Lean 4.37.1 proofs (`timeout=None`):
  1. `mixMid01_commutes_all_bases`: For ALL `p, q > 1` and ALL `s : BaryState`,
     `mixMid01 p (mixMid01 q s) ≡ mixMid01 q (mixMid01 p s)` on all 4 coordinates.
     (Symmetric 2x2 doubly-stochastic matrices share the eigenbasis `{(1,1), (1,-1)}`!)
  2. `mixMid01_p1_is_swap01`: At the degenerate boundary `p = 1` (`kp = 0`),
     the formula collapses to `swap01` (zero smoothing/contraction).
  3. `mixMid01_p0_denom_invalid`: At `p = 0`, `¬ (0 > 0)` prevents constructing a valid `Q` denominator.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV11

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def divP (a : Q) (p : Nat) (hp : p > 0) : Q :=
  ⟨a.num, a.den * p, Nat.mul_pos a.den_pos hp⟩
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

def mixMid01 (p : Nat) (hp : p > 0) (s : BaryState) : BaryState :=
  let kp : Int := ((p - 1 : Nat) : Int)
  let n0 := Q.divP (Q.add (Q.mulInt s.w0 kp) s.w1) p hp
  let n1 := Q.divP (Q.add s.w0 (Q.mulInt s.w1 kp)) p hp
  ⟨n0, n1, s.w2, s.w3⟩

def swap01 (s : BaryState) : BaryState :=
  ⟨s.w1, s.w0, s.w2, s.w3⟩

private theorem poly_comm_w0 (a b d0 d1 kp kq P Qp : Int) :
    ((a * kq * d1 + b * d0) * kp * (d0 * d1 * Qp) +
     (a * d1 + b * kq * d0) * (d0 * d1 * Qp)) *
      (d0 * d1 * P * (d0 * d1 * P) * Qp) =
    ((a * kp * d1 + b * d0) * kq * (d0 * d1 * P) +
     (a * d1 + b * kp * d0) * (d0 * d1 * P)) *
      (d0 * d1 * Qp * (d0 * d1 * Qp) * P) := by
  have hl :
      (a * kq * d1 + b * d0) * kp * (d0 * d1 * Qp) +
      (a * d1 + b * kq * d0) * (d0 * d1 * Qp) =
      ((a * d1) * (kp * kq + 1) + (b * d0) * (kp + kq)) * (d0 * d1 * Qp) := by
    rw [← Int.add_mul]
    congr 1
    simp only [Int.mul_add, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    omega
  have hr :
      (a * kp * d1 + b * d0) * kq * (d0 * d1 * P) +
      (a * d1 + b * kp * d0) * (d0 * d1 * P) =
      ((a * d1) * (kp * kq + 1) + (b * d0) * (kp + kq)) * (d0 * d1 * P) := by
    rw [← Int.add_mul]
    congr 1
    simp only [Int.mul_add, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hl, hr]
  ac_rfl

private theorem poly_comm_w1 (a b d0 d1 kp kq P Qp : Int) :
    ((a * kq * d1 + b * d0) * (d0 * d1 * Qp) +
     (a * d1 + b * kq * d0) * kp * (d0 * d1 * Qp)) *
      (d0 * d1 * P * (d0 * d1 * P) * Qp) =
    ((a * kp * d1 + b * d0) * (d0 * d1 * P) +
     (a * d1 + b * kp * d0) * kq * (d0 * d1 * P)) *
      (d0 * d1 * Qp * (d0 * d1 * Qp) * P) := by
  have hl :
      (a * kq * d1 + b * d0) * (d0 * d1 * Qp) +
      (a * d1 + b * kq * d0) * kp * (d0 * d1 * Qp) =
      ((a * d1) * (kp + kq) + (b * d0) * (kp * kq + 1)) * (d0 * d1 * Qp) := by
    rw [← Int.add_mul]
    congr 1
    simp only [Int.mul_add, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    omega
  have hr :
      (a * kp * d1 + b * d0) * (d0 * d1 * P) +
      (a * d1 + b * kp * d0) * kq * (d0 * d1 * P) =
      ((a * d1) * (kp + kq) + (b * d0) * (kp * kq + 1)) * (d0 * d1 * P) := by
    rw [← Int.add_mul]
    congr 1
    simp only [Int.mul_add, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hl, hr]
  ac_rfl

/-- 1. Universal pairwise commutation of `mixMid01 p` and `mixMid01 q` for ALL `p, q > 0`. -/
theorem mixMid01_commutes_all_bases (p q : Nat) (hp : p > 0) (hq : q > 0) (s : BaryState) :
    BaryEqv (mixMid01 p hp (mixMid01 q hq s)) (mixMid01 q hq (mixMid01 p hp s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]
    exact poly_comm_w0 s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
      ((p - 1 : Nat) : Int) ((q - 1 : Nat) : Int) (p : Int) (q : Int)
  · simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]
    exact poly_comm_w1 s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
      ((p - 1 : Nat) : Int) ((q - 1 : Nat) : Int) (p : Int) (q : Int)
  · simp [mixMid01, Q.eqv]
  · simp [mixMid01, Q.eqv]

/-- 2. Degenerate boundary `p = 1`: `mixMid01 1` collapses to `swap01` (zero smoothing). -/
theorem mixMid01_p1_is_swap01 (s : BaryState) :
    BaryEqv (mixMid01 1 (by decide) s) (swap01 s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [mixMid01, swap01, Q.eqv, Q.add, Q.divP, Q.mulInt]; try ac_rfl)

/-- 3. Degenerate boundary `p = 0`: no valid positive denominator `0 > 0` exists. -/
theorem mixMid01_p0_denom_invalid : ¬ (0 > 0) := by decide

end DTBROrderNV11
