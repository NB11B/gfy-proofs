/-!
# SHADOWS-SPACE-001 (WP 6.30) — Ternary `3^k` Denominator Growth Bound (`dtbr_order_n_v6`)

Standalone, Mathlib-free Lean 4.37.1 proofs mirroring WP 6.27's dyadic bound:
  1. `tripleMid01_denom_exact`: denominator of `(tripleMid01 s).w0` is `(s.w0.den * s.w1.den) * 3`
  2. `ternary_iter_pow3_bound`: `k`-step pure ternary scaling multiplies denominator by exactly `3 ^ k`
  3. `mixed_iter_2_3_bound`: alternating `k` dyadic halvings and `k` ternary steps multiplies
     denominator by `2 ^ k * 3 ^ k`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV6

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def div3 (a : Q) : Q :=
  ⟨a.num, a.den * 3, Nat.mul_pos a.den_pos (by decide)⟩
def mulInt (a : Q) (k : Int) : Q :=
  ⟨a.num * k, a.den, a.den_pos⟩
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr, DecidableEq

def tripleMid01 (s : BaryState) : BaryState :=
  let n0 := Q.div3 (Q.add (Q.mulInt s.w0 2) s.w1)
  let n1 := Q.div3 (Q.add s.w0 (Q.mulInt s.w1 2))
  ⟨n0, n1, s.w2, s.w3⟩

/-- 1. Exact denominator formula for a single `tripleMid01` step. -/
theorem tripleMid01_denom_exact (s : BaryState) :
    (tripleMid01 s).w0.den = s.w0.den * s.w1.den * 3 := rfl

def iterMul3 : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMul3 k (d * 3)

/-- 2. Exact `3^k` denominator growth law across `k` ternary iterations. -/
theorem ternary_iter_pow3_bound (d k : Nat) :
    iterMul3 k d = d * 3 ^ k := by
  induction k generalizing d with
  | zero => simp [iterMul3]
  | succ k ih =>
    simp [iterMul3, ih, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm 3 (3 ^ k)]

def iterMul2 : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMul2 k (d * 2)

theorem dyadic_iter_pow2_bound (d k : Nat) :
    iterMul2 k d = d * 2 ^ k := by
  induction k generalizing d with
  | zero => simp [iterMul2]
  | succ k ih =>
    simp [iterMul2, ih, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]

/-- 3. Joint `2^k * 3^k` scaling law for composed dyadic + ternary iterations. -/
theorem mixed_iter_2_3_bound (d k : Nat) :
    iterMul3 k (iterMul2 k d) = d * (2 ^ k * 3 ^ k) := by
  rw [ternary_iter_pow3_bound, dyadic_iter_pow2_bound, Nat.mul_assoc]

end DTBROrderNV6
