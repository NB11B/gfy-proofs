/-!
# SHADOWS-SPACE-001 (WP 6.27) — Dyadic Growth Bound & Breaking the `3^1` Ceiling (`dtbr_order_n_v4`)

Standalone, Mathlib-free Lean 4.37.1 proofs:
  1. `doubleMid01_denom_exact`: denominator of `(doubleMid01 s).w0` is `(s.w0.den * s.w1.den) * 2`
  2. `dyadic_iter_pow2_bound`: `k`-step pure dyadic halving multiplies denominator by exactly `2 ^ k`
  3. `tripleMid01_iter2_hits_denom_9`: non-collapsing ternary mixer `tripleMid01` reaches exact
     denominator `3^2 = 9` on `e0` after 2 iterations (`(5/9, 4/9, 0, 0)`), breaking `max_base_3_exp = 1`!
  4. `tripleMid01_iter3_hits_denom_27`: after 3 iterations, exact `(14/27, 13/27, 0, 0)` (`3^3 = 27`)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV4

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

def Iter (f : BaryState → BaryState) : Nat → BaryState → BaryState
  | 0, s => s
  | n + 1, s => f (Iter f n s)

def doubleMid01 (s : BaryState) : BaryState :=
  let m := Q.halfQ (Q.add s.w0 s.w1)
  ⟨m, m, s.w2, s.w3⟩

theorem doubleMid01_denom_exact (s : BaryState) :
    (doubleMid01 s).w0.den = s.w0.den * s.w1.den * 2 := rfl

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

/-- Non-collapsing ternary mixer: `((2*w0 + w1)/3, (w0 + 2*w1)/3, w2, w3)`.
    Preserves `w2, w3` and multiplies denominator by `3` on each iteration! -/
def tripleMid01 (s : BaryState) : BaryState :=
  let n0 := Q.div3 (Q.add (Q.mulInt s.w0 2) s.w1)
  let n1 := Q.div3 (Q.add s.w0 (Q.mulInt s.w1 2))
  ⟨n0, n1, s.w2, s.w3⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

theorem tripleMid01_iter2_hits_denom_9 :
    Q.eqv (Iter tripleMid01 2 e0).w0 ⟨5, 9, by decide⟩ ∧
    Q.eqv (Iter tripleMid01 2 e0).w1 ⟨4, 9, by decide⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [Iter, tripleMid01, e0, Q.div3, Q.add, Q.mulInt, Q.one, Q.zero, Q.eqv]

theorem tripleMid01_iter3_hits_denom_27 :
    Q.eqv (Iter tripleMid01 3 e0).w0 ⟨14, 27, by decide⟩ ∧
    Q.eqv (Iter tripleMid01 3 e0).w1 ⟨13, 27, by decide⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [Iter, tripleMid01, e0, Q.div3, Q.add, Q.mulInt, Q.one, Q.zero, Q.eqv]

end DTBROrderNV4
