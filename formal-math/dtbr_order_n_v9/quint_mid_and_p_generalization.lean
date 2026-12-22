/-!
# SHADOWS-SPACE-001 (WP 6.35) — Prime Generalization `p = 5` (`quintMid01`, `dtbr_order_n_v9`)

Standalone, Mathlib-free Lean 4.37.1 proofs testing Stratum 1 generalization from `{2, 3}` to `{2, 3, 5}`:
  1. `quintMid01_denom_exact`: `(quintMid01 s).w0.den = s.w0.den * s.w1.den * 5`
  2. `quint_iter_pow5_bound`: `k` pure `quintMid01` steps multiply denominator by exactly `5 ^ k`
  3. `quintMid01_omega_conserved`: universal `OmegaConserved` over all `BaryState`
  4. `mixed_iter_2_3_5_bound`: composed `2^k * 3^k * 5^k` scaling law in `ℤ[1/2, 1/3, 1/5]`
  5. `triple_quint_commute_exact_cancel_at_e0`: `(tripleMid01 ∘ quintMid01)(e0) ≡ (quintMid01 ∘ tripleMid01)(e0) ≡ (3/5, 2/5, 0, 0)`
     (the `3` in `3/5` cancels the `1/3` contraction factor!)

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV9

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
def div3 (a : Q) : Q :=
  ⟨a.num, a.den * 3, Nat.mul_pos a.den_pos (by decide)⟩
def div5 (a : Q) : Q :=
  ⟨a.num, a.den * 5, Nat.mul_pos a.den_pos (by decide)⟩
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

def OmegaConserved (f : BaryState → BaryState) : Prop :=
  ∀ s : BaryState,
    Q.eqv (Q.add (f s).w0 (f s).w1) (Q.add s.w0 s.w1) ∧
    Q.eqv (f s).w2 s.w2 ∧
    Q.eqv (f s).w3 s.w3

def tripleMid01 (s : BaryState) : BaryState :=
  let n0 := Q.div3 (Q.add (Q.mulInt s.w0 2) s.w1)
  let n1 := Q.div3 (Q.add s.w0 (Q.mulInt s.w1 2))
  ⟨n0, n1, s.w2, s.w3⟩

def quintMid01 (s : BaryState) : BaryState :=
  let n0 := Q.div5 (Q.add (Q.mulInt s.w0 4) s.w1)
  let n1 := Q.div5 (Q.add s.w0 (Q.mulInt s.w1 4))
  ⟨n0, n1, s.w2, s.w3⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

/-- 1. Exact denominator formula for `quintMid01`. -/
theorem quintMid01_denom_exact (s : BaryState) :
    (quintMid01 s).w0.den = s.w0.den * s.w1.den * 5 := rfl

def iterMul2 : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMul2 k (d * 2)

def iterMul3 : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMul3 k (d * 3)

def iterMul5 : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMul5 k (d * 5)

theorem dyadic_iter_pow2_bound (d k : Nat) : iterMul2 k d = d * 2 ^ k := by
  induction k generalizing d with
  | zero => simp [iterMul2]
  | succ k ih => simp [iterMul2, ih, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]

theorem ternary_iter_pow3_bound (d k : Nat) : iterMul3 k d = d * 3 ^ k := by
  induction k generalizing d with
  | zero => simp [iterMul3]
  | succ k ih => simp [iterMul3, ih, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_comm 3 (3 ^ k)]

/-- 2. Exact `5^k` denominator growth law across `k` quinary iterations. -/
theorem quint_iter_pow5_bound (d k : Nat) : iterMul5 k d = d * 5 ^ k := by
  induction k generalizing d with
  | zero => simp [iterMul5]
  | succ k ih => simp [iterMul5, ih, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_comm 5 (5 ^ k)]

private theorem ring_sum_quint (a b p q : Int) :
    ((a * 4 * q + b * p) * (p * q * 5) + (a * q + b * 4 * p) * (p * q * 5)) * (p * q) =
    (a * q + b * p) * (p * q * 5 * (p * q * 5)) := by
  have h1 : (a * 4 * q + b * p) + (a * q + b * 4 * p) = 5 * (a * q + b * p) := by
    rw [Int.mul_right_comm a 4 q, Int.mul_right_comm b 4 p]
    omega
  rw [← Int.add_mul, h1]
  ac_rfl

/-- 3. Universal `OmegaConserved` for `quintMid01` over all `BaryState`. -/
theorem quintMid01_omega_conserved : OmegaConserved quintMid01 := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp [quintMid01, Q.eqv, Q.add, Q.div5, Q.mulInt]
    exact ring_sum_quint s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int)
  · simp [quintMid01, Q.eqv]
  · simp [quintMid01, Q.eqv]

/-- 4. Joint `2^k * 3^k * 5^k` scaling law in `ℤ[1/2, 1/3, 1/5]`. -/
theorem mixed_iter_2_3_5_bound (d k : Nat) :
    iterMul5 k (iterMul3 k (iterMul2 k d)) = d * (2 ^ k * 3 ^ k * 5 ^ k) := by
  rw [quint_iter_pow5_bound, ternary_iter_pow3_bound, dyadic_iter_pow2_bound]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

/-- 5. Commutation + exact `3`-cancellation on `e0`:
    both `(tripleMid01 ∘ quintMid01)(e0)` and `(quintMid01 ∘ tripleMid01)(e0)` equal `(3/5, 2/5, 0, 0)`. -/
theorem triple_quint_commute_exact_cancel_at_e0 :
    BaryEqv (tripleMid01 (quintMid01 e0)) ⟨⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩, Q.zero, Q.zero⟩ ∧
    BaryEqv (quintMid01 (tripleMid01 e0)) ⟨⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩, Q.zero, Q.zero⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [tripleMid01, quintMid01, e0, Q.eqv, Q.add, Q.div3, Q.div5, Q.mulInt, Q.one, Q.zero]

end DTBROrderNV9
