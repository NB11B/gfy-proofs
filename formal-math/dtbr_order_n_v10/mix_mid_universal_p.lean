/-!
# SHADOWS-SPACE-001 (WP 6.36) — Universal Prime/Base-Indexed Family `mixMid01 (p : Nat) (hp : p > 1)` (`dtbr_order_n_v10`)

Unifies `doubleMid01` (`p = 2`), `tripleMid01` (`p = 3`), and `quintMid01` (`p = 5`) into a single
parameterized exact-rational operator over EVERY integer base `p ≥ 2`:
  `mixMid01 p hp (w0, w1, w2, w3) = (((p-1)*w0 + w1)/p, (w0 + (p-1)*w1)/p, w2, w3)`

Standalone, Mathlib-free Lean 4.37.1 theorems (`timeout=None`):
  1. `mixMid01_denom_exact`: `(mixMid01 p hp s).w0.den = s.w0.den * s.w1.den * p`
  2. `iterMulP_pow_bound`: `iterMulP p k d = d * p ^ k` for ALL `p, d, k : Nat`
  3. `mixMid01_omega_conserved`: universal `OmegaConserved (mixMid01 p hp)` for ALL `p > 1`
  4. `mixMid01_2_is_doubleMid01`: recovers `doubleMid01` (`((w0+w1)/2, (w0+w1)/2)`) exactly at `p = 2`
  5. `mixMid01_3_is_tripleMid01`: recovers `tripleMid01` (`((2*w0+w1)/3, (w0+2*w1)/3)`) exactly at `p = 3`
  6. `mixMid01_5_is_quintMid01`:  recovers `quintMid01`  (`((4*w0+w1)/5, (w0+4*w1)/5)`) exactly at `p = 5`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV10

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

def OmegaConserved (f : BaryState → BaryState) : Prop :=
  ∀ s : BaryState,
    Q.eqv (Q.add (f s).w0 (f s).w1) (Q.add s.w0 s.w1) ∧
    Q.eqv (f s).w2 s.w2 ∧
    Q.eqv (f s).w3 s.w3

/-- Universal base-`p` barycentric mixer on edge `(w0, w1)` for any `p > 1`. -/
def mixMid01 (p : Nat) (hp : p > 1) (s : BaryState) : BaryState :=
  let kp : Int := ((p - 1 : Nat) : Int)
  let hpos : p > 0 := Nat.lt_trans (by decide) hp
  let n0 := Q.divP (Q.add (Q.mulInt s.w0 kp) s.w1) p hpos
  let n1 := Q.divP (Q.add s.w0 (Q.mulInt s.w1 kp)) p hpos
  ⟨n0, n1, s.w2, s.w3⟩

/-- 1. Exact denominator formula for EVERY `p > 1`. -/
theorem mixMid01_denom_exact (p : Nat) (hp : p > 1) (s : BaryState) :
    (mixMid01 p hp s).w0.den = s.w0.den * s.w1.den * p := rfl

def iterMulP (p : Nat) : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iterMulP p k (d * p)

/-- 2. Exact `p^k` denominator growth law for ALL `p, d, k : Nat`. -/
theorem iterMulP_pow_bound (p d k : Nat) :
    iterMulP p k d = d * p ^ k := by
  induction k generalizing d with
  | zero => simp [iterMulP]
  | succ k ih =>
    simp [iterMulP, ih, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm p (p ^ k)]

private theorem ring_sum_general (a b d0 d1 k : Int) :
    ((a * k * d1 + b * d0) * (d0 * d1 * (k + 1)) +
     (a * d1 + b * k * d0) * (d0 * d1 * (k + 1))) * (d0 * d1) =
    (a * d1 + b * d0) * (d0 * d1 * (k + 1) * (d0 * d1 * (k + 1))) := by
  have h1 : (a * k * d1 + b * d0) + (a * d1 + b * k * d0) = (k + 1) * (a * d1 + b * d0) := by
    calc
      (a * k * d1 + b * d0) + (a * d1 + b * k * d0)
          = (k * (a * d1) + 1 * (a * d1)) + (k * (b * d0) + 1 * (b * d0)) := by
              rw [Int.one_mul, Int.one_mul]; ac_rfl
      _ = (k + 1) * (a * d1) + (k + 1) * (b * d0) := by
              rw [← Int.add_mul, ← Int.add_mul]
      _ = (k + 1) * (a * d1 + b * d0) := by
              rw [← Int.mul_add]
  rw [← Int.add_mul, h1]
  ac_rfl

/-- 3. Universal `OmegaConserved` theorem for ALL `p > 1` and ALL `BaryState`. -/
theorem mixMid01_omega_conserved (p : Nat) (hp : p > 1) :
    OmegaConserved (mixMid01 p hp) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]
    have hp_eq : (p : Int) = ((p - 1 : Nat) : Int) + 1 := by omega
    rw [hp_eq]
    exact ring_sum_general s.w0.num s.w1.num (s.w0.den : Int) (s.w1.den : Int) ((p - 1 : Nat) : Int)
  · simp [mixMid01, Q.eqv]
  · simp [mixMid01, Q.eqv]

/-- 4. Recovery of `doubleMid01` (`p = 2`). -/
theorem mixMid01_2_is_doubleMid01 (s : BaryState) :
    let m := Q.divP (Q.add s.w0 s.w1) 2 (by decide)
    BaryEqv (mixMid01 2 (by decide) s) ⟨m, m, s.w2, s.w3⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]

/-- 5. Recovery of `tripleMid01` (`p = 3`). -/
theorem mixMid01_3_is_tripleMid01 (s : BaryState) :
    BaryEqv (mixMid01 3 (by decide) s)
      ⟨Q.divP (Q.add (Q.mulInt s.w0 2) s.w1) 3 (by decide),
       Q.divP (Q.add s.w0 (Q.mulInt s.w1 2)) 3 (by decide),
       s.w2, s.w3⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]

/-- 6. Recovery of `quintMid01` (`p = 5`). -/
theorem mixMid01_5_is_quintMid01 (s : BaryState) :
    BaryEqv (mixMid01 5 (by decide) s)
      ⟨Q.divP (Q.add (Q.mulInt s.w0 4) s.w1) 5 (by decide),
       Q.divP (Q.add s.w0 (Q.mulInt s.w1 4)) 5 (by decide),
       s.w2, s.w3⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mixMid01, Q.eqv, Q.add, Q.divP, Q.mulInt]

end DTBROrderNV10
