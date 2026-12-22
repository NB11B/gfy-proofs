/-!
# SHADOWS-SPACE-001 (WP 6.44) — Native `DTBR4` Pell Operator for `ℚ(√3)` (`dtbr_order_n_v17`)

Generalizes `pellSqrt2DTBR` (`d = 2`, norm `-1` flipping) to `pellSqrt3DTBR` (`d = 3`,
fundamental unit `2 + √3` with norm **`+1`** directly conserved):
  `pellSqrt3DTBR (p, q, l2, l3) = (2p + 3q, p + 2q, l2, l3)`

Standalone, Mathlib-free Lean 4.37.1 theorems (`timeout=None`):
  1. `pell3_norm_conserved`: `(2p + 3q)^2 - 3(p + 2q)^2 = p^2 - 3q^2` (`OmegaConserved` analog!)
  2. `pell3_iter_preserves_one`: starting from `(2, 1)`, every iteration preserves `pell3Norm = 1`.
  3. `sqrt3_not_rational`: `∀ p q : Nat, q > 0 → p * p ≠ 3 * (q * q)` (`ARITHMETIC_OBSTRUCTION`:
     infinite descent mod 3).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV17

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellSqrt3DTBR (s : DTBR4) : DTBR4 :=
  ⟨2 * s.l0 + 3 * s.l1, s.l0 + 2 * s.l1, s.l2, s.l3⟩

def pell3Norm (p q : Int) : Int := p * p - 3 * (q * q)

private theorem expand_pell3_norm (p q : Int) :
    (2 * p + 3 * q) * (2 * p + 3 * q) - 3 * ((p + 2 * q) * (p + 2 * q)) = p * p - 3 * (q * q) := by
  have h1 : (2 * p + 3 * q) * (2 * p + 3 * q) = 4 * (p * p) + 12 * (p * q) + 9 * (q * q) := by
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have e22 : (2 : Int) * 2 = 4 := by decide
    have e23 : (2 : Int) * 3 = 6 := by decide
    have e33 : (3 : Int) * 3 = 9 := by decide
    rw [show p * (p * (2 * 2)) = 4 * (p * p) by rw [e22]; ac_rfl]
    rw [show p * (q * (2 * 3)) = 6 * (p * q) by rw [e23]; ac_rfl]
    rw [show q * (q * (3 * 3)) = 9 * (q * q) by rw [e33]; ac_rfl]
    rw [show p * (q * 12) = 12 * (p * q) by ac_rfl]
    rw [show p * (p * 4) = 4 * (p * p) by ac_rfl]
    rw [show q * (q * 9) = 9 * (q * q) by ac_rfl]
    omega
  have h2 : (p + 2 * q) * (p + 2 * q) = p * p + 4 * (p * q) + 4 * (q * q) := by
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have e22 : (2 : Int) * 2 = 4 := by decide
    rw [show q * (q * (2 * 2)) = 4 * (q * q) by rw [e22]; ac_rfl]
    rw [show p * (q * 2) = 2 * (p * q) by ac_rfl]
    rw [show p * (q * 4) = 4 * (p * q) by ac_rfl]
    rw [show q * (q * 4) = 4 * (q * q) by ac_rfl]
    omega
  rw [h1, h2]
  omega

/-- 1. Direct conservation of Pell norm `p^2 - 3q^2` (no sign flip needed for `d = 3`). -/
theorem pell3_norm_conserved (s : DTBR4) :
    pell3Norm (pellSqrt3DTBR s).l0 (pellSqrt3DTBR s).l1 = pell3Norm s.l0 s.l1 := by
  simp only [pell3Norm, pellSqrt3DTBR]
  exact expand_pell3_norm s.l0 s.l1

def iterPell3 : Nat → DTBR4 → DTBR4
  | 0, s => s
  | k + 1, s => pellSqrt3DTBR (iterPell3 k s)

def seed3 : DTBR4 := ⟨2, 1, 0, 0⟩

/-- 2. Every iteration starting from `(2, 1)` preserves `pell3Norm = 1`. -/
theorem pell3_iter_preserves_one (k : Nat) :
    pell3Norm (iterPell3 k seed3).l0 (iterPell3 k seed3).l1 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [iterPell3]
    rw [pell3_norm_conserved, ih]

private theorem dvd3_of_mul_self_dvd3 {n : Nat} (h : 3 ∣ n * n) : 3 ∣ n := by
  by_cases h0 : n % 3 = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · have hmod : (n * n) % 3 = 1 := by
      rw [Nat.mul_mod]
      have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · simp [h1]
      · simp [h2]
    rcases h with ⟨k, hk⟩
    omega

/-- 3. `ARITHMETIC_OBSTRUCTION`: `√3 ∉ ℚ` by infinite descent mod 3. -/
theorem sqrt3_not_rational (p q : Nat) (hq : q > 0) : p * p ≠ 3 * (q * q) := by
  intro h
  have hp3 : 3 ∣ p := dvd3_of_mul_self_dvd3 ⟨q * q, h⟩
  rcases hp3 with ⟨p', hp'⟩
  rw [hp'] at h
  have hq_sq : q * q = 3 * (p' * p') := by
    have h9 : 3 * p' * (3 * p') = 3 * (3 * (p' * p')) := by ac_rfl
    rw [h9] at h
    omega
  have hq3 : 3 ∣ q := dvd3_of_mul_self_dvd3 ⟨p' * p', hq_sq⟩
  rcases hq3 with ⟨q', hq'⟩
  have hq'_lt : q' < q := by omega
  have hq'_pos : q' > 0 := by omega
  have hrec : p' * p' = 3 * (q' * q') := by
    rw [hq'] at hq_sq
    have h9 : 3 * q' * (3 * q') = 3 * (3 * (q' * q')) := by ac_rfl
    rw [h9] at hq_sq
    omega
  exact sqrt3_not_rational p' q' hq'_pos hrec
termination_by q

end DTBROrderNV17
