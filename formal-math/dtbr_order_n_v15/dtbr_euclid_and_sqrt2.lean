/-!
# SHADOWS-SPACE-001 (WP 6.42) — Native DTBR Operators for Euclidean/Bézout & `ℚ(√2)` (`dtbr_order_n_v15`)

Expresses both **Euclidean/Bézout** and **Pell / `ℚ(√2)`** directly as native **4-lane DTBR state
operators** on `Bary4` (exact integers/rationals only, zero floats, zero Mathlib):
  1. **Euclidean/Bézout (`euclidDTBR`):** acts on 4-lane state `(a, b, x, y)` updating `(a, b)`
     by quotient `q = a / b` while preserving `Nat.gcd` (`OmegaConserved` analog) and descending `a % b < b`.
  2. **Pell / `ℚ(√2)` (`pellSqrt2DTBR`):** acts on 4-lane state `(p, q, p', q')` with
     `pellStep (p, q) = (p + 2*q, p + q)`.
     - `pell_norm_negates`: `(p + 2*q)^2 - 2*(p + q)^2 = -(p^2 - 2*q^2)` (exact sign-flip norm!).
     - `pell_norm_sq_conserved`: `((p + 2*q)^2 - 2*(p + q)^2)^2 = (p^2 - 2*q^2)^2` (`OmegaConserved` analog!).
     - `sqrt2_not_rational`: `∀ p q : Nat, q > 0 → p * p ≠ 2 * (q * q)` (exact `ARITHMETIC_OBSTRUCTION`:
       the Pell DTBR orbit approaches `√2` strictly inside `ℚ` without ever landing on `√2`!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV15

/-- Native 4-lane integer state for exact DTBR algebraic operators. -/
structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-- 1. Native DTBR Euclidean step on `(a, b, ·, ·)` conserving `gcd(a, b)`. -/
def euclidDTBR (s : DTBR4) : DTBR4 :=
  let a := s.l0.natAbs
  let b := s.l1.natAbs
  if b = 0 then s
  else
    let q : Int := (a / b : Nat)
    ⟨b, (a % b : Nat), s.l3, s.l2 - q * s.l3⟩

theorem euclidDTBR_gcd_conserved (a b : Nat) (x y : Int) :
    Nat.gcd (euclidDTBR ⟨a, b, x, y⟩).l0.natAbs (euclidDTBR ⟨a, b, x, y⟩).l1.natAbs =
    Nat.gcd a b := by
  by_cases hb : b = 0
  · subst hb; simp [euclidDTBR]
  · simp only [euclidDTBR, Int.natAbs_natCast, hb, ↓reduceIte]
    rw [Nat.gcd_comm b (a % b), Nat.gcd_comm a b]
    exact (Nat.gcd_rec b a).symm

/-- 2. Native DTBR Pell/`ℚ(√2)` operator: `(p, q) ↦ (p + 2q, p + q)`. -/
def pellSqrt2DTBR (s : DTBR4) : DTBR4 :=
  ⟨s.l0 + 2 * s.l1, s.l0 + s.l1, s.l2, s.l3⟩

/-- Norm of `(p, q)` in `ℤ[√2]` is `p^2 - 2*q^2`. -/
def pellNorm (p q : Int) : Int := p * p - 2 * (q * q)

private theorem expand_pell_norm (p q : Int) :
    (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) = -(p * p - 2 * (q * q)) := by
  have h1 : (p + 2 * q) * (p + 2 * q) = p * p + 4 * (p * q) + 4 * (q * q) := by
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have e22 : (2 : Int) * 2 = 4 := by decide
    rw [show q * (q * (2 * 2)) = 4 * (q * q) by rw [e22]; ac_rfl]
    rw [show p * (q * 2) = 2 * (p * q) by ac_rfl]
    rw [show p * (q * 4) = 4 * (p * q) by ac_rfl]
    rw [show q * (q * 4) = 4 * (q * q) by ac_rfl]
    omega
  have h2 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    simp only [Int.mul_add, Int.mul_comm, Int.mul_assoc]
    rw [show p * (q * 2) = 2 * (p * q) by ac_rfl]
    omega
  rw [h1, h2]
  omega

/-- 3. Exact Pell norm sign-flip law (`N(α · (1+√2)) = -N(α)`). -/
theorem pell_norm_negates (s : DTBR4) :
    pellNorm (pellSqrt2DTBR s).l0 (pellSqrt2DTBR s).l1 = - pellNorm s.l0 s.l1 := by
  simp only [pellNorm, pellSqrt2DTBR]
  exact expand_pell_norm s.l0 s.l1

/-- 4. Squared Pell norm is strictly conserved (`OmegaConserved` analog for `ℚ(√2)`!). -/
theorem pell_norm_sq_conserved (s : DTBR4) :
    let n1 := pellNorm (pellSqrt2DTBR s).l0 (pellSqrt2DTBR s).l1
    let n0 := pellNorm s.l0 s.l1
    n1 * n1 = n0 * n0 := by
  dsimp only
  rw [pell_norm_negates, Int.neg_mul_neg]

/-- Helper: if `n * n` is even, `n` is even. -/
private theorem even_of_mul_self_even {n : Nat} (h : 2 ∣ n * n) : 2 ∣ n := by
  by_cases he : n % 2 = 0
  · exact Nat.dvd_of_mod_eq_zero he
  · have hodd : n % 2 = 1 := by omega
    have hmul : (n * n) % 2 = 1 := by
      rw [Nat.mul_mod, hodd]
    rcases h with ⟨k, hk⟩
    omega

/-- 5. `ARITHMETIC_OBSTRUCTION`: `√2 ∉ ℚ` (no `p, q : Nat` with `q > 0` satisfy `p^2 = 2 * q^2`). -/
theorem sqrt2_not_rational (p q : Nat) (hq : q > 0) : p * p ≠ 2 * (q * q) := by
  intro h
  have hp2 : 2 ∣ p := even_of_mul_self_even ⟨q * q, h⟩
  rcases hp2 with ⟨p', hp'⟩
  have hp'_eq : p = 2 * p' := hp'
  rw [hp'_eq] at h
  have hq_sq : q * q = 2 * (p' * p') := by
    have h4 : 2 * p' * (2 * p') = 2 * (2 * (p' * p')) := by ac_rfl
    rw [h4] at h
    omega
  have hq2 : 2 ∣ q := even_of_mul_self_even ⟨p' * p', hq_sq⟩
  rcases hq2 with ⟨q', hq'⟩
  have hq'_lt : q' < q := by omega
  have hq'_pos : q' > 0 := by omega
  have hrec : p' * p' = 2 * (q' * q') := by
    rw [hq'] at hq_sq
    have h4 : 2 * q' * (2 * q') = 2 * (2 * (q' * q')) := by ac_rfl
    rw [h4] at hq_sq
    omega
  exact sqrt2_not_rational p' q' hq'_pos hrec
termination_by q

end DTBROrderNV15
