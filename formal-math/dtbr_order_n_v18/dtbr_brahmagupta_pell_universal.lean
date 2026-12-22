/-!
# SHADOWS-SPACE-001 (WP 6.45) — Universal Brahmagupta / `pellDTBR (d u v : Int)` (`dtbr_order_n_v18`)

Unifies `pellSqrt2DTBR` (`d = 2, norm = -1`), `pellSqrt3DTBR` (`d = 3, norm = +1`), and
`pellSqrt5DTBR` (`d = 5, norm = -1`) into a single universal `DTBR4` operator over ALL `d, u, v : Int`:
  `pellDTBR d u v (p, q, l2, l3) = (u*p + d*v*q, v*p + u*q, l2, l3)`

Standalone, Mathlib-free Lean 4.37.1 theorems (`timeout=None`):
  1. `brahmagupta_norm_multiplicative`:
       `pellNorm d (u*p + d*v*q) (v*p + u*q) = pellNorm d u v * pellNorm d p q`
     for ALL `d, u, v, p, q : Int`!
  2. `pellDTBR_norm_sq_conserved`:
     if `pellNorm d u v = 1 ∨ pellNorm d u v = -1`, then `(pellNorm d (pellDTBR d u v s))^2 = (pellNorm d s)^2`.
  3. `pellDTBR_recovers_sqrt2`: `(d, u, v) = (2, 1, 1)` gives `pellNorm = -1` and `(p + 2q, p + q)`.
  4. `pellDTBR_recovers_sqrt3`: `(d, u, v) = (3, 2, 1)` gives `pellNorm = +1` and `(2p + 3q, p + 2q)`.
  5. `pellDTBR_recovers_sqrt5`: `(d, u, v) = (5, 2, 1)` gives `pellNorm = -1` and `(2p + 5q, p + 2q)`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV18

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def pellNorm (d p q : Int) : Int := p * p - d * (q * q)

private theorem sq_expand (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

/-- 1. Universal Brahmagupta norm-multiplicativity identity for ALL `d, u, v, p, q : Int`. -/
theorem brahmagupta_norm_multiplicative (d u v p q : Int) :
    pellNorm d (u * p + d * v * q) (v * p + u * q) = pellNorm d u v * pellNorm d p q := by
  simp only [pellNorm]
  rw [sq_expand (u * p) (d * v * q), sq_expand (v * p) (u * q)]
  have h_cross :
      2 * (u * p * (d * v * q)) = d * (2 * (v * p * (u * q))) := by ac_rfl
  have h_rhs :
      (u * u - d * (v * v)) * (p * p - d * (q * q)) =
      u * u * (p * p) + d * (d * (v * v) * (q * q)) -
      d * (u * u * (q * q)) - d * (v * v * (p * p)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : d * (v * v) * (d * (q * q)) = d * (d * (v * v) * (q * q)) := by ac_rfl
    have e2 : u * u * (d * (q * q)) = d * (u * u * (q * q)) := by ac_rfl
    have e3 : d * (v * v) * (p * p) = d * (v * v * (p * p)) := by ac_rfl
    rw [e1, e2, e3]
    omega
  rw [h_rhs, Int.mul_add, Int.mul_add, h_cross]
  have a1 : u * p * (u * p) = u * u * (p * p) := by ac_rfl
  have a2 : d * v * q * (d * v * q) = d * (d * (v * v) * (q * q)) := by ac_rfl
  have a3 : v * p * (v * p) = v * v * (p * p) := by ac_rfl
  have a4 : u * q * (u * q) = u * u * (q * q) := by ac_rfl
  rw [a1, a2, a3, a4]
  omega

/-- 2. Universal squared-norm conservation for ANY unit `u^2 - d*v^2 = ±1`. -/
theorem pellDTBR_norm_sq_conserved (d u v : Int)
    (hunit : pellNorm d u v = 1 ∨ pellNorm d u v = -1) (s : DTBR4) :
    let n1 := pellNorm d (pellDTBR d u v s).l0 (pellDTBR d u v s).l1
    let n0 := pellNorm d s.l0 s.l1
    n1 * n1 = n0 * n0 := by
  dsimp only [pellDTBR]
  rw [brahmagupta_norm_multiplicative]
  rcases hunit with h1 | hm1
  · rw [h1, Int.one_mul]
  · rw [hm1, Int.neg_one_mul, Int.neg_mul_neg]

/-- 3. Recovery of `ℚ(√2)` (`d = 2, u = 1, v = 1`, norm `-1`). -/
theorem pellDTBR_recovers_sqrt2 (s : DTBR4) :
    pellNorm 2 1 1 = -1 ∧ pellDTBR 2 1 1 s = ⟨s.l0 + 2 * s.l1, s.l0 + s.l1, s.l2, s.l3⟩ := by
  refine ⟨by decide, ?_⟩
  simp only [pellDTBR, Int.one_mul, Int.mul_one]

/-- 4. Recovery of `ℚ(√3)` (`d = 3, u = 2, v = 1`, norm `+1`). -/
theorem pellDTBR_recovers_sqrt3 (s : DTBR4) :
    pellNorm 3 2 1 = 1 ∧ pellDTBR 3 2 1 s = ⟨2 * s.l0 + 3 * s.l1, s.l0 + 2 * s.l1, s.l2, s.l3⟩ := by
  refine ⟨by decide, ?_⟩
  simp only [pellDTBR, Int.one_mul, Int.mul_one]

/-- 5. Recovery of `ℚ(√5)` (`d = 5, u = 2, v = 1`, norm `-1`). -/
theorem pellDTBR_recovers_sqrt5 (s : DTBR4) :
    pellNorm 5 2 1 = -1 ∧ pellDTBR 5 2 1 s = ⟨2 * s.l0 + 5 * s.l1, s.l0 + 2 * s.l1, s.l2, s.l3⟩ := by
  refine ⟨by decide, ?_⟩
  simp only [pellDTBR, Int.one_mul, Int.mul_one]

end DTBROrderNV18
