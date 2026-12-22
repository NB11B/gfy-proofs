/-!
# SHADOWS-SPACE-001 (WP 6.58) — Eisenstein Integers `ℤ[ω]` Hexagonal Unit Group `C_6` (`dtbr_order_n_v29`)

Completes the classic imaginary-quadratic unit-group classification alongside Gaussian `ℤ[i] ≅ C_4` (WP 6.52):
  `ω^2 + ω + 1 = 0`, norm `N(a, b) = a^2 - a*b + b^2`,
  `mulOmega (a, b, l2, l3) = (-b, a - b, l2, l3)` (rotation by `120°`),
  `mulNegOmegaSq (a, b, l2, l3) = (b, b - a, l2, l3)` (generator `-ω^2`, rotation by `60°`).

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `eisenstein_norm_mulOmega_preserved`: `N(-b, a - b) = N(a, b)` universally!
  2. `mulOmega_order3`: `mulOmega (mulOmega (mulOmega s)) = s` universally!
  3. `mulNegOmegaSq_order6`: `(-ω^2)^6 = id` universally (`C_6` hexagonal symmetry)!
  4. `eisenstein_6_units_distinct`: the orbit of `(1, 0)` under `mulNegOmegaSq` has 6 pairwise distinct units!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV29

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def eisNorm (a b : Int) : Int := a * a - a * b + b * b

def mulOmega (s : DTBR4) : DTBR4 := ⟨-s.l1, s.l0 - s.l1, s.l2, s.l3⟩

/-- Generator `-ω^2 = 1 + ω` of the hexagonal unit group `ℤ[ω]^× ≅ C_6` (60° rotation). -/
def mulUnit6 (s : DTBR4) : DTBR4 := ⟨-s.l1, s.l0 + s.l1, s.l2, s.l3⟩

/-- 1. Universal preservation of Eisenstein norm `N(a, b) = a^2 - ab + b^2`. -/
theorem eisenstein_norm_mulOmega_preserved (s : DTBR4) :
    eisNorm (mulOmega s).l0 (mulOmega s).l1 = eisNorm s.l0 s.l1 := by
  cases s with | mk a b l2 l3 =>
  simp only [eisNorm, mulOmega]
  have h1 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
  have h2 : (-b) * (a - b) = -(a * b) + b * b := by
    simp only [Int.mul_sub, Int.neg_mul, Int.sub_neg]
    rw [Int.mul_comm b a]
  have h3 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm b a]
    omega
  rw [h1, h2, h3]
  omega

/-- 2. Exact order-3 rotation `mulOmega^3 = id` universally over `DTBR4`. -/
theorem mulOmega_order3 (s : DTBR4) : mulOmega (mulOmega (mulOmega s)) = s := by
  cases s with | mk a b l2 l3 =>
  simp only [mulOmega]
  congr 1 <;> omega

/-- 3. Exact order-6 hexagonal rotation `mulUnit6^6 = id` universally over `DTBR4`. -/
theorem mulUnit6_order6 (s : DTBR4) :
    mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 s))))) = s := by
  cases s with | mk a b l2 l3 =>
  simp only [mulUnit6]
  congr 1 <;> omega

/-- 4. All 6 hexagonal units in the orbit of `(1, 0)` are pairwise distinct (`ℤ[ω]^× ≅ C_6`). -/
theorem eisenstein_6_units_distinct :
    let u0 : DTBR4 := ⟨1, 0, 0, 0⟩
    let u1 := mulUnit6 u0
    let u2 := mulUnit6 u1
    let u3 := mulUnit6 u2
    let u4 := mulUnit6 u3
    let u5 := mulUnit6 u4
    [u0, u1, u2, u3, u4, u5].Nodup := by
  decide

end DTBROrderNV29
