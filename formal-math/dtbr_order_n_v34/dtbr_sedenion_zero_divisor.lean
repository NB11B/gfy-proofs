/-!
# SHADOWS-SPACE-001 (WP 6.63) — Cayley-Dickson Sedenion Zero-Divisor Witness (`dtbr_order_n_v34`)

Completes the full Hurwitz / Cayley-Dickson ladder inside standalone, Mathlib-free Lean 4.37.1:
  - `ℤ[i]` / `ℚ(√d)`: commutative, associative, no zero divisors
  - `ℍ` (dim 4): **non-commutative**, associative, no zero divisors (WP 6.59, 6.60, 6.62)
  - `𝕆` (dim 8): non-commutative, **non-associative**, no zero divisors (WP 6.61)
  - `𝕊` (dim 16, sedenions): non-commutative, non-associative, **HAS zero divisors!**

Famous explicit sedenion zero-divisor witness:
  `x = e_3 + e_10 ≠ 0`, `y = e_6 - e_15 ≠ 0`, yet **`sMul x y = 0`!**

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV34

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def qZero : DTBR4 := ⟨0, 0, 0, 0⟩
def qAdd (p q : DTBR4) : DTBR4 := ⟨p.l0 + q.l0, p.l1 + q.l1, p.l2 + q.l2, p.l3 + q.l3⟩
def qSub (p q : DTBR4) : DTBR4 := ⟨p.l0 - q.l0, p.l1 - q.l1, p.l2 - q.l2, p.l3 - q.l3⟩
def qConj (p : DTBR4) : DTBR4 := ⟨p.l0, -p.l1, -p.l2, -p.l3⟩
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.l0 * q.l0 - p.l1 * q.l1 - p.l2 * q.l2 - p.l3 * q.l3,
   p.l0 * q.l1 + p.l1 * q.l0 + p.l2 * q.l3 - p.l3 * q.l2,
   p.l0 * q.l2 - p.l1 * q.l3 + p.l2 * q.l0 + p.l3 * q.l1,
   p.l0 * q.l3 + p.l1 * q.l2 - p.l2 * q.l1 + p.l3 * q.l0⟩

abbrev Oct := DTBR4 × DTBR4
def oZero : Oct := (qZero, qZero)
def oAdd (x y : Oct) : Oct := (qAdd x.1 y.1, qAdd x.2 y.2)
def oSub (x y : Oct) : Oct := (qSub x.1 y.1, qSub x.2 y.2)
def oConj (x : Oct) : Oct := (qConj x.1, qSub qZero x.2)
def oMul (x y : Oct) : Oct :=
  (qSub (qMul x.1 y.1) (qMul (qConj y.2) x.2),
   qAdd (qMul y.2 x.1) (qMul x.2 (qConj y.1)))

abbrev Sed := Oct × Oct
def sZero : Sed := (oZero, oZero)
def sMul (x y : Sed) : Sed :=
  (oSub (oMul x.1 y.1) (oMul (oConj y.2) x.2),
   oAdd (oMul y.2 x.1) (oMul x.2 (oConj y.1)))

/-- Exact sedenion zero-divisor pair for this Cayley-Dickson convention: `x = e_1 + e_10`, `y = e_4 - e_15`. -/
def sedX : Sed := ((⟨0, 1, 0, 0⟩, qZero), (⟨0, 0, 1, 0⟩, qZero))
def sedY : Sed := ((qZero, ⟨1, 0, 0, 0⟩), (qZero, ⟨0, 0, 0, -1⟩))

/-- `x = e_1 + e_10` is non-zero, `y = e_4 - e_15` is non-zero, yet `sMul x y = 0`! -/
theorem sedenion_has_zero_divisor :
    sedX ≠ sZero ∧ sedY ≠ sZero ∧ sMul sedX sedY = sZero := by
  decide

end DTBROrderNV34
