/-!
# SHADOWS-SPACE-001 (WP 6.46) — Non-Unit Negative Control for `pellDTBR` (`dtbr_order_n_v19`)

Proves that dropping the unit constraint `pellNorm d u v = ±1` breaks `pellDTBR_norm_sq_conserved`:
  1. `nonunit_2_2_1_norm_is_2`: `pellNorm 2 2 1 = 2` (not `±1`).
  2. `nonunit_2_2_1_breaks_norm_sq_conservation`: at `s = (1, 0, 0, 0)`,
     `n1^2 = 4 ≠ 1 = n0^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV19

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def pellNorm (d p q : Int) : Int := p * p - d * (q * q)

/-- 1. At `(d, u, v) = (2, 2, 1)`, the multiplier has norm `2` (not a unit `±1`). -/
theorem nonunit_2_2_1_norm_is_2 : pellNorm 2 2 1 = 2 := by decide

/-- 2. Dropping `pellNorm d u v = ±1` breaks squared-norm conservation at `(1, 0, 0, 0)`:
    `n1^2 = 4 ≠ 1 = n0^2`. -/
theorem nonunit_2_2_1_breaks_norm_sq_conservation :
    let s : DTBR4 := ⟨1, 0, 0, 0⟩
    let n1 := pellNorm 2 (pellDTBR 2 2 1 s).l0 (pellDTBR 2 2 1 s).l1
    let n0 := pellNorm 2 s.l0 s.l1
    n1 * n1 ≠ n0 * n0 := by decide

end DTBROrderNV19
