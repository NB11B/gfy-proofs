/-!
# SHADOWS-SPACE-001 (WP 6.39) — Constraint C: Dihedral Group `D_4` Verified Relations (`dtbr_order_n_v12`)

Standalone, Mathlib-free Lean 4.37.1 verification of the defining relations autonomously
rediscovered by the blind two-way encoder from just 2 generators on `Δ³_ℚ`:
  - `r (w0, w1, w2, w3) = (w3, w0, w1, w2)` (90-degree rotation)
  - `s (w0, w1, w2, w3) = (w0, w3, w2, w1)` (reflection across diagonal `0-2`)

Theorems:
  1. `d4_r4_eq_id`: `r (r (r (r x))) = x`
  2. `d4_s2_eq_id`: `s (s x) = x`
  3. `d4_rsr_eq_s`: `r (s (r x)) = s x`
  4. `d4_all_8_distinct_at_probe`: the 8 generated elements are pairwise distinct on `(0, 1, 2, 3)`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV12D4

structure Vec4 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
deriving Repr, DecidableEq

def r (v : Vec4) : Vec4 := ⟨v.w3, v.w0, v.w1, v.w2⟩
def s (v : Vec4) : Vec4 := ⟨v.w0, v.w3, v.w2, v.w1⟩

theorem d4_r4_eq_id (v : Vec4) : r (r (r (r v))) = v := rfl
theorem d4_s2_eq_id (v : Vec4) : s (s v) = v := rfl
theorem d4_rsr_eq_s (v : Vec4) : r (s (r v)) = s v := rfl

def p0 : Vec4 := ⟨0, 1, 2, 3⟩

theorem d4_8_elements_pairwise_distinct :
    let e0 := p0
    let e1 := r p0
    let e2 := r (r p0)
    let e3 := r (r (r p0))
    let e4 := s p0
    let e5 := r (s p0)
    let e6 := r (r (s p0))
    let e7 := r (r (r (s p0)))
    [e0, e1, e2, e3, e4, e5, e6, e7].Nodup := by
  decide

end DTBROrderNV12D4
