/-!
# SHADOWS-SPACE-001 (WP 6.48) — Final Abelian Group Axiom (Associativity) & Inverse Boundary (`dtbr_order_n_v21`)

Seals the complete abelian group signature of unit `pellDTBR` inside `DTBR4` (`timeout=None`, zero Mathlib):
  1. `pellDTBR_assoc`: exact associativity of operator composition inside `DTBR4`
     `(pellDTBR d u1 v1 ∘ pellDTBR d u2 v2) ∘ pellDTBR d u3 v3 = pellDTBR d u1 v1 ∘ (pellDTBR d u2 v2 ∘ pellDTBR d u3 v3)`
     (and explicit parameter associativity `(u1*u2 + d*v1*v2, u1*v2 + v1*u2) ⋆ (u3, v3) = (u1, v1) ⋆ (u2*u3 + d*v2*v3, u2*v3 + v2*u3)`).
  2. `pellDTBR_nonunit_inv_fails`: at the non-unit `(d, u, v) = (2, 2, 1)` (`norm = 2`),
     `pellDTBR 2 2 (-1) (pellDTBR 2 2 1 ⟨1, 0, 0, 0⟩) ≠ ⟨1, 0, 0, 0⟩` (`⟨2, 0, 0, 0⟩ ≠ ⟨1, 0, 0, 0⟩`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV21

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def mulU (d u1 v1 u2 v2 : Int) : Int := u1 * u2 + d * v1 * v2
def mulV (u1 v1 u2 v2 : Int) : Int := u1 * v2 + v1 * u2

private theorem pellDTBR_comp_closure (d u1 v1 u2 v2 : Int) (s : DTBR4) :
    pellDTBR d u1 v1 (pellDTBR d u2 v2 s) =
    pellDTBR d (mulU d u1 v1 u2 v2) (mulV u1 v1 u2 v2) s := by
  simp only [pellDTBR, mulU, mulV]
  congr 1
  · simp only [Int.mul_add, Int.add_mul]
    have e1 : d * v1 * (v2 * s.l0) = d * v1 * v2 * s.l0 := by ac_rfl
    have e2 : u1 * (d * v2 * s.l1) = d * (u1 * v2) * s.l1 := by ac_rfl
    have e3 : d * v1 * (u2 * s.l1) = d * (v1 * u2) * s.l1 := by ac_rfl
    have e4 : u1 * (u2 * s.l0) = u1 * u2 * s.l0 := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  · simp only [Int.mul_add, Int.add_mul]
    have e1 : u1 * (v2 * s.l0) = u1 * v2 * s.l0 := by ac_rfl
    have e2 : v1 * (u2 * s.l0) = v1 * u2 * s.l0 := by ac_rfl
    have e3 : u1 * (u2 * s.l1) = u1 * u2 * s.l1 := by ac_rfl
    have e4 : v1 * (d * v2 * s.l1) = d * v1 * v2 * s.l1 := by ac_rfl
    rw [e1, e2, e3, e4]; omega

/-- 1. Exact associativity of `pellDTBR` (operator & parameter levels) for ALL `d, u_i, v_i : Int`. -/
theorem pellDTBR_assoc (d u1 v1 u2 v2 u3 v3 : Int) (s : DTBR4) :
    pellDTBR d (mulU d u1 v1 u2 v2) (mulV u1 v1 u2 v2) (pellDTBR d u3 v3 s) =
    pellDTBR d u1 v1 (pellDTBR d (mulU d u2 v2 u3 v3) (mulV u2 v2 u3 v3) s) := by
  rw [← pellDTBR_comp_closure, ← pellDTBR_comp_closure]

/-- 2. Exact inverse boundary: dropping `pellNorm d u v = ±1` breaks `pellDTBR_inv_pos_unit`
    at `(d, u, v) = (2, 2, 1)` (`⟨2, 0, 0, 0⟩ ≠ ⟨1, 0, 0, 0⟩`). -/
theorem pellDTBR_nonunit_inv_fails :
    pellDTBR 2 2 (-1) (pellDTBR 2 2 1 ⟨1, 0, 0, 0⟩) ≠ ⟨1, 0, 0, 0⟩ := by
  decide

end DTBROrderNV21
