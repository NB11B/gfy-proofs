/-!
# SHADOWS-SPACE-001 (WP 6.50) — Norm `-1` Inverse Uniqueness for Unit `pellDTBR` (`dtbr_order_n_v23`)

Completes both norm branches (`+1` in WP 6.49, `-1` here):
  - `pellDTBR_inv_unique_neg_unit`: if `pellNorm d u v = -1` and
    `∀ s, pellDTBR d u2 v2 (pellDTBR d u v s) = s`, then `u2 = -u ∧ v2 = v`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV23

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def pellNorm (d p q : Int) : Int := p * p - d * (q * q)

private theorem pellDTBR_comp_closure (d u1 v1 u2 v2 : Int) (s : DTBR4) :
    pellDTBR d u1 v1 (pellDTBR d u2 v2 s) =
    pellDTBR d (u1 * u2 + d * v1 * v2) (u1 * v2 + v1 * u2) s := by
  simp only [pellDTBR]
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

private theorem pellDTBR_right_inv_neg (d u v : Int) (h : pellNorm d u v = -1) (s : DTBR4) :
    pellDTBR d u v (pellDTBR d (-u) v s) = s := by
  rw [pellDTBR_comp_closure]
  have h1 : u * (-u) + d * v * v = 1 := by
    simp only [pellNorm] at h
    have he1 : u * (-u) = -(u * u) := Int.mul_neg u u
    have he2 : d * v * v = d * (v * v) := Int.mul_assoc d v v
    rw [he1, he2]; omega
  have h2 : u * v + v * (-u) = 0 := by
    simp only [Int.mul_neg]; rw [Int.mul_comm v u]; omega
  rw [h1, h2]
  cases s; simp [pellDTBR]

/-- Uniqueness of left inverse for every norm `-1` unit `pellDTBR d u v`. -/
theorem pellDTBR_inv_unique_neg_unit (d u v u2 v2 : Int)
    (hunit : pellNorm d u v = -1)
    (hinv : ∀ s : DTBR4, pellDTBR d u2 v2 (pellDTBR d u v s) = s) :
    u2 = -u ∧ v2 = v := by
  have hstep := hinv (pellDTBR d (-u) v ⟨1, 0, 0, 0⟩)
  rw [pellDTBR_right_inv_neg d u v hunit ⟨1, 0, 0, 0⟩] at hstep
  simp only [pellDTBR, Int.mul_one, Int.mul_zero, Int.add_zero] at hstep
  have hl0 := congrArg DTBR4.l0 hstep
  have hl1 := congrArg DTBR4.l1 hstep
  exact ⟨hl0, hl1⟩

end DTBROrderNV23
