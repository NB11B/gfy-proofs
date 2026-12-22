/-!
# SHADOWS-SPACE-001 (WP 6.47) — Exact Abelian Group Structure of Unit `pellDTBR` (`dtbr_order_n_v20`)

Proves in standalone, Mathlib-free Lean 4.37.1 (`timeout=None`) that the unit Pell operators
form an **exact abelian group under composition directly inside `DTBR4`**:
  1. `pellDTBR_comp_closure`:
       `pellDTBR d u1 v1 (pellDTBR d u2 v2 s) = pellDTBR d (u1*u2 + d*v1*v2) (u1*v2 + v1*u2) s`
  2. `pellDTBR_comm`:
       `pellDTBR d u1 v1 (pellDTBR d u2 v2 s) = pellDTBR d u2 v2 (pellDTBR d u1 v1 s)`
  3. `pellDTBR_id`: `pellDTBR d 1 0 s = s`
  4. `pellDTBR_inv_pos_unit`: `pellNorm d u v = 1 → pellDTBR d u (-v) (pellDTBR d u v s) = s`
  5. `pellDTBR_inv_neg_unit`: `pellNorm d u v = -1 → pellDTBR d (-u) v (pellDTBR d u v s) = s`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV20

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def pellNorm (d p q : Int) : Int := p * p - d * (q * q)

/-- 1. Exact composition closure inside `DTBR4` for ALL `d, u1, v1, u2, v2 : Int`. -/
theorem pellDTBR_comp_closure (d u1 v1 u2 v2 : Int) (s : DTBR4) :
    pellDTBR d u1 v1 (pellDTBR d u2 v2 s) =
    pellDTBR d (u1 * u2 + d * v1 * v2) (u1 * v2 + v1 * u2) s := by
  simp only [pellDTBR]
  congr 1
  · simp only [Int.mul_add, Int.add_mul]
    have e1 : d * v1 * (v2 * s.l0) = d * v1 * v2 * s.l0 := by ac_rfl
    have e2 : u1 * (d * v2 * s.l1) = d * (u1 * v2) * s.l1 := by ac_rfl
    have e3 : d * v1 * (u2 * s.l1) = d * (v1 * u2) * s.l1 := by ac_rfl
    have e4 : u1 * (u2 * s.l0) = u1 * u2 * s.l0 := by ac_rfl
    rw [e1, e2, e3, e4]
    omega
  · simp only [Int.mul_add, Int.add_mul]
    have e1 : u1 * (v2 * s.l0) = u1 * v2 * s.l0 := by ac_rfl
    have e2 : v1 * (u2 * s.l0) = v1 * u2 * s.l0 := by ac_rfl
    have e3 : u1 * (u2 * s.l1) = u1 * u2 * s.l1 := by ac_rfl
    have e4 : v1 * (d * v2 * s.l1) = d * v1 * v2 * s.l1 := by ac_rfl
    rw [e1, e2, e3, e4]
    omega

/-- 2. Exact pairwise commutativity of `pellDTBR` for ALL `d, u1, v1, u2, v2 : Int`. -/
theorem pellDTBR_comm (d u1 v1 u2 v2 : Int) (s : DTBR4) :
    pellDTBR d u1 v1 (pellDTBR d u2 v2 s) =
    pellDTBR d u2 v2 (pellDTBR d u1 v1 s) := by
  rw [pellDTBR_comp_closure, pellDTBR_comp_closure]
  have h1 : u1 * u2 + d * v1 * v2 = u2 * u1 + d * v2 * v1 := by ac_rfl
  have h2 : u1 * v2 + v1 * u2 = u2 * v1 + v2 * u1 := by ac_rfl
  rw [h1, h2]

/-- 3. Exact identity element `(u, v) = (1, 0)`. -/
theorem pellDTBR_id (d : Int) (s : DTBR4) : pellDTBR d 1 0 s = s := by
  cases s
  simp [pellDTBR]

/-- 4. Exact inverse `(u, -v)` when `u^2 - d*v^2 = +1`. -/
theorem pellDTBR_inv_pos_unit (d u v : Int) (h : pellNorm d u v = 1) (s : DTBR4) :
    pellDTBR d u (-v) (pellDTBR d u v s) = s := by
  rw [pellDTBR_comp_closure]
  have h1 : u * u + d * (-v) * v = 1 := by
    simp only [pellNorm] at h
    have he : d * (-v) * v = -(d * (v * v)) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
    rw [he]
    omega
  have h2 : u * v + (-v) * u = 0 := by
    simp only [Int.neg_mul]
    rw [Int.mul_comm v u]
    omega
  rw [h1, h2]
  exact pellDTBR_id d s

/-- 5. Exact inverse `(-u, v)` when `u^2 - d*v^2 = -1`. -/
theorem pellDTBR_inv_neg_unit (d u v : Int) (h : pellNorm d u v = -1) (s : DTBR4) :
    pellDTBR d (-u) v (pellDTBR d u v s) = s := by
  rw [pellDTBR_comp_closure]
  have h1 : (-u) * u + d * v * v = 1 := by
    simp only [pellNorm] at h
    have he1 : (-u) * u = -(u * u) := Int.neg_mul u u
    have he2 : d * v * v = d * (v * v) := Int.mul_assoc d v v
    rw [he1, he2]
    omega
  have h2 : (-u) * v + v * u = 0 := by
    simp only [Int.neg_mul]
    rw [Int.mul_comm v u]
    omega
  rw [h1, h2]
  exact pellDTBR_id d s

end DTBROrderNV20
