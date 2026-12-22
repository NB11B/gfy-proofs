/-!
# SHADOWS-SPACE-001 (WP 6.59) — Eisenstein `mulUnit6` Boundary & Quaternions / Euler's Four-Square Identity (`dtbr_order_n_v30`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. **Eisenstein `mulUnit6` Norm Preservation & Non-Unit Boundary:**
     - `eisNorm_mulUnit6_preserved`: `eisNorm (-b) (a + b) = eisNorm a b` universally!
     - `eis_nonunit_scale2_breaks_norm_one`: `eisNorm 2 0 = 4 ∧ eisNorm 2 0 ≠ 1`.
  2. **All 4 Lanes Live — Hamilton Quaternions `ℍ` (`a + bi + cj + dk`) inside `DTBR4`:**
     - `quat_ij_eq_k`, `quat_ji_eq_neg_k`, `quat_noncomm_ij_ne_ji`
     - `quat_conj_mul_eq_norm`: `p * conj(p) = (N(p), 0, 0, 0)` universally!
     - `quat_euler_four_square`: **Euler's Four-Square Identity**
       `qNorm (qMul p q) = qNorm p * qNorm q` universally for ALL `p, q : DTBR4`!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV30

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-! ### 1. Eisenstein `mulUnit6` Norm & Non-Unit Boundary -/

def eisNorm (a b : Int) : Int := a * a - a * b + b * b

/-- Canonical generator `1 + ω` in the `a^2 - ab + b^2` basis: `(a, b) ↦ (a - b, a)`. -/
def mulUnit6 (s : DTBR4) : DTBR4 := ⟨s.l0 - s.l1, s.l0, s.l2, s.l3⟩

theorem eisNorm_mulUnit6_preserved (s : DTBR4) :
    eisNorm (mulUnit6 s).l0 (mulUnit6 s).l1 = eisNorm s.l0 s.l1 := by
  cases s with | mk a b l2 l3 =>
  simp only [eisNorm, mulUnit6]
  have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
    omega
  have h2 : (a - b) * a = a * a - a * b := by
    simp only [Int.sub_mul, Int.mul_comm b a]
  rw [h1, h2]
  omega

theorem eis_nonunit_scale2_breaks_norm_one :
    eisNorm 2 0 = 4 ∧ eisNorm 2 0 ≠ 1 := by decide

/-! ### 2. Hamilton Quaternions `ℍ` inside `DTBR4` (All 4 Lanes Active!) -/

def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.l0 * q.l0 - p.l1 * q.l1 - p.l2 * q.l2 - p.l3 * q.l3,
   p.l0 * q.l1 + p.l1 * q.l0 + p.l2 * q.l3 - p.l3 * q.l2,
   p.l0 * q.l2 - p.l1 * q.l3 + p.l2 * q.l0 + p.l3 * q.l1,
   p.l0 * q.l3 + p.l1 * q.l2 - p.l2 * q.l1 + p.l3 * q.l0⟩

def qConj (p : DTBR4) : DTBR4 := ⟨p.l0, -p.l1, -p.l2, -p.l3⟩

def qNorm (p : DTBR4) : Int :=
  p.l0 * p.l0 + p.l1 * p.l1 + p.l2 * p.l2 + p.l3 * p.l3

def qi : DTBR4 := ⟨0, 1, 0, 0⟩
def qj : DTBR4 := ⟨0, 0, 1, 0⟩
def qk : DTBR4 := ⟨0, 0, 0, 1⟩
def qnk : DTBR4 := ⟨0, 0, 0, -1⟩

theorem quat_ij_eq_k : qMul qi qj = qk := by decide
theorem quat_ji_eq_neg_k : qMul qj qi = qnk := by decide
theorem quat_noncomm_ij_ne_ji : qMul qi qj ≠ qMul qj qi := by decide

theorem quat_conj_mul_eq_norm (p : DTBR4) :
    qMul p (qConj p) = ⟨qNorm p, 0, 0, 0⟩ := by
  cases p with | mk a b c d =>
  simp only [qMul, qConj, qNorm, Int.mul_neg, Int.sub_neg]
  congr 1
  · rw [Int.mul_comm b a, Int.mul_comm d c]; omega
  · rw [Int.mul_comm c a, Int.mul_comm d b]; omega
  · rw [Int.mul_comm d a, Int.mul_comm c b]; omega

private theorem sq4 (x y z w : Int) :
    (x + y + z + w) * (x + y + z + w) =
    x * x + y * y + z * z + w * w +
    2 * (x * y) + 2 * (x * z) + 2 * (x * w) +
    2 * (y * z) + 2 * (y * w) + 2 * (z * w) := by
  have expand_all : ∀ u v : Int, (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
    intro u v
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm v u]
    omega
  rw [expand_all (x + y + z) w, expand_all (x + y) z, expand_all x y]
  simp only [Int.add_mul]
  omega

/-- **Euler's Four-Square Identity** (`qNorm (qMul p q) = qNorm p * qNorm q`) for ALL `p, q : DTBR4`. -/
theorem quat_euler_four_square (p q : DTBR4) :
    qNorm (qMul p q) = qNorm p * qNorm q := by
  cases p with | mk a b c d =>
  cases q with | mk e f g h =>
  simp only [qNorm, qMul]
  have s0 : a * e - b * f - c * g - d * h = a * e + -(b * f) + -(c * g) + -(d * h) := by omega
  have s1 : a * f + b * e + c * h - d * g = a * f + b * e + c * h + -(d * g) := by omega
  have s2 : a * g - b * h + c * e + d * f = a * g + -(b * h) + c * e + d * f := by omega
  have s3 : a * h + b * g - c * f + d * e = a * h + b * g + -(c * f) + d * e := by omega
  rw [s0, s1, s2, s3]
  rw [sq4 (a * e) (-(b * f)) (-(c * g)) (-(d * h))]
  rw [sq4 (a * f) (b * e) (c * h) (-(d * g))]
  rw [sq4 (a * g) (-(b * h)) (c * e) (d * f)]
  rw [sq4 (a * h) (b * g) (-(c * f)) (d * e)]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  simp only [Int.add_mul, Int.mul_add]
  -- Cancel all 12 pairs of cross terms by AC-normalization to canonical lexicographic order
  have c_abef : a * e * (b * f) = a * b * e * f := by ac_rfl
  have c_abef2 : a * f * (b * e) = a * b * e * f := by ac_rfl
  have c_abgh : a * g * (b * h) = a * b * g * h := by ac_rfl
  have c_abgh2 : a * h * (b * g) = a * b * g * h := by ac_rfl
  have c_aceg : a * e * (c * g) = a * c * e * g := by ac_rfl
  have c_aceg2 : a * g * (c * e) = a * c * e * g := by ac_rfl
  have c_acfh : a * f * (c * h) = a * c * f * h := by ac_rfl
  have c_acfh2 : a * h * (c * f) = a * c * f * h := by ac_rfl
  have c_adeh : a * e * (d * h) = a * d * e * h := by ac_rfl
  have c_adeh2 : a * h * (d * e) = a * d * e * h := by ac_rfl
  have c_adfg : a * f * (d * g) = a * d * f * g := by ac_rfl
  have c_adfg2 : a * g * (d * f) = a * d * f * g := by ac_rfl
  have c_bcfg : b * f * (c * g) = b * c * f * g := by ac_rfl
  have c_bcfg2 : b * g * (c * f) = b * c * f * g := by ac_rfl
  have c_bceh : b * e * (c * h) = b * c * e * h := by ac_rfl
  have c_bceh2 : b * h * (c * e) = b * c * e * h := by ac_rfl
  have c_bdfh : b * f * (d * h) = b * d * f * h := by ac_rfl
  have c_bdfh2 : b * h * (d * f) = b * d * f * h := by ac_rfl
  have c_bdeg : b * e * (d * g) = b * d * e * g := by ac_rfl
  have c_bdeg2 : b * g * (d * e) = b * d * e * g := by ac_rfl
  have c_cdgh : c * g * (d * h) = c * d * g * h := by ac_rfl
  have c_cdgh2 : c * h * (d * g) = c * d * g * h := by ac_rfl
  have c_cdef : c * e * (d * f) = c * d * e * f := by ac_rfl
  have c_cdef2 : c * f * (d * e) = c * d * e * f := by ac_rfl
  -- Canonicalize all 16 square terms
  have q_ae : a * e * (a * e) = a * a * (e * e) := by ac_rfl
  have q_af : a * f * (a * f) = a * a * (f * f) := by ac_rfl
  have q_ag : a * g * (a * g) = a * a * (g * g) := by ac_rfl
  have q_ah : a * h * (a * h) = a * a * (h * h) := by ac_rfl
  have q_be : b * e * (b * e) = b * b * (e * e) := by ac_rfl
  have q_bf : b * f * (b * f) = b * b * (f * f) := by ac_rfl
  have q_bg : b * g * (b * g) = b * b * (g * g) := by ac_rfl
  have q_bh : b * h * (b * h) = b * b * (h * h) := by ac_rfl
  have q_ce : c * e * (c * e) = c * c * (e * e) := by ac_rfl
  have q_cf : c * f * (c * f) = c * c * (f * f) := by ac_rfl
  have q_cg : c * g * (c * g) = c * c * (g * g) := by ac_rfl
  have q_ch : c * h * (c * h) = c * c * (h * h) := by ac_rfl
  have q_de : d * e * (d * e) = d * d * (e * e) := by ac_rfl
  have q_df : d * f * (d * f) = d * d * (f * f) := by ac_rfl
  have q_dg : d * g * (d * g) = d * d * (g * g) := by ac_rfl
  have q_dh : d * h * (d * h) = d * d * (h * h) := by ac_rfl
  rw [c_abef, c_abef2, c_abgh, c_abgh2, c_aceg, c_aceg2, c_acfh, c_acfh2,
      c_adeh, c_adeh2, c_adfg, c_adfg2, c_bcfg, c_bcfg2, c_bceh, c_bceh2,
      c_bdfh, c_bdfh2, c_bdeg, c_bdeg2, c_cdgh, c_cdgh2, c_cdef, c_cdef2,
      q_ae, q_af, q_ag, q_ah, q_be, q_bf, q_bg, q_bh,
      q_ce, q_cf, q_cg, q_ch, q_de, q_df, q_dg, q_dh]
  omega

end DTBROrderNV30
