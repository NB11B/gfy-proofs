/-!
# SHADOWS-SPACE-001 (WP 6.52) — Universal Cubic Norm Preservation, Cantor Diagonalization & Gaussian `ℤ[i]` (`dtbr_order_n_v25`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. **Universal Cubic Norm Preservation (`ℚ(∛2)`):**
     `cubicNorm_cubicUnit_preserved`: `∀ s : DTBR4, cubicNorm (cubicUnitDTBR s) = cubicNorm s`!
     (Verified via direct degree-3 polynomial cancellation modulo `x^3 - 2`.)
  2. **Cantor / Gödel Diagonalization Witness (anchoring `UNDECIDED_BUDGET` from inside Lean 4):**
     `cantor_diag_not_surjective`: `∀ f : Nat → (Nat → Bool), ∃ g : Nat → Bool, ∀ n, g ≠ f n`.
  3. **Gaussian Integers `ℤ[i]` (`pellDTBR (-1) 0 1`):**
     - `gaussian_i_norm_is_one`: `pellNorm (-1) 0 1 = 1`
     - `gaussian_i_order4`: `(mul_i^4) s = s` for ALL `s : DTBR4`!
     - `gaussian_i_all_4_distinct`: orbit of `(1, 0)` under `mul_i` has 4 pairwise distinct elements (`C_4`)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV25

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-! ### 1. Universal Cubic Norm Preservation in `ℚ(∛2)` -/

def cubicNorm (a b c : Int) : Int :=
  a * a * a + 2 * (b * b * b) + 4 * (c * c * c) - 6 * (a * b * c)

def cubicUnitDTBR (s : DTBR4) : DTBR4 :=
  ⟨-s.l0 + 2 * s.l2, s.l0 - s.l1, s.l1 - s.l2, s.l3⟩

/-- Exact cubic binomial expansion `(x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3`. -/
private theorem cube_add (x y : Int) :
    (x + y) * (x + y) * (x + y) =
    x * x * x + 3 * (x * x * y) + 3 * (x * y * y) + y * y * y := by
  have hsq : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm y x]
    omega
  rw [hsq]
  simp only [Int.add_mul, Int.mul_add]
  have e1 : 2 * (x * y) * x = 2 * (x * x * y) := by ac_rfl
  have e2 : x * x * y = x * x * y := rfl
  have e3 : 2 * (x * y) * y = 2 * (x * y * y) := by ac_rfl
  have e4 : y * y * x = x * y * y := by ac_rfl
  rw [e1, e3, e4]
  omega

/-- 1. Universal cubic norm preservation for ALL `s : DTBR4`. -/
theorem cubicNorm_cubicUnit_preserved (s : DTBR4) :
    cubicNorm (cubicUnitDTBR s).l0 (cubicUnitDTBR s).l1 (cubicUnitDTBR s).l2 =
    cubicNorm s.l0 s.l1 s.l2 := by
  cases s with | mk a b c l3 =>
  simp only [cubicNorm, cubicUnitDTBR]
  have hc0 : (-a + 2 * c) * (-a + 2 * c) * (-a + 2 * c) =
      -(a * a * a) + 6 * (a * a * c) - 12 * (a * c * c) + 8 * (c * c * c) := by
    rw [cube_add (-a) (2 * c)]
    have t1 : (-a) * (-a) * (-a) = -(a * a * a) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    have t2 : 3 * ((-a) * (-a) * (2 * c)) = 6 * (a * a * c) := by
      simp only [Int.neg_mul_neg]
      have : 3 * (2 : Int) = 6 := by decide
      calc 3 * (a * a * (2 * c)) = (3 * 2) * (a * a * c) := by ac_rfl
        _ = 6 * (a * a * c) := by rw [this]
    have t3 : 3 * ((-a) * (2 * c) * (2 * c)) = -(12 * (a * c * c)) := by
      have : 3 * (2 : Int) * 2 = 12 := by decide
      simp only [Int.neg_mul, Int.mul_neg]
      calc -(3 * (a * (2 * c) * (2 * c))) = -((3 * 2 * 2) * (a * c * c)) := by ac_rfl
        _ = -(12 * (a * c * c)) := by rw [this]
    have t4 : (2 * c) * (2 * c) * (2 * c) = 8 * (c * c * c) := by
      have : (2 : Int) * 2 * 2 = 8 := by decide
      calc (2 * c) * (2 * c) * (2 * c) = (2 * 2 * 2) * (c * c * c) := by ac_rfl
        _ = 8 * (c * c * c) := by rw [this]
    rw [t1, t2, t3, t4]
    omega
  have hc1 : (a - b) * (a - b) * (a - b) =
      a * a * a - 3 * (a * a * b) + 3 * (a * b * b) - b * b * b := by
    have hs : a - b = a + (-b) := by omega
    rw [hs, cube_add a (-b)]
    have t2 : 3 * (a * a * (-b)) = -(3 * (a * a * b)) := by simp only [Int.mul_neg]
    have t3 : 3 * (a * (-b) * (-b)) = 3 * (a * b * b) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    have t4 : (-b) * (-b) * (-b) = -(b * b * b) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [t2, t3, t4]
    omega
  have hc2 : (b - c) * (b - c) * (b - c) =
      b * b * b - 3 * (b * b * c) + 3 * (b * c * c) - c * c * c := by
    have hs : b - c = b + (-c) := by omega
    rw [hs, cube_add b (-c)]
    have t2 : 3 * (b * b * (-c)) = -(3 * (b * b * c)) := by simp only [Int.mul_neg]
    have t3 : 3 * (b * (-c) * (-c)) = 3 * (b * c * c) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    have t4 : (-c) * (-c) * (-c) = -(c * c * c) := by
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [t2, t3, t4]
    omega
  have hcross : (-a + 2 * c) * (a - b) * (b - c) =
      -(a * a * b) + a * a * c + a * b * b + a * b * c - 2 * (a * c * c) - 2 * (b * b * c) + 2 * (b * c * c) := by
    have ha : (-a + 2 * c) * (a - b) = -(a * a) + a * b + 2 * (a * c) - 2 * (b * c) := by
      simp only [Int.add_mul, Int.mul_sub, Int.neg_mul]
      have e1 : 2 * c * a = 2 * (a * c) := by ac_rfl
      have e2 : 2 * c * b = 2 * (b * c) := by ac_rfl
      rw [e1, e2]; omega
    rw [ha]
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.neg_mul]
    have e3 : 2 * (a * c) * b = 2 * (a * b * c) := by ac_rfl
    have e4 : 2 * (a * c) * c = 2 * (a * c * c) := by ac_rfl
    have e5 : 2 * (b * c) * b = 2 * (b * b * c) := by ac_rfl
    have e6 : 2 * (b * c) * c = 2 * (b * c * c) := by ac_rfl
    rw [e3, e4, e5, e6]
    omega
  rw [hc0, hc1, hc2, hcross]
  omega

/-! ### 2. Cantor / Gödel Diagonalization Witness -/

/-- No enumeration `f : Nat → (Nat → Bool)` can capture all binary predicates. -/
theorem cantor_diag_not_surjective (f : Nat → (Nat → Bool)) :
    ∃ g : Nat → Bool, ∀ n : Nat, g ≠ f n := by
  refine ⟨fun n => !(f n n), ?_⟩
  intro n h
  have hn := congrFun h n
  cases hfn : f n n <;> simp [hfn] at hn

/-! ### 3. Gaussian Integers `ℤ[i]` (`pellDTBR (-1) 0 1` = Finite Cyclic Group `C_4`) -/

def pellDTBR (d u v : Int) (s : DTBR4) : DTBR4 :=
  ⟨u * s.l0 + d * v * s.l1, v * s.l0 + u * s.l1, s.l2, s.l3⟩

def pellNorm (d p q : Int) : Int := p * p - d * (q * q)

def mulI (s : DTBR4) : DTBR4 := pellDTBR (-1) 0 1 s

theorem gaussian_i_norm_is_one : pellNorm (-1) 0 1 = 1 := by decide

theorem gaussian_i_order4 (s : DTBR4) : mulI (mulI (mulI (mulI s))) = s := by
  cases s with | mk a b c d =>
  simp only [mulI, pellDTBR]
  congr 1 <;> omega

theorem gaussian_i_all_4_distinct :
    let e0 : DTBR4 := ⟨1, 0, 0, 0⟩
    let e1 := mulI e0
    let e2 := mulI e1
    let e3 := mulI e2
    [e0, e1, e2, e3].Nodup := by
  decide

end DTBROrderNV25
