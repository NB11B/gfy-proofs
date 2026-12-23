import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5IP2HalfCutLB
import Stage5IP2Orthogonality
import Stage5LindseyLemma

/-!
# Stage5RectangleBounds

Exact pure-`Int` **monochromatic** and **ε-biased rectangle size bounds**
for `IP2_k` derived directly from `Stage5LindseyLemma.lindsey_lemma`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. **Monochromatic:** if `|rectSum A B| = |A| · |B|`, then `|A| · |B| ≤ 2^k`.
  2. **ε-biased (`p / q`, `p = q - 2e`):** if `p · |A| · |B| ≤ q · |rectSum A B|`,
     then `p² · |A| · |B| ≤ q² · 2^k` — giving the explicit `Ω(k)` bounded-error /
     randomized communication lower-bound core for `IP2_k`.
  3. **Deterministic protocol lower bound:** covering `2^(2k)` pairs by `M`
     monochromatic rectangles of size `≤ 2^k` forces `2^k ≤ M`.
-/

namespace Stage5RectangleBounds

open Stage5LindseyLemma

/-- Helper: positive cancellation in `Int` (`0 < s → s * u ≤ s * v → u ≤ v`). -/
private theorem le_of_mul_le_mul_left_pos {s u v : Int} (hs : 0 < s) (h : s * u ≤ s * v) :
    u ≤ v := by
  have hd : 0 ≤ s * (v - u) := by
    have : s * (v - u) = s * v - s * u := by grind
    omega
  by_cases huv : u ≤ v
  · exact huv
  · have hneg : v - u < 0 := by omega
    have hmul_neg : s * (v - u) < 0 := Int.mul_neg_of_pos_of_neg hs hneg
    omega

/-- **1. Monochromatic Rectangle Size Bound:**
    Any non-empty monochromatic rectangle `A × B ⊆ {0, 1}^k × {0, 1}^k`
    (satisfying `(rectSum A B)² = (|A| · |B|)²`) has area `|A| · |B| ≤ 2^k`. -/
theorem mono_rect_size_bound (k : Nat) (A B : List (List Bool))
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hlenA : ∀ a ∈ A, a.length = k) (hlenB : ∀ b ∈ B, b.length = k)
    (hposA : 0 < A.length) (hposB : 0 < B.length)
    (hmono : rectSum A B * rectSum A B =
             ((A.length : Int) * (B.length : Int)) * ((A.length : Int) * (B.length : Int))) :
    (A.length : Int) * (B.length : Int) ≤ (2 : Int) ^ k := by
  have hl := lindsey_lemma k A B hndA hndB hlenA hlenB
  rw [hmono] at hl
  have hs_pos : 0 < (A.length : Int) * (B.length : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hposA) (Int.natCast_pos.mpr hposB)
  exact le_of_mul_le_mul_left_pos hs_pos hl

/-- **2. ε-Biased Rectangle Size Bound (pure `Int`, zero floats):**
    For numerator/denominator `p, q : Int` representing bias `1 - 2ε = p / q`,
    if `(p · |A| · |B|)² ≤ (q · rectSum A B)²`, then
    `p² · |A| · |B| ≤ q² · 2^k`. -/
theorem biased_rect_size_bound (k : Nat) (A B : List (List Bool)) (p q : Int)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hlenA : ∀ a ∈ A, a.length = k) (hlenB : ∀ b ∈ B, b.length = k)
    (hposA : 0 < A.length) (hposB : 0 < B.length)
    (hbias : (p * ((A.length : Int) * (B.length : Int))) * (p * ((A.length : Int) * (B.length : Int))) ≤
             (q * rectSum A B) * (q * rectSum A B)) :
    p * p * ((A.length : Int) * (B.length : Int)) ≤ q * q * (2 : Int) ^ k := by
  have hl := lindsey_lemma k A B hndA hndB hlenA hlenB
  have hqq_nn : 0 ≤ q * q := by
    by_cases hq : 0 ≤ q
    · exact Int.mul_nonneg hq hq
    · have hp : 0 ≤ -q := by omega
      have hm := Int.mul_nonneg hp hp
      rwa [Int.neg_mul_neg] at hm
  have hmul : (q * q) * (rectSum A B * rectSum A B) ≤
              (q * q) * ((A.length : Int) * (B.length : Int) * (2 : Int) ^ k) :=
    Int.mul_le_mul_of_nonneg_left hl hqq_nn
  have hrearr1 : (q * rectSum A B) * (q * rectSum A B) = (q * q) * (rectSum A B * rectSum A B) := by grind
  have hrearr2 : (p * ((A.length : Int) * (B.length : Int))) * (p * ((A.length : Int) * (B.length : Int))) =
                 ((A.length : Int) * (B.length : Int)) * (p * p * ((A.length : Int) * (B.length : Int))) := by grind
  have hrearr3 : (q * q) * ((A.length : Int) * (B.length : Int) * (2 : Int) ^ k) =
                 ((A.length : Int) * (B.length : Int)) * (q * q * (2 : Int) ^ k) := by grind
  rw [hrearr1] at hbias
  rw [hrearr2] at hbias
  rw [hrearr3] at hmul
  have hs_pos : 0 < (A.length : Int) * (B.length : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hposA) (Int.natCast_pos.mpr hposB)
  exact le_of_mul_le_mul_left_pos hs_pos (Int.le_trans hbias hmul)

/-- **3. Bounded-Error (`ε = e / q`) Corollary:**
    Setting `p = q - 2 * e` yields `(q - 2e)² · |A| · |B| ≤ q² · 2^k`. -/
theorem ip2_bounded_error_rect_bound (k : Nat) (A B : List (List Bool)) (e q : Int)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hlenA : ∀ a ∈ A, a.length = k) (hlenB : ∀ b ∈ B, b.length = k)
    (hposA : 0 < A.length) (hposB : 0 < B.length)
    (hbias : ((q - 2 * e) * ((A.length : Int) * (B.length : Int))) *
             ((q - 2 * e) * ((A.length : Int) * (B.length : Int))) ≤
             (q * rectSum A B) * (q * rectSum A B)) :
    (q - 2 * e) * (q - 2 * e) * ((A.length : Int) * (B.length : Int)) ≤ q * q * (2 : Int) ^ k :=
  biased_rect_size_bound k A B (q - 2 * e) q hndA hndB hlenA hlenB hposA hposB hbias

/-- **4. Deterministic Protocol Rectangle-Count Lower Bound:**
    If `M` monochromatic rectangles each of area `≤ 2^k` cover all `2^k · 2^k` input pairs,
    then `2^k ≤ M` (requiring at least `k` bits of communication). -/
theorem mono_cover_ge_pow2 (k M : Nat)
    (hcover : 2 ^ k * 2 ^ k ≤ M * 2 ^ k) : 2 ^ k ≤ M := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right hcover hp

/-- Concrete **`k = 4`, `ε = 1/4` (`p = 1, q = 2`)** witness check: `1 · |A| · |B| ≤ 4 · 16 = 64`. -/
theorem biased_bound_k4_eps_quarter :
    (2 - 2 * (1 : Int) / 2) * (2 - 2 * (1 : Int) / 2) * (64 : Int) ≤ (2 * 2) * (2 : Int) ^ 4 := by
  decide

end Stage5RectangleBounds
