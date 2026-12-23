import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5IP2HalfCutLB
import Stage5IP2Orthogonality
import Stage5LindseyLemma
import Stage5RectangleBounds

/-!
# Stage5BoundedErrorCoverLB

Closes the exact pure-`Int` **bounded-error / randomized `Ω(k)` communication
lower bound** for `IP2_k` by composing `Stage5RectangleBounds.ip2_bounded_error_rect_bound`
across any cover `rs` of `{0, 1}^k × {0, 1}^k` by `M = rs.length` `ε`-biased rectangles:

  `(q - 2e)² · 2^k ≤ q² · M`

And for any `c`-bit protocol (`M ≤ 2^c`):

  `(q - 2e)² · 2^k ≤ q² · 2^c`

Zero Mathlib, zero floats, zero rationals, zero `sorry`.
-/

namespace Stage5BoundedErrorCoverLB

open Stage5LindseyLemma Stage5RectangleBounds

/-- A combinatorial rectangle `A × B` over `{0, 1}^k × {0, 1}^k`. -/
abbrev Rect := List (List Bool) × List (List Bool)

/-- Area `|A| · |B|` in exact `Int`. -/
def rectArea (r : Rect) : Int := (r.1.length : Int) * (r.2.length : Int)

/-- Sum of areas across a cover `rs : List Rect`. -/
def sumArea : List Rect → Int
  | [] => 0
  | r :: rest => rectArea r + sumArea rest

/-- Exact `ε = e / q` biased rectangle validity predicate (pure `Int`). -/
def isBiasedRect (k : Nat) (e q : Int) (r : Rect) : Prop :=
  r.1.Nodup ∧ r.2.Nodup ∧
  (∀ a ∈ r.1, a.length = k) ∧ (∀ b ∈ r.2, b.length = k) ∧
  0 < r.1.length ∧ 0 < r.2.length ∧
  ((q - 2 * e) * rectArea r) * ((q - 2 * e) * rectArea r) ≤
    (q * rectSum r.1 r.2) * (q * rectSum r.1 r.2)

/-- Summing `ip2_bounded_error_rect_bound` over every rectangle in a valid cover `rs`. -/
theorem sum_area_bounded_by_cover (k : Nat) (e q : Int) (rs : List Rect)
    (hvalid : ∀ r ∈ rs, isBiasedRect k e q r) :
    (q - 2 * e) * (q - 2 * e) * sumArea rs ≤ (rs.length : Int) * (q * q * (2 : Int) ^ k) := by
  induction rs with
  | nil => simp [sumArea]
  | cons r rest ih =>
    have hr := hvalid r List.mem_cons_self
    rcases hr with ⟨hndA, hndB, hlenA, hlenB, hposA, hposB, hbias⟩
    have hrect : (q - 2 * e) * (q - 2 * e) * rectArea r ≤ q * q * (2 : Int) ^ k :=
      ip2_bounded_error_rect_bound k r.1 r.2 e q hndA hndB hlenA hlenB hposA hposB hbias
    have hrest := ih (fun x hx => hvalid x (List.mem_cons_of_mem r hx))
    simp only [sumArea, List.length_cons]
    have hmul_add : (q - 2 * e) * (q - 2 * e) * (rectArea r + sumArea rest) =
        (q - 2 * e) * (q - 2 * e) * rectArea r + (q - 2 * e) * (q - 2 * e) * sumArea rest := by
      grind
    rw [hmul_add]
    have hlen_mul : ((rest.length + 1 : Nat) : Int) * (q * q * (2 : Int) ^ k) =
        q * q * (2 : Int) ^ k + (rest.length : Int) * (q * q * (2 : Int) ^ k) := by
      grind
    rw [hlen_mul]
    omega

/-- Helper: positive cancellation in `Int`. -/
private theorem le_of_mul_le_mul_right_pos {s u v : Int} (hs : 0 < s) (h : u * s ≤ v * s) :
    u ≤ v := by
  have h' : s * u ≤ s * v := by grind
  have hd : 0 ≤ s * (v - u) := by
    have : s * (v - u) = s * v - s * u := by grind
    omega
  by_cases huv : u ≤ v
  · exact huv
  · have hneg : v - u < 0 := by omega
    have hmul_neg : s * (v - u) < 0 := Int.mul_neg_of_pos_of_neg hs hneg
    omega

/-- **Bounded-Error Protocol Cover Lower Bound (Pure `Int`, Zero Floats):**
    If `rs` is a cover of `{0, 1}^k × {0, 1}^k` (`2^k · 2^k ≤ sumArea rs`) by `ε = e/q`
    biased rectangles, then:
      `(q - 2e)² · 2^k ≤ q² · |rs|`. -/
theorem ip2_bounded_error_cover_lb (k : Nat) (e q : Int) (rs : List Rect)
    (hvalid : ∀ r ∈ rs, isBiasedRect k e q r)
    (hcover : (2 : Int) ^ k * (2 : Int) ^ k ≤ sumArea rs) :
    (q - 2 * e) * (q - 2 * e) * (2 : Int) ^ k ≤ q * q * (rs.length : Int) := by
  have hsum := sum_area_bounded_by_cover k e q rs hvalid
  have hp2_nn : 0 ≤ (q - 2 * e) * (q - 2 * e) := by
    by_cases hp : 0 ≤ q - 2 * e
    · exact Int.mul_nonneg hp hp
    · have hneg : 0 ≤ -(q - 2 * e) := by omega
      have hm := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul_neg] at hm
  have hlow : (q - 2 * e) * (q - 2 * e) * ((2 : Int) ^ k * (2 : Int) ^ k) ≤
      (q - 2 * e) * (q - 2 * e) * sumArea rs :=
    Int.mul_le_mul_of_nonneg_left hcover hp2_nn
  have hcomb := Int.le_trans hlow hsum
  have hl : (q - 2 * e) * (q - 2 * e) * ((2 : Int) ^ k * (2 : Int) ^ k) =
      ((q - 2 * e) * (q - 2 * e) * (2 : Int) ^ k) * (2 : Int) ^ k := by grind
  have hr : (rs.length : Int) * (q * q * (2 : Int) ^ k) =
      (q * q * (rs.length : Int)) * (2 : Int) ^ k := by grind
  rw [hl, hr] at hcomb
  have hpos : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)
  exact le_of_mul_le_mul_right_pos hpos hcomb

/-- **Explicit `c`-Bit Randomized Communication Lower Bound (`Ω(k)`):**
    If a `c`-bit bounded-error protocol induces at most `2^c` `ε`-biased rectangles
    covering `{0, 1}^k × {0, 1}^k`, then `(q - 2e)² · 2^k ≤ q² · 2^c`. -/
theorem ip2_comm_bits_lb (k c : Nat) (e q : Int) (rs : List Rect)
    (hvalid : ∀ r ∈ rs, isBiasedRect k e q r)
    (hcover : (2 : Int) ^ k * (2 : Int) ^ k ≤ sumArea rs)
    (hbits : rs.length ≤ 2 ^ c) :
    (q - 2 * e) * (q - 2 * e) * (2 : Int) ^ k ≤ q * q * (2 : Int) ^ c := by
  have hlb := ip2_bounded_error_cover_lb k e q rs hvalid hcover
  have hqq_nn : 0 ≤ q * q := by
    by_cases hq : 0 ≤ q
    · exact Int.mul_nonneg hq hq
    · have hneg : 0 ≤ -q := by omega
      have hm := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul_neg] at hm
  have hcast : (rs.length : Int) ≤ (2 : Int) ^ c := by
    have : ((rs.length : Nat) : Int) ≤ ((2 ^ c : Nat) : Int) := Int.ofNat_le.mpr hbits
    simpa [Int.natCast_pow] using this
  have hmul : q * q * (rs.length : Int) ≤ q * q * (2 : Int) ^ c :=
    Int.mul_le_mul_of_nonneg_left hcast hqq_nn
  exact Int.le_trans hlb hmul

/-- Non-trivial `ε = 1/4` (`e = 1, q = 4`, so `p = 2, p/q = 1/2`) sweep across **`k ∈ {4, 8, 12}`**:
    forces **`4 ≤ M4`**, **`64 ≤ M8`**, **`1024 ≤ M12`**! -/
theorem ip2_bias_half_sweep_k4_k8_k12 (M4 M8 M12 : Nat)
    (h4 : (4 - 2 * (1 : Int)) * (4 - 2 * 1) * (2 : Int) ^ 4 ≤ 4 * 4 * (M4 : Int))
    (h8 : (4 - 2 * (1 : Int)) * (4 - 2 * 1) * (2 : Int) ^ 8 ≤ 4 * 4 * (M8 : Int))
    (h12 : (4 - 2 * (1 : Int)) * (4 - 2 * 1) * (2 : Int) ^ 12 ≤ 4 * 4 * (M12 : Int)) :
    4 ≤ M4 ∧ 64 ≤ M8 ∧ 1024 ≤ M12 := by
  exact ⟨by omega, by omega, by omega⟩

end Stage5BoundedErrorCoverLB
