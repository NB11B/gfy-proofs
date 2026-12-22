/-!
# SHADOWS-SPACE-001 (WP 6.66) — Chinese Remainder Theorem `ℤ/15ℤ ≅ ℤ/3ℤ × ℤ/5ℤ` (`dtbr_order_n_v36`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `crt_3_5_reconstruct_exact`:
       `∀ x : Nat, x < 15 → (6 * (x % 5) + 10 * (x % 3)) % 15 = x`
  2. `crt_3_5_injective`:
       `∀ x y : Nat, x < 15 → y < 15 → x % 3 = y % 3 → x % 5 = y % 5 → x = y`
  3. `crt_noncoprime_4_6_fails`:
       `0 < 24 ∧ 12 < 24 ∧ 0 ≠ 12 ∧ 0 % 4 = 12 % 4 ∧ 0 % 6 = 12 % 6`
       (proves CRT uniqueness fails when `gcd(4, 6) = 2 ≠ 1`!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV36CRT

theorem crt_3_5_reconstruct_exact (x : Nat) (hx : x < 15) :
    (6 * (x % 5) + 10 * (x % 3)) % 15 = x := by
  have hcheck : ∀ n : Nat, n < 15 → (6 * (n % 5) + 10 * (n % 3)) % 15 = n := by decide
  exact hcheck x hx

theorem crt_3_5_injective (x y : Nat) (hx : x < 15) (hy : y < 15)
    (h3 : x % 3 = y % 3) (h5 : x % 5 = y % 5) : x = y := by
  have rx := crt_3_5_reconstruct_exact x hx
  have ry := crt_3_5_reconstruct_exact y hy
  rw [← rx, ← ry, h3, h5]

theorem crt_noncoprime_4_6_fails :
    0 < 24 ∧ 12 < 24 ∧ (0 : Nat) ≠ 12 ∧ 0 % 4 = 12 % 4 ∧ 0 % 6 = 12 % 6 := by decide

end DTBROrderNV36CRT
