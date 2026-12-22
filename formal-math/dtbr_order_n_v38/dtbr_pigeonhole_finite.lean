/-!
# SHADOWS-SPACE-001 (WP 6.72) — Pigeonhole Principle & Bijection Boundary (`dtbr_order_n_v38`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `pigeonhole_sum_gt_len`: for EVERY finite list `xs : List Nat`, if `xs.sum > xs.length`
     then some pigeonhole holds at least `2` items (`∃ x ∈ xs, 2 ≤ x`)!
  2. `pigeonhole_3_into_2`: no list of length `3` over `{0, 1}` is `Nodup` (3 pigeons in 2 holes!).
  3. `bijection_2_into_2_nodup`: equal-size negative control — `[0, 1]` IS `Nodup` (2 pigeons in 2 holes!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV38PHP

def sumList : List Nat → Nat
  | [] => 0
  | h :: t => h + sumList t

/-- 1. Universal Pigeonhole Principle (averaging form): `sumList xs > xs.length → ∃ x ∈ xs, 2 ≤ x`. -/
theorem pigeonhole_sum_gt_len (xs : List Nat) (h : xs.length < sumList xs) :
    ∃ x ∈ xs, 2 ≤ x := by
  induction xs with
  | nil => simp [sumList] at h
  | cons a t ih =>
    simp only [List.length_cons, sumList] at h
    by_cases ha : 2 ≤ a
    · exact ⟨a, by simp, ha⟩
    · have ht : t.length < sumList t := by omega
      rcases ih ht with ⟨x, hmem, hx⟩
      exact ⟨x, by simp [hmem], hx⟩

/-- 2. Discrete 3-into-2 Pigeonhole: no 3-element list of `Bool` is `Nodup`. -/
theorem pigeonhole_3_into_2 (a b c : Bool) : ¬ [a, b, c].Nodup := by
  cases a <;> cases b <;> cases c <;> decide

/-- 3. Equal-size bijection negative control: 2 pigeons fit in 2 holes with zero collisions. -/
theorem bijection_2_into_2_nodup : [false, true].Nodup := by decide

end DTBROrderNV38PHP
