/-!
# SHADOWS-SPACE-001 (WP 6.71) — Sorting Invariants: Insertion Sort (`dtbr_order_n_v38`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `insert_length`: `(insert x xs).length = xs.length + 1`
  2. `isort_length`: `(isort xs).length = xs.length` (length conservation!)
  3. `insert_count_eq`: `count y (insert x xs) = (if y = x then 1 else 0) + count y xs`
  4. `isort_count_eq`: `count y (isort xs) = count y xs` (exact permutation / multiset invariant!)
  5. `dropHead_breaks_length`: negative control showing naive `xs.tail` fails length preservation on `[1]`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV38Sort

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x ≤ h then x :: h :: t else h :: insert x t

def isort : List Nat → List Nat
  | [] => []
  | h :: t => insert h (isort t)

def count (y : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => (if y = h then 1 else 0) + count y t

theorem insert_length (x : Nat) (xs : List Nat) : (insert x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [insert]
    split
    · simp
    · simp [ih]

theorem isort_length (xs : List Nat) : (isort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [isort, insert_length, ih, List.length_cons]

theorem insert_count_eq (y x : Nat) (xs : List Nat) :
    count y (insert x xs) = (if y = x then 1 else 0) + count y xs := by
  induction xs with
  | nil => simp [insert, count]
  | cons h t ih =>
    simp only [insert]
    split
    · simp [count]
    · simp only [count, ih]; omega

theorem isort_count_eq (y : Nat) (xs : List Nat) : count y (isort xs) = count y xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [isort, insert_count_eq, ih, count]

theorem dropHead_breaks_length : ([1] : List Nat).tail.length ≠ ([1] : List Nat).length := by
  decide

end DTBROrderNV38Sort
