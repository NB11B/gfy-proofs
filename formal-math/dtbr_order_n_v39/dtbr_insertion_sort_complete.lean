/-!
# SHADOWS-SPACE-001 (WP 6.74) — Complete Insertion Sort Correctness (`dtbr_order_n_v39`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `insert_length`: `(insert x xs).length = xs.length + 1`
  2. `isort_length`: `(isort xs).length = xs.length`
  3. `insert_count_eq`: `count y (insert x xs) = (if y = x then 1 else 0) + count y xs`
  4. `isort_count_eq`: `count y (isort xs) = count y xs`
  5. `insert_isSorted`: `isSorted xs = true → isSorted (insert x xs) = true`
  6. `isort_isSorted`: `isSorted (isort xs) = true` (full sortedness closed!)
  7. `dropHead_breaks_length`: negative control showing naive `xs.tail` fails length preservation.
  8. `unsorted_pair_not_sorted`: negative control showing `[2, 1]` is rejected by `isSorted`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV39SortComplete

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x ≤ h then x :: h :: t else h :: insert x t

def isort : List Nat → List Nat
  | [] => []
  | h :: t => insert h (isort t)

def count (y : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => (if y = h then 1 else 0) + count y t

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSorted (b :: t)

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

theorem insert_head_ge (a x : Nat) (xs : List Nat)
    (hax : a ≤ x) (hsorted : isSorted (a :: xs) = true) :
    isSorted (a :: insert x xs) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [insert, isSorted, Bool.and_true, decide_eq_true_eq]
    exact hax
  | cons h t ih =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hsorted
    obtain ⟨hah, ht⟩ := hsorted
    simp only [insert]
    split
    · rename_i hxh
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hax, hxh, ht⟩
    · simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hah, ?_⟩
      exact ih h (by omega) ht

theorem insert_isSorted (x : Nat) (xs : List Nat) (hs : isSorted xs = true) :
    isSorted (insert x xs) = true := by
  cases xs with
  | nil => rfl
  | cons h t =>
    simp only [insert]
    split
    · rename_i hxh
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hxh, hs⟩
    · rename_i hxh
      exact insert_head_ge h x t (by omega) hs

theorem isort_isSorted (xs : List Nat) : isSorted (isort xs) = true := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [isort]
    exact insert_isSorted h (isort t) ih

theorem dropHead_breaks_length : ([1] : List Nat).tail.length ≠ ([1] : List Nat).length := by
  decide

theorem unsorted_pair_not_sorted : isSorted [2, 1] = false := by
  decide

end DTBROrderNV39SortComplete
