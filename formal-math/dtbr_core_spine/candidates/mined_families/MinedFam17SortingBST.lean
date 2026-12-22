import DTBRCore
namespace MinedFam17SortingBST
open DTBRCore
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)
inductive BST where
  | leaf : BST
  | node : BST → Nat → BST → BST
deriving DecidableEq
def insertBST (x : Nat) : BST → BST
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (insertBST x l) v r else if v < x then .node l v (insertBST x r) else .node l v r
def memBST (x : Nat) : BST → Bool
  | .leaf => false
  | .node l v r => x == v || memBST x l || memBST x r

theorem sb_01_insert_len : ∀ x : Nat, ∀ xs : List Nat, (insertSorted x xs).length = xs.length + 1 := by intro x xs; induction xs with | nil => rfl | cons y ys ih => unfold insertSorted; split <;> simp [ih]
theorem sb_02_isort_len : ∀ xs : List Nat, (isort xs).length = xs.length := by intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [isort, sb_01_insert_len, ih, List.length_cons]
theorem sb_03_bst_mem_insert_self : ∀ x : Nat, ∀ t : BST, memBST x (insertBST x t) = true := by
  intro x t
  induction t with
  | leaf => simp [insertBST, memBST]
  | node l v r ihl ihr =>
    by_cases h1 : x < v
    · simp [insertBST, h1, memBST, ihl]
    · by_cases h2 : v < x
      · simp [insertBST, h1, h2, memBST, ihr]
      · have : x = v := by omega
        simp [insertBST, memBST, this]
theorem sb_04_bst_dup_idemp : ∀ x : Nat, ∀ t : BST, insertBST x (insertBST x t) = insertBST x t := by
  intro x t
  induction t with
  | leaf => simp [insertBST]
  | node l v r ihl ihr =>
    by_cases h1 : x < v
    · simp [insertBST, h1, ihl]
    · by_cases h2 : v < x
      · simp [insertBST, h1, h2, ihr]
      · simp [insertBST, h1, h2]
theorem sb_05_isort_case_5 : isort [2, 9] = [2, 9] := by decide
theorem sb_06_isort_case_6 : isort [5, 12, 6] = [5, 6, 12] := by decide
theorem sb_07_isort_case_7 : isort [8, 2, 9, 3] = [2, 3, 8, 9] := by decide
theorem sb_08_isort_case_8 : isort [11, 5, 12, 6, 0] = [0, 5, 6, 11, 12] := by decide
theorem sb_09_isort_case_9 : isort [1, 8, 2, 9, 3, 10] = [1, 2, 3, 8, 9, 10] := by decide
theorem sb_10_isort_case_10 : isort [4, 11] = [4, 11] := by decide
theorem sb_11_isort_case_11 : isort [7, 1, 8] = [1, 7, 8] := by decide
theorem sb_12_isort_case_12 : isort [10, 4, 11, 5] = [4, 5, 10, 11] := by decide
theorem sb_13_isort_case_13 : isort [0, 7, 1, 8, 2] = [0, 1, 2, 7, 8] := by decide
theorem sb_14_isort_case_14 : isort [3, 10, 4, 11, 5, 12] = [3, 4, 5, 10, 11, 12] := by decide
theorem sb_15_isort_case_15 : isort [6, 0] = [0, 6] := by decide
theorem sb_16_isort_case_16 : isort [9, 3, 10] = [3, 9, 10] := by decide
theorem sb_17_isort_case_17 : isort [12, 6, 0, 7] = [0, 6, 7, 12] := by decide
theorem sb_18_isort_case_18 : isort [2, 9, 3, 10, 4] = [2, 3, 4, 9, 10] := by decide
theorem sb_19_isort_case_19 : isort [5, 12, 6, 0, 7, 1] = [0, 1, 5, 6, 7, 12] := by decide
theorem sb_20_isort_case_20 : isort [8, 2] = [2, 8] := by decide
theorem sb_21_isort_case_21 : isort [11, 5, 12] = [5, 11, 12] := by decide
theorem sb_22_isort_case_22 : isort [1, 8, 2, 9] = [1, 2, 8, 9] := by decide
theorem sb_23_isort_case_23 : isort [4, 11, 5, 12, 6] = [4, 5, 6, 11, 12] := by decide
theorem sb_24_isort_case_24 : isort [7, 1, 8, 2, 9, 3] = [1, 2, 3, 7, 8, 9] := by decide
theorem sb_25_isort_case_25 : isort [10, 4] = [4, 10] := by decide
end MinedFam17SortingBST
