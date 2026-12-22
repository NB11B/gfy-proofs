/-!
# SHADOWS-SPACE-001 (WP 6.83) — Cross-Stratum Bridge: BST → `isSorted (inorder t)` (`dtbr_order_n_v42`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `inorder_length_eq_size`: `(inorder t).length = sizeBST t`.
  2. `isSorted_append_pivot`: if `xs` and `ys` are sorted, all elements of `xs` are `< k`,
     and all elements of `ys` are `> k`, then `isSorted (xs ++ k :: ys) = true`.
  3. `allLt_imp_listAllLt` & `allGt_imp_listAllGt`: tree bounds transfer directly to `inorder t`.
  4. `bst_inorder_isSorted`: `isBST t = true → isSorted (inorder t) = true`
     (bridges `dtbr_bst_lookup_exact.lean` directly to `dtbr_insertion_sort_complete.lean`!).
  5. `inverted_bst_inorder_unsorted`: negative control showing inverted BST produces unsorted list.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV42BSTSorted

inductive BST where
  | leaf
  | node (l : BST) (k : Nat) (r : BST)
  deriving DecidableEq, Repr

def allLt (b : Nat) : BST → Bool
  | BST.leaf => true
  | BST.node l k r => decide (k < b) && allLt b l && allLt b r

def allGt (b : Nat) : BST → Bool
  | BST.leaf => true
  | BST.node l k r => decide (b < k) && allGt b l && allGt b r

def isBST : BST → Bool
  | BST.leaf => true
  | BST.node l k r => allLt k l && allGt k r && isBST l && isBST r

def sizeBST : BST → Nat
  | BST.leaf => 0
  | BST.node l _ r => sizeBST l + 1 + sizeBST r

def inorder : BST → List Nat
  | BST.leaf => []
  | BST.node l k r => inorder l ++ k :: inorder r

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSorted (b :: t)

def listAllLt (b : Nat) : List Nat → Bool
  | [] => true
  | h :: t => decide (h < b) && listAllLt b t

def listAllGt (b : Nat) : List Nat → Bool
  | [] => true
  | h :: t => decide (b < h) && listAllGt b t

theorem inorder_length_eq_size (t : BST) : (inorder t).length = sizeBST t := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr =>
    simp only [inorder, sizeBST, List.length_append, List.length_cons, ihl, ihr]
    omega

theorem listAllLt_append (b : Nat) (xs ys : List Nat) :
    listAllLt b (xs ++ ys) = (listAllLt b xs && listAllLt b ys) := by
  induction xs with
  | nil => simp [listAllLt]
  | cons h t ih => simp only [List.cons_append, listAllLt, ih, Bool.and_assoc]

theorem listAllGt_append (b : Nat) (xs ys : List Nat) :
    listAllGt b (xs ++ ys) = (listAllGt b xs && listAllGt b ys) := by
  induction xs with
  | nil => simp [listAllGt]
  | cons h t ih => simp only [List.cons_append, listAllGt, ih, Bool.and_assoc]

theorem allLt_imp_listAllLt (b : Nat) (t : BST) (h : allLt b t = true) :
    listAllLt b (inorder t) = true := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr =>
    simp only [allLt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hkb, hl⟩, hr⟩ := h
    simp only [inorder, listAllLt_append, listAllLt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ihl hl, hkb, ihr hr⟩

theorem allGt_imp_listAllGt (b : Nat) (t : BST) (h : allGt b t = true) :
    listAllGt b (inorder t) = true := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr =>
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbk, hl⟩, hr⟩ := h
    simp only [inorder, listAllGt_append, listAllGt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ihl hl, hbk, ihr hr⟩

theorem isSorted_cons_gt (k : Nat) (ys : List Nat)
    (hys : isSorted ys = true) (hgt : listAllGt k ys = true) :
    isSorted (k :: ys) = true := by
  cases ys with
  | nil => rfl
  | cons y yt =>
    simp only [listAllGt, Bool.and_eq_true, decide_eq_true_eq] at hgt
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hys⟩

theorem isSorted_append_pivot (k : Nat) (xs ys : List Nat)
    (hxs : isSorted xs = true) (hys : isSorted ys = true)
    (hlt : listAllLt k xs = true) (hgt : listAllGt k ys = true) :
    isSorted (xs ++ k :: ys) = true := by
  induction xs with
  | nil =>
    exact isSorted_cons_gt k ys hys hgt
  | cons x xt ih =>
    simp only [listAllLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    obtain ⟨hxk, hlt_t⟩ := hlt
    cases xt with
    | nil =>
      simp only [List.cons_append, List.nil_append, isSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, isSorted_cons_gt k ys hys hgt⟩
    | cons x2 xt2 =>
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
      obtain ⟨hxx2, hs_rest⟩ := hxs
      simp only [List.cons_append, isSorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hxx2, ih hs_rest hlt_t⟩

theorem bst_inorder_isSorted (t : BST) (h : isBST t = true) :
    isSorted (inorder t) = true := by
  induction t with
  | leaf => rfl
  | node l k r ihl ihr =>
    simp only [isBST, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hl_lt, hr_gt⟩, hl_bst⟩, hr_bst⟩ := h
    simp only [inorder]
    exact isSorted_append_pivot k (inorder l) (inorder r)
      (ihl hl_bst) (ihr hr_bst)
      (allLt_imp_listAllLt k l hl_lt) (allGt_imp_listAllGt k r hr_gt)

theorem inverted_bst_inorder_unsorted :
    isSorted (inorder (BST.node (BST.node BST.leaf 5 BST.leaf) 3 BST.leaf)) = false := by
  decide

end DTBROrderNV42BSTSorted
