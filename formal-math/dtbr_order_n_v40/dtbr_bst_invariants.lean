/-!
# SHADOWS-SPACE-001 (WP 6.79) — Binary Search Tree Invariants (`dtbr_order_n_v40`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `insertBST_allLt`: inserting a key `< b` preserves strict upper bound `allLt b`.
  2. `insertBST_allGt`: inserting a key `> b` preserves strict lower bound `allGt b`.
  3. `insertBST_isBST`: `isBST t = true → isBST (insertBST x t) = true`.
  4. `memBST_insert_self`: `memBST x (insertBST x t) = true` (insert soundness).
  5. `memBST_insert_mono`: `memBST y t = true → memBST y (insertBST x t) = true` (no key lost).
  6. `bad_unsorted_bst_refuted`: negative control showing an inverted tree violates `isBST`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV40BST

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

def insertBST (x : Nat) : BST → BST
  | BST.leaf => BST.node BST.leaf x BST.leaf
  | BST.node l k r =>
    if x < k then BST.node (insertBST x l) k r
    else if k < x then BST.node l k (insertBST x r)
    else BST.node l k r

def memBST (x : Nat) : BST → Bool
  | BST.leaf => false
  | BST.node l k r =>
    if x < k then memBST x l
    else if k < x then memBST x r
    else true

theorem insertBST_allLt (b x : Nat) (t : BST) (hxb : x < b) (ht : allLt b t = true) :
    allLt b (insertBST x t) = true := by
  induction t with
  | leaf =>
    simp [insertBST, allLt, hxb]
  | node l k r ihl ihr =>
    simp only [allLt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hkb, hl⟩, hr⟩ := ht
    simp only [insertBST]
    split
    · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hkb, ihl hl⟩, hr⟩
    · split
      · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hkb, hl⟩, ihr hr⟩
      · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hkb, hl⟩, hr⟩

theorem insertBST_allGt (b x : Nat) (t : BST) (hbx : b < x) (ht : allGt b t = true) :
    allGt b (insertBST x t) = true := by
  induction t with
  | leaf =>
    simp [insertBST, allGt, hbx]
  | node l k r ihl ihr =>
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hbk, hl⟩, hr⟩ := ht
    simp only [insertBST]
    split
    · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hbk, ihl hl⟩, hr⟩
    · split
      · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hbk, hl⟩, ihr hr⟩
      · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hbk, hl⟩, hr⟩

theorem insertBST_isBST (x : Nat) (t : BST) (ht : isBST t = true) :
    isBST (insertBST x t) = true := by
  induction t with
  | leaf =>
    simp [insertBST, isBST, allLt, allGt]
  | node l k r ihl ihr =>
    simp only [isBST, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hl_lt, hr_gt⟩, hl_bst⟩, hr_bst⟩ := ht
    simp only [insertBST]
    split
    · rename_i hxk
      simp only [isBST, Bool.and_eq_true]
      exact ⟨⟨⟨insertBST_allLt k x l hxk hl_lt, hr_gt⟩, ihl hl_bst⟩, hr_bst⟩
    · split
      · rename_i _ hkx
        simp only [isBST, Bool.and_eq_true]
        exact ⟨⟨⟨hl_lt, insertBST_allGt k x r hkx hr_gt⟩, hl_bst⟩, ihr hr_bst⟩
      · simp only [isBST, Bool.and_eq_true]
        exact ⟨⟨⟨hl_lt, hr_gt⟩, hl_bst⟩, hr_bst⟩

theorem memBST_insert_self (x : Nat) (t : BST) : memBST x (insertBST x t) = true := by
  induction t with
  | leaf =>
    simp [insertBST, memBST]
  | node l k r ihl ihr =>
    simp only [insertBST]
    split
    · rename_i hxk
      simp [memBST, hxk, ihl]
    · split
      · rename_i hnx hkx
        simp [memBST, hnx, hkx, ihr]
      · rename_i hnx hny
        simp [memBST, hnx, hny]

theorem memBST_insert_mono (y x : Nat) (t : BST) (hy : memBST y t = true) :
    memBST y (insertBST x t) = true := by
  induction t with
  | leaf =>
    simp [memBST] at hy
  | node l k r ihl ihr =>
    simp only [insertBST]
    by_cases hxk : x < k
    · simp only [ite_eq_left hxk, memBST]
      simp only [memBST] at hy
      split at hy
      · rename_i hyk; simp only [ite_eq_left hyk]; exact ihl hy
      · rename_i hnyk
        simp only [ite_eq_right hnyk]
        split at hy
        · rename_i hky; simp only [ite_eq_left hky]; exact hy
        · rename_i hnky; simp only [ite_eq_right hnky]
    · simp only [ite_eq_right hxk]
      by_cases hkx : k < x
      · simp only [ite_eq_left hkx, memBST]
        simp only [memBST] at hy
        split at hy
        · rename_i hyk; simp only [ite_eq_left hyk]; exact hy
        · rename_i hnyk
          simp only [ite_eq_right hnyk]
          split at hy
          · rename_i hky; simp only [ite_eq_left hky]; exact ihr hy
          · rename_i hnky; simp only [ite_eq_right hnky]
      · simp only [ite_eq_right hkx]
        exact hy

theorem bad_unsorted_bst_refuted :
    isBST (BST.node (BST.node BST.leaf 5 BST.leaf) 3 BST.leaf) = false := by
  decide

end DTBROrderNV40BST
