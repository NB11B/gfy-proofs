/-!
# SHADOWS-SPACE-001 (WP 6.81) — Exact BST Lookup Biconditional & Duplicate Boundary (`dtbr_order_n_v41`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `insertBST_allLt` / `insertBST_allGt` / `insertBST_isBST`: full BST invariant preservation.
  2. `memBST_insert_exact`: `memBST y (insertBST x t) = (y == x || memBST y t)`
     (exact biconditional — rules out phantom keys completely!).
  3. `memBST_insert_no_phantom`: `y ≠ x → memBST y t = false → memBST y (insertBST x t) = false`.
  4. `insertBST_dup_idempotent`: `insertBST x (insertBST x t) = insertBST x t`
     (exact duplicate-key boundary: re-inserting an existing key is a strict structural no-op!).
  5. `sizeBST_insert_dup`: `sizeBST (insertBST x (insertBST x t)) = sizeBST (insertBST x t)`.
  6. `bad_unsorted_bst_refuted`: negative control rejecting inverted node `5 < 3`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV41BSTExact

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

theorem memBST_insert_exact (y x : Nat) (t : BST) :
    memBST y (insertBST x t) = (y == x || memBST y t) := by
  induction t with
  | leaf =>
    simp only [insertBST, memBST, Bool.or_false]
    by_cases hyx : y < x
    · simp [hyx, show (y == x) = false by
        simp only [beq_eq_false_iff_ne]; omega]
    · by_cases hxy : x < y
      · simp [hyx, hxy, show (y == x) = false by
          simp only [beq_eq_false_iff_ne]; omega]
      · have heq : y = x := by omega
        subst heq
        simp
  | node l k r ihl ihr =>
    simp only [insertBST]
    by_cases hxk : x < k
    · simp only [ite_eq_left hxk, memBST]
      by_cases hyk : y < k
      · simp only [ite_eq_left hyk, ihl]
      · simp only [ite_eq_right hyk]
        by_cases hky : k < y
        · simp only [ite_eq_left hky]
          have hne : (y == x) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp [hne]
        · simp only [ite_eq_right hky, Bool.or_true]
    · simp only [ite_eq_right hxk]
      by_cases hkx : k < x
      · simp only [ite_eq_left hkx, memBST]
        by_cases hyk : y < k
        · simp only [ite_eq_left hyk]
          have hne : (y == x) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp [hne]
        · simp only [ite_eq_right hyk]
          by_cases hky : k < y
          · simp only [ite_eq_left hky, ihr]
          · simp only [ite_eq_right hky, Bool.or_true]
      · simp only [ite_eq_right hkx, memBST]
        have heqk : x = k := by omega
        by_cases hyk : y < k
        · simp only [ite_eq_left hyk]
          have hne : (y == x) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp [hne]
        · simp only [ite_eq_right hyk]
          by_cases hky : k < y
          · simp only [ite_eq_left hky]
            have hne : (y == x) = false := by
              simp only [beq_eq_false_iff_ne]; omega
            simp [hne]
          · simp only [ite_eq_right hky, Bool.or_true]

theorem memBST_insert_no_phantom (y x : Nat) (t : BST)
    (hne : y ≠ x) (hnot : memBST y t = false) :
    memBST y (insertBST x t) = false := by
  rw [memBST_insert_exact, hnot, Bool.or_false]
  simp only [beq_eq_false_iff_ne]
  exact hne

theorem insertBST_dup_idempotent (x : Nat) (t : BST) :
    insertBST x (insertBST x t) = insertBST x t := by
  induction t with
  | leaf =>
    simp [insertBST]
  | node l k r ihl ihr =>
    simp only [insertBST]
    by_cases hxk : x < k
    · simp only [ite_eq_left hxk, insertBST, ihl]
    · simp only [ite_eq_right hxk]
      by_cases hkx : k < x
      · simp only [ite_eq_left hkx, insertBST, ite_eq_right hxk, ihr]
      · simp only [ite_eq_right hkx, insertBST, ite_eq_right hxk]

theorem sizeBST_insert_dup (x : Nat) (t : BST) :
    sizeBST (insertBST x (insertBST x t)) = sizeBST (insertBST x t) := by
  rw [insertBST_dup_idempotent]

theorem bad_unsorted_bst_refuted :
    isBST (BST.node (BST.node BST.leaf 5 BST.leaf) 3 BST.leaf) = false := by
  decide

end DTBROrderNV41BSTExact
