/-!
# SHADOWS-SPACE-001 (WP 6.137) — Exact WMC Variable-Order Relabeling Invariance (`dtbr_order_n_v67`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves that **permuting variable elimination order** preserves the exact global denominator
product ceiling identically:
  1. `prodList_swap`: swapping any two adjacent variable prime weights preserves `prodList`.
  2. `prodList_append`: `prodList (xs ++ ys) = prodList xs * prodList ys`.
  3. `prodList_append_comm`: reordering any two disjoint variable blocks leaves `prodList` identical!
  4. `wmc_ceiling_order_invariant`: for any two block orderings `xs ++ ys` and `ys ++ xs`,
     the exact `2 * N * prodList` bit-cost ceiling is strictly identical!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV67RelabelInv

def prodList : List Nat → Nat
  | [] => 1
  | p :: rest => p * prodList rest

theorem prodList_swap (p q : Nat) (rest : List Nat) :
    prodList (p :: q :: rest) = prodList (q :: p :: rest) := by
  simp only [prodList]
  rw [← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc]

theorem prodList_append (xs ys : List Nat) :
    prodList (xs ++ ys) = prodList xs * prodList ys := by
  induction xs with
  | nil => simp [prodList]
  | cons p rest ih =>
    simp only [List.cons_append, prodList, ih, Nat.mul_assoc]

theorem prodList_append_comm (xs ys : List Nat) :
    prodList (xs ++ ys) = prodList (ys ++ xs) := by
  rw [prodList_append, prodList_append, Nat.mul_comm]

theorem wmc_ceiling_order_invariant (N : Nat) (xs ys : List Nat) :
    2 * N * prodList (xs ++ ys) = 2 * N * prodList (ys ++ xs) := by
  rw [prodList_append_comm]

end DTBROrderNV67RelabelInv
