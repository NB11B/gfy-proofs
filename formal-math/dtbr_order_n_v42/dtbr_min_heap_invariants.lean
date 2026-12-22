/-!
# SHADOWS-SPACE-001 (WP 6.84) — Binary Min-Heap Invariants (`dtbr_order_n_v42`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `allGe_trans`: transitivity of `allGe` lower-bound invariant across subtrees.
  2. `heapMerge_allGe`: merging preserves any common lower bound `b`.
  3. `heapMerge_isMinHeap`: merging two valid min-heaps yields a valid min-heap!
  4. `heapInsert_isMinHeap`: inserting any key preserves `isMinHeap`!
  5. `heapRoot_le_all`: the root key of a valid min-heap is `≤` every key in the heap.
  6. `bad_max_heap_refuted`: negative control rejecting an inverted parent-child pair (`5` above `2`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV42MinHeap

inductive Heap where
  | empty
  | node (k : Nat) (l : Heap) (r : Heap)
  deriving DecidableEq, Repr

def allGe (b : Nat) : Heap → Bool
  | Heap.empty => true
  | Heap.node k l r => decide (b ≤ k) && allGe b l && allGe b r

def isMinHeap : Heap → Bool
  | Heap.empty => true
  | Heap.node k l r => allGe k l && allGe k r && isMinHeap l && isMinHeap r

def heapMerge : Heap → Heap → Heap
  | Heap.empty, h => h
  | h, Heap.empty => h
  | Heap.node k1 l1 r1, Heap.node k2 l2 r2 =>
    if k1 ≤ k2 then
      Heap.node k1 r1 (heapMerge l1 (Heap.node k2 l2 r2))
    else
      Heap.node k2 r2 (heapMerge (Heap.node k1 l1 r1) l2)

def heapInsert (x : Nat) (h : Heap) : Heap :=
  heapMerge (Heap.node x Heap.empty Heap.empty) h

def heapRoot : Heap → Option Nat
  | Heap.empty => none
  | Heap.node k _ _ => some k

theorem allGe_mono (a b : Nat) (h : Heap) (hab : a ≤ b) (hb : allGe b h = true) :
    allGe a h = true := by
  induction h with
  | empty => rfl
  | node k l r ihl ihr =>
    simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    obtain ⟨⟨hbk, hl⟩, hr⟩ := hb
    exact ⟨⟨by omega, ihl hl⟩, ihr hr⟩

theorem heapMerge_allGe (b : Nat) (h1 h2 : Heap)
    (h1g : allGe b h1 = true) (h2g : allGe b h2 = true) :
    allGe b (heapMerge h1 h2) = true := by
  induction h1 generalizing h2 with
  | empty => simpa [heapMerge] using h2g
  | node k1 l1 r1 ihl1 ihr1 =>
    induction h2 with
    | empty => simpa [heapMerge] using h1g
    | node k2 l2 r2 ihl2 ihr2 =>
      simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at h1g h2g
      obtain ⟨⟨hbk1, hl1⟩, hr1⟩ := h1g
      obtain ⟨⟨hbk2, hl2⟩, hr2⟩ := h2g
      simp only [heapMerge]
      split
      · simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hbk1, hr1⟩, ?_⟩
        exact ihl1 (Heap.node k2 l2 r2) hl1 (by
          simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hbk2, hl2⟩, hr2⟩)
      · simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hbk2, hr2⟩, ?_⟩
        exact ihl2 hl2

theorem heapMerge_isMinHeap (h1 h2 : Heap)
    (hm1 : isMinHeap h1 = true) (hm2 : isMinHeap h2 = true) :
    isMinHeap (heapMerge h1 h2) = true := by
  induction h1 generalizing h2 with
  | empty => simpa [heapMerge] using hm2
  | node k1 l1 r1 ihl1 ihr1 =>
    induction h2 with
    | empty => simpa [heapMerge] using hm1
    | node k2 l2 r2 ihl2 ihr2 =>
      simp only [isMinHeap, Bool.and_eq_true] at hm1 hm2
      obtain ⟨⟨⟨hl1g, hr1g⟩, hl1m⟩, hr1m⟩ := hm1
      obtain ⟨⟨⟨hl2g, hr2g⟩, hl2m⟩, hr2m⟩ := hm2
      simp only [heapMerge]
      split
      · rename_i hle
        simp only [isMinHeap, Bool.and_eq_true]
        have h2_ge_k1 : allGe k1 (Heap.node k2 l2 r2) = true := by
          simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hle, allGe_mono k1 k2 l2 hle hl2g⟩, allGe_mono k1 k2 r2 hle hr2g⟩
        refine ⟨⟨⟨hr1g, heapMerge_allGe k1 l1 (Heap.node k2 l2 r2) hl1g h2_ge_k1⟩, hr1m⟩, ?_⟩
        exact ihl1 (Heap.node k2 l2 r2) hl1m (by
          simp only [isMinHeap, Bool.and_eq_true]
          exact ⟨⟨⟨hl2g, hr2g⟩, hl2m⟩, hr2m⟩)
      · rename_i hgt
        have hle2 : k2 ≤ k1 := by omega
        simp only [isMinHeap, Bool.and_eq_true]
        have h1_ge_k2 : allGe k2 (Heap.node k1 l1 r1) = true := by
          simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hle2, allGe_mono k2 k1 l1 hle2 hl1g⟩, allGe_mono k2 k1 r1 hle2 hr1g⟩
        refine ⟨⟨⟨hr2g, heapMerge_allGe k2 (Heap.node k1 l1 r1) l2 h1_ge_k2 hl2g⟩, hr2m⟩, ?_⟩
        exact ihl2 hl2m

theorem heapInsert_isMinHeap (x : Nat) (h : Heap) (hm : isMinHeap h = true) :
    isMinHeap (heapInsert x h) = true := by
  exact heapMerge_isMinHeap (Heap.node x Heap.empty Heap.empty) h rfl hm

theorem heapRoot_le_all (h : Heap) (k : Nat)
    (hm : isMinHeap h = true) (hr : heapRoot h = some k) :
    allGe k h = true := by
  cases h with
  | empty => simp [heapRoot] at hr
  | node v l r =>
    simp only [heapRoot, Option.some.injEq] at hr
    subst hr
    simp only [isMinHeap, Bool.and_eq_true] at hm
    obtain ⟨⟨⟨hl, hr'⟩, _⟩, _⟩ := hm
    simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hl⟩, hr'⟩

theorem bad_max_heap_refuted :
    isMinHeap (Heap.node 5 (Heap.node 2 Heap.empty Heap.empty) Heap.empty) = false := by
  decide

end DTBROrderNV42MinHeap
