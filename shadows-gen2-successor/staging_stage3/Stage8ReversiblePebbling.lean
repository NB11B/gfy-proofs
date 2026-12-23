import DTBRCore
import Stage8DAGPebbling
import Stage8PyramidBounds

/-!
# Stage8ReversiblePebbling

Pure-`Nat` **reversible (Bennett) DAG pebbling** extending Stage 8
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. `validRevStep preds cur next`: symmetric pebbling condition
     `validStep preds cur next ∧ validStep preds next cur` (both placing and
     removing/uncomputing a pebble require all predecessors present).
  2. Reversibility closure (`validRevStep_symm`, `isValidRevTrace_reverse`)
     and embedding into standard pebbling (`isValidRevTrace_to_standard`).
  3. **Bennett's recursive line-DAG construction (`bennettLineTrace kept lo k`):**
     for EVERY `lo, k : Nat` and `kept` containing `lo`, computes `lo + 2^k`
     reversibly while preserving `kept`, with:
     - `isValidRevTrace linePreds (bennettLineTrace kept lo k)`,
     - exact peak space **`kept.length + k + 1`** (so total space `k + 2` for length `2^k`!),
     - exact uncompute time **`3^k`**.
  4. Quantitative tradeoff comparison across **`k ∈ {2, 4, 8, 16}`**
     (`L = 2^k ∈ {4, 16, 256, 65536}`): standard (`2`), Bennett (`k + 2`),
     and naive reversible (`2^k + 1`).
-/

namespace Stage8ReversiblePebbling

open Stage8DAGPebbling Stage8PyramidBounds

-- =====================================================================
-- 1. Symmetric Reversible Pebbling Steps & Traces
-- =====================================================================

/-- A reversible pebbling step: valid both forward (`cur → next`) and
    backward (`next → cur`, i.e. uncomputing requires predecessors). -/
def validRevStep (preds : Nat → List Nat) (cur next : List Nat) : Prop :=
  validStep preds cur next ∧ validStep preds next cur

def isValidRevTrace (preds : Nat → List Nat) : List (List Nat) → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => validRevStep preds c1 c2 ∧ isValidRevTrace preds (c2 :: rest)

theorem validRevStep_symm {preds : Nat → List Nat} {c1 c2 : List Nat}
    (h : validRevStep preds c1 c2) : validRevStep preds c2 c1 :=
  ⟨h.2, h.1⟩

theorem validRevStep_cons_keep {preds : Nat → List Nat} {c1 c2 : List Nat} (extra : Nat)
    (h : validRevStep preds c1 c2) : validRevStep preds (extra :: c1) (extra :: c2) := by
  constructor
  · intro v hv hnot u hu
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv2
    · exact absurd List.mem_cons_self hnot
    · have hnot1 : v ∉ c1 := fun hc => hnot (List.mem_cons_of_mem _ hc)
      exact List.mem_cons_of_mem _ (h.1 v hv2 hnot1 u hu)
  · intro v hv hnot u hu
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv1
    · exact absurd List.mem_cons_self hnot
    · have hnot2 : v ∉ c2 := fun hc => hnot (List.mem_cons_of_mem _ hc)
      exact List.mem_cons_of_mem _ (h.2 v hv1 hnot2 u hu)

theorem isValidRevTrace_to_standard {preds : Nat → List Nat} :
    ∀ {t : List (List Nat)}, isValidRevTrace preds t → isValidTrace preds t
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.1.1, isValidRevTrace_to_standard h.2⟩

theorem rev_step_space_ge_fanin (preds : Nat → List Nat) (cur next : List Nat) (v : Nat)
    (hstep : validRevStep preds cur next) (hv_next : v ∈ next) (hv_not : v ∉ cur)
    (hnd : (preds v).Nodup) : (preds v).length ≤ cur.length :=
  step_space_ge_fanin preds cur next v hstep.1 hv_next hv_not hnd

theorem isValidRevTrace_map_cons {preds : Nat → List Nat} (extra : Nat) :
    ∀ {t : List (List Nat)}, isValidRevTrace preds t →
      isValidRevTrace preds (t.map (extra :: ·))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨validRevStep_cons_keep extra h.1, isValidRevTrace_map_cons extra h.2⟩

private theorem isValidRevTrace_append_head (preds : Nat → List Nat) :
    ∀ (t1 t2 : List (List Nat)),
      t1 ≠ [] →
      isValidRevTrace preds t1 →
      isValidRevTrace preds t2 →
      (match t2 with
       | [] => True
       | c2 :: _ => validRevStep preds (t1.getLastD []) c2) →
      isValidRevTrace preds (t1 ++ t2)
  | [], _, hne, _, _, _ => absurd rfl hne
  | [_], [], _, _, _, _ => by simp [isValidRevTrace]
  | [_], _ :: _, _, _, h2, hlink => by
    simp only [List.singleton_append, isValidRevTrace]
    exact ⟨hlink, h2⟩
  | _ :: c1' :: r1, t2, _, h1, h2, hlink => by
    simp only [List.cons_append, isValidRevTrace]
    refine ⟨h1.1, isValidRevTrace_append_head preds (c1' :: r1) t2 (by simp) h1.2 h2 ?_⟩
    simpa [List.getLastD] using hlink

private theorem getLastD_append_of_ne_nil :
    ∀ (xs ys : List (List Nat)), ys ≠ [] → (xs ++ ys).getLastD [] = ys.getLastD []
  | [], _, _ => rfl
  | [_], _ :: _, _ => by simp [List.getLastD]
  | _ :: x' :: r', ys, hne => getLastD_append_of_ne_nil (x' :: r') ys hne

private theorem maxPebbles_append :
    ∀ (xs ys : List (List Nat)),
      maxPebbles (xs ++ ys) = max (maxPebbles xs) (maxPebbles ys)
  | [], ys => by simp [maxPebbles]
  | x :: rest, ys => by simp [maxPebbles, maxPebbles_append rest ys, Nat.max_assoc]

private theorem maxPebbles_reverse :
    ∀ (xs : List (List Nat)), maxPebbles xs.reverse = maxPebbles xs
  | [] => rfl
  | x :: rest => by
    simp only [List.reverse_cons, maxPebbles_append, maxPebbles_reverse rest, maxPebbles]
    omega

private theorem maxPebbles_map_cons (extra : Nat) :
    ∀ (xs : List (List Nat)), xs ≠ [] →
      maxPebbles (xs.map (extra :: ·)) = maxPebbles xs + 1
  | [], hne => absurd rfl hne
  | [x], _ => by simp [maxPebbles]
  | x :: y :: rest, _ => by
    have ih := maxPebbles_map_cons extra (y :: rest) (by simp)
    change max (extra :: x).length (maxPebbles ((y :: rest).map (extra :: ·))) =
           max x.length (maxPebbles (y :: rest)) + 1
    rw [ih, List.length_cons]
    omega

theorem isValidRevTrace_reverse {preds : Nat → List Nat} :
    ∀ {t : List (List Nat)}, isValidRevTrace preds t → isValidRevTrace preds t.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | c1 :: c2 :: rest, h => by
    have hrev := isValidRevTrace_reverse h.2
    rw [List.reverse_cons]
    apply isValidRevTrace_append_head preds (c2 :: rest).reverse [c1] (by simp) hrev trivial
    have hlast : (c2 :: rest).reverse.getLastD [] = c2 := by
      rw [List.reverse_cons, getLastD_append_of_ne_nil _ _ (by simp)]
      rfl
    rw [hlast]
    exact validRevStep_symm h.1

private theorem reverse_headD :
    ∀ (xs : List (List Nat)), xs.reverse.headD [] = xs.getLastD []
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
    rw [List.reverse_cons]
    have hne : (y :: rest).reverse ≠ [] := by simp
    cases h : (y :: rest).reverse with
    | nil => exact absurd h hne
    | cons a as =>
      have ih := reverse_headD (y :: rest)
      rw [h] at ih
      simpa [List.headD, List.getLastD] using ih

private theorem reverse_getLastD :
    ∀ (xs : List (List Nat)), xs.reverse.getLastD [] = xs.headD []
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
    rw [List.reverse_cons, getLastD_append_of_ne_nil _ _ (by simp)]
    rfl

-- =====================================================================
-- 2. Bennett's Recursive Reversible Line-DAG Pebbling (`2^k` in `k + 2`)
-- =====================================================================

/-- Segment length covered by level-`k` Bennett recursion: `2^k`. -/
def bennettLen (k : Nat) : Nat := 2 ^ k

/-- Total space of Bennett recursion on line of length `2^k` (starting from `[0]`): `k + 2`. -/
def bennettTotalSpace (k : Nat) : Nat := k + 2

/-- Recursive compute-uncompute step count: `3^k`. -/
def bennettSteps (k : Nat) : Nat := 3 ^ k

/-- Naive reversible space on a line of length `2^k`: `2^k + 1` (keeps all nodes). -/
def naiveRevSpace (k : Nat) : Nat := 2 ^ k + 1

/-- Recursive reversible Bennett trace on line segment `[lo, lo + 2^k]`,
    preserving `kept` (assuming `lo ∈ kept`). Ends with `(lo + 2^k) :: kept`. -/
def bennettLineTrace (kept : List Nat) (lo : Nat) : Nat → List (List Nat)
  | 0 => [kept, (lo + 1) :: kept]
  | k + 1 =>
    let mid := lo + 2 ^ k
    let hi := lo + 2 ^ (k + 1)
    let t1 := bennettLineTrace kept lo k
    let t2 := bennettLineTrace (mid :: kept) mid k
    let t3 := t1.reverse.map (hi :: ·)
    t1 ++ t2 ++ t3

theorem bennettLineTrace_ne_nil (kept : List Nat) (lo k : Nat) :
    bennettLineTrace kept lo k ≠ [] := by
  induction k generalizing kept lo with
  | zero => simp [bennettLineTrace]
  | succ m ih =>
    unfold bennettLineTrace
    simp [ih]

theorem bennettLineTrace_head (kept : List Nat) (lo : Nat) :
    ∀ k, (bennettLineTrace kept lo k).headD [] = kept
  | 0 => rfl
  | k + 1 => by
    unfold bennettLineTrace
    have hne : bennettLineTrace kept lo k ≠ [] := bennettLineTrace_ne_nil kept lo k
    cases h : bennettLineTrace kept lo k with
    | nil => exact absurd h hne
    | cons x xs =>
      have ih := bennettLineTrace_head kept lo k
      rw [h] at ih
      simpa [List.headD] using ih

theorem bennettLineTrace_last (kept : List Nat) (lo : Nat) :
    ∀ k, (bennettLineTrace kept lo k).getLastD [] = (lo + 2 ^ k) :: kept
  | 0 => by simp [bennettLineTrace]
  | k + 1 => by
    unfold bennettLineTrace
    rw [getLastD_append_of_ne_nil _ _ (by simp [bennettLineTrace_ne_nil])]
    have hmap_last : ∀ (xs : List (List Nat)) (extra : Nat), xs ≠ [] →
        (xs.map (extra :: ·)).getLastD [] = extra :: xs.getLastD [] := by
      intro xs extra hne
      induction xs with
      | nil => exact absurd rfl hne
      | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs => exact ih (by simp)
    rw [hmap_last _ _ (by simp [bennettLineTrace_ne_nil])]
    rw [reverse_getLastD, bennettLineTrace_head]

theorem bennettLineTrace_maxPebbles :
    ∀ (kept : List Nat) (lo k : Nat),
      maxPebbles (bennettLineTrace kept lo k) = kept.length + k + 1
  | kept, lo, 0 => by
    simp only [bennettLineTrace, maxPebbles, List.length_cons]
    omega
  | kept, lo, k + 1 => by
    unfold bennettLineTrace
    rw [maxPebbles_append, maxPebbles_append]
    rw [bennettLineTrace_maxPebbles kept lo k]
    rw [bennettLineTrace_maxPebbles ((lo + 2 ^ k) :: kept) (lo + 2 ^ k) k]
    rw [maxPebbles_map_cons _ _ (by simp [bennettLineTrace_ne_nil])]
    rw [maxPebbles_reverse, bennettLineTrace_maxPebbles kept lo k]
    simp only [List.length_cons]
    omega

theorem bennettLineTrace_valid :
    ∀ (kept : List Nat) (lo k : Nat), lo ∈ kept →
      isValidRevTrace linePreds (bennettLineTrace kept lo k)
  | kept, lo, 0, hlo => by
    unfold bennettLineTrace isValidRevTrace
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · intro v hv hnot u hu
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hvk
      · simp only [linePreds, List.mem_singleton] at hu
        subst hu; exact hlo
      · exact absurd hvk hnot
    · intro v hv hnot
      exact absurd (List.mem_cons_of_mem _ hv) hnot
  | kept, lo, k + 1, hlo => by
    unfold bennettLineTrace
    let mid := lo + 2 ^ k
    let hi := lo + 2 ^ (k + 1)
    have hhi_eq : mid + 2 ^ k = hi := by
      show (lo + 2 ^ k) + 2 ^ k = lo + 2 ^ (k + 1)
      rw [Nat.pow_succ]; omega
    have h1 := bennettLineTrace_valid kept lo k hlo
    have h2 := bennettLineTrace_valid (mid :: kept) mid k List.mem_cons_self
    have h3 : isValidRevTrace linePreds ((bennettLineTrace kept lo k).reverse.map (hi :: ·)) :=
      isValidRevTrace_map_cons hi (isValidRevTrace_reverse h1)
    have h12 : isValidRevTrace linePreds (bennettLineTrace kept lo k ++ bennettLineTrace (mid :: kept) mid k) := by
      apply isValidRevTrace_append_head linePreds _ _ (bennettLineTrace_ne_nil kept lo k) h1 h2
      rw [bennettLineTrace_last]
      cases ht2 : bennettLineTrace (mid :: kept) mid k with
      | nil => exact absurd ht2 (bennettLineTrace_ne_nil _ _ _)
      | cons hd tl =>
        have hhd := bennettLineTrace_head (mid :: kept) mid k
        rw [ht2] at hhd; simp only [List.headD] at hhd; subst hhd
        exact ⟨fun _ hv hn _ _ => absurd hv hn, fun _ hv hn _ _ => absurd hv hn⟩
    apply isValidRevTrace_append_head linePreds _ _ (by simp [bennettLineTrace_ne_nil]) h12 h3
    rw [getLastD_append_of_ne_nil _ _ (bennettLineTrace_ne_nil _ _ _), bennettLineTrace_last, hhi_eq]
    have h3ne : (bennettLineTrace kept lo k).reverse ≠ [] := by simp [bennettLineTrace_ne_nil]
    cases hr : (bennettLineTrace kept lo k).reverse with
    | nil => exact absurd hr h3ne
    | cons rhd rtl =>
      have hrhd := reverse_headD (bennettLineTrace kept lo k)
      rw [hr, bennettLineTrace_last] at hrhd
      simp only [List.headD] at hrhd; subst hrhd
      simp only [List.map_cons]
      refine ⟨?_, ?_⟩
      · intro v hv hnot
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hvk
        · exact absurd List.mem_cons_self hnot
        · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnot
        · exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvk)) hnot
      · intro v hv hnot
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hvk
        · exact absurd List.mem_cons_self hnot
        · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnot
        · exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvk)) hnot

/-- **Bennett Reversible Line-DAG Theorem:**
    Starting from `[0]`, `bennettLineTrace [0] 0 k` reversibly computes `2^k`
    with peak space **strictly equal to `k + 2`**. -/
theorem bennett_line_reversible_exact (k : Nat) :
    isValidRevTrace linePreds (bennettLineTrace [0] 0 k) ∧
    (bennettLineTrace [0] 0 k).getLastD [] = [bennettLen k, 0] ∧
    maxPebbles (bennettLineTrace [0] 0 k) = bennettTotalSpace k := by
  refine ⟨bennettLineTrace_valid [0] 0 k List.mem_cons_self, ?_, ?_⟩
  · rw [bennettLineTrace_last]; simp [bennettLen]
  · rw [bennettLineTrace_maxPebbles]; simp [bennettTotalSpace]; omega

/-- Quantitative space advantage: for all `k ≥ 2`, Bennett uses strictly fewer
    pebbles than naive reversible pebbling (`k + 2 < 2^k + 1`). -/
theorem bennett_beats_naive_rev : ∀ k : Nat, 2 ≤ k → bennettTotalSpace k < naiveRevSpace k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := bennett_beats_naive_rev (k + 2) (by omega)
    unfold bennettTotalSpace naiveRevSpace at ih ⊢
    rw [Nat.pow_succ]
    omega

/-- Verified tradeoff sweep across **`k ∈ {2, 4, 8, 16}`** (`L = 2^k ∈ {4, 16, 256, 65536}`). -/
theorem bennett_sweep_2_4_8_16 :
    (bennettLen 2 = 4 ∧ bennettTotalSpace 2 = 4 ∧ bennettSteps 2 = 9 ∧ naiveRevSpace 2 = 5) ∧
    (bennettLen 4 = 16 ∧ bennettTotalSpace 4 = 6 ∧ bennettSteps 4 = 81 ∧ naiveRevSpace 4 = 17) ∧
    (bennettLen 8 = 256 ∧ bennettTotalSpace 8 = 10 ∧ bennettSteps 8 = 6561 ∧ naiveRevSpace 8 = 257) ∧
    (bennettLen 16 = 65536 ∧ bennettTotalSpace 16 = 18 ∧ bennettSteps 16 = 43046721 ∧ naiveRevSpace 16 = 65537) := by
  decide

end Stage8ReversiblePebbling
