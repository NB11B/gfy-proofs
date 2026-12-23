import DTBRCore
import Stage8DAGPebbling
import Stage8PyramidBounds
import Stage8PyramidTightness
import Stage8ReversiblePebbling

/-!
# Stage8ReversibleExactAndPyramidSep

Deepening & broadening Stage 8 reversible (Bennett) pebbling in pure `Nat`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. **Exact transition count of `bennettLineTrace`:**
     - `countRealSteps t`: counts non-stutter transitions (`c1 ≠ c2`).
     - `bennettLineTrace_length`: `(bennettLineTrace kept lo k).length = 2 * 3^k`.
     - `bennettLineTrace_realSteps`: **`countRealSteps (bennettLineTrace kept lo k) = 3^k`**
       for ALL `kept, lo, k : Nat` (and verified sweep across `k ∈ {0, 1, 2, 4, 8, 16}`).
  2. **Reversible uncomputation overhead lemma (`rev_uncompute_holds_output`):**
     removing a predecessor `u ∈ preds v` while retaining `v` requires all of `v`
     and `preds u` simultaneously present in `next` (blocking free reuse).
  3. **Bennett's reversible height-`h` pyramid DAG (`revPyrTraceAt kept r c`):**
     - `isValidRevTrace pyrPreds (revPyrTraceAt kept r c)` for ALL `kept, r, c`,
     - `(revPyrTraceAt kept r c).getLastD [] = pyrEnc r c :: kept`,
     - **`maxPebbles (revPyrTraceAt [] h 0) = 2 * h + 1`** (linear `O(h)` reversible space!),
     - **`countRealSteps (revPyrTraceAt [] h 0) = revPyrSteps h`** (`T(0) = 1`, `T(h+1) = 4·T(h) + 1`),
     - strictly exceeds standard `h + 1` for all `h ≥ 1`, while strictly beating
       quadratic naive reversible `V(h) = (h+1)(h+2)/2` for all `h ≥ 3`,
     - verified sweep across **`h ∈ {2, 4, 8, 16}`**.
-/

namespace Stage8ReversibleExactAndPyramidSep

open Stage8DAGPebbling Stage8PyramidBounds Stage8PyramidTightness Stage8ReversiblePebbling

-- =====================================================================
-- 1. Exact Non-Stutter Transition Counter
-- =====================================================================

/-- Number of non-stutter transitions `c1 → c2` (`c1 ≠ c2`) in a trace. -/
def countRealSteps : List (List Nat) → Nat
  | [] => 0
  | [_] => 0
  | c1 :: c2 :: rest => (if c1 = c2 then 0 else 1) + countRealSteps (c2 :: rest)

private theorem countRealSteps_append_same :
    ∀ (t1 t2 : List (List Nat)),
      t1 ≠ [] → t2 ≠ [] → t1.getLastD [] = t2.headD [] →
      countRealSteps (t1 ++ t2) = countRealSteps t1 + countRealSteps t2
  | [], _, h1, _, _ => absurd rfl h1
  | [_], [], _, h2, _ => absurd rfl h2
  | [c1], c2 :: r2, _, _, heq => by
    simp only [List.getLastD, List.headD] at heq
    subst heq
    simp [countRealSteps]
  | c1 :: c1' :: r1, t2, _, h2, heq => by
    have ih := countRealSteps_append_same (c1' :: r1) t2 (by simp) h2 (by simpa [List.getLastD] using heq)
    change (if c1 = c1' then 0 else 1) + countRealSteps ((c1' :: r1) ++ t2) =
           ((if c1 = c1' then 0 else 1) + countRealSteps (c1' :: r1)) + countRealSteps t2
    rw [ih]
    omega

private theorem countRealSteps_reverse :
    ∀ (t : List (List Nat)), countRealSteps t.reverse = countRealSteps t
  | [] => rfl
  | [_] => rfl
  | c1 :: c2 :: rest => by
    rw [List.reverse_cons]
    have hlast : (c2 :: rest).reverse.getLastD [] = c2 := by
      have hga : ∀ (xs ys : List (List Nat)), ys ≠ [] → (xs ++ ys).getLastD [] = ys.getLastD [] := by
        intro xs ys hne
        induction xs with
        | nil => rfl
        | cons _ r ih =>
          cases r with
          | nil => cases ys with | nil => exact absurd rfl hne | cons _ _ => rfl
          | cons _ _ => exact ih
      rw [List.reverse_cons, hga _ _ (by simp)]; rfl
    have hadd : ∀ (xs : List (List Nat)) (a b : List Nat),
        xs ≠ [] → xs.getLastD [] = b →
        countRealSteps (xs ++ [a]) = countRealSteps xs + (if b = a then 0 else 1) := by
      intro xs a b hne hgl
      induction xs with
      | nil => exact absurd rfl hne
      | cons x xr ih =>
        cases xr with
        | nil =>
          simp only [List.getLastD] at hgl
          subst hgl
          simp [countRealSteps]; rfl
        | cons y yr =>
          have ihr := ih (by simp) (by simpa [List.getLastD] using hgl)
          change (if x = y then 0 else 1) + countRealSteps ((y :: yr) ++ [a]) =
                 ((if x = y then 0 else 1) + countRealSteps (y :: yr)) + (if b = a then 0 else 1)
          rw [ihr]
          omega
    rw [hadd (c2 :: rest).reverse c1 c2 (by simp) hlast]
    rw [countRealSteps_reverse (c2 :: rest)]
    simp only [countRealSteps]
    by_cases h : c1 = c2
    · subst h; simp
    · have h' : c2 ≠ c1 := fun he => h he.symm
      simp [h, h']
      omega

private theorem countRealSteps_map_cons (extra : Nat) :
    ∀ (t : List (List Nat)), countRealSteps (t.map (extra :: ·)) = countRealSteps t
  | [] => rfl
  | [_] => rfl
  | c1 :: c2 :: rest => by
    have ih := countRealSteps_map_cons extra (c2 :: rest)
    change (if extra :: c1 = extra :: c2 then 0 else 1) + countRealSteps ((c2 :: rest).map (extra :: ·)) =
           (if c1 = c2 then 0 else 1) + countRealSteps (c2 :: rest)
    rw [ih]
    by_cases h : c1 = c2
    · subst h; simp
    · have h' : extra :: c1 ≠ extra :: c2 := fun he => h (List.cons.inj he).2
      simp [h, h']

-- =====================================================================
-- 2. Exact Transition Count of `bennettLineTrace` (`3^k`)
-- =====================================================================

private theorem reverse_headD_eq :
    ∀ (xs : List (List Nat)), xs.reverse.headD [] = xs.getLastD []
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    rw [List.reverse_cons]
    have hne : (y :: rest).reverse ≠ [] := by simp
    cases h : (y :: rest).reverse with
    | nil => exact absurd h hne
    | cons a as =>
      have ih := reverse_headD_eq (y :: rest)
      rw [h] at ih
      simpa [List.headD, List.getLastD] using ih

private theorem getLastD_app_ne :
    ∀ (xs ys : List (List Nat)), ys ≠ [] → (xs ++ ys).getLastD [] = ys.getLastD []
  | [], _, _ => rfl
  | [_], _ :: _, _ => by simp [List.getLastD]
  | _ :: x' :: r', ys, hne => getLastD_app_ne (x' :: r') ys hne

theorem bennettLineTrace_length :
    ∀ (kept : List Nat) (lo k : Nat),
      (bennettLineTrace kept lo k).length = 2 * bennettSteps k
  | _, _, 0 => by simp [bennettLineTrace, bennettSteps]
  | kept, lo, k + 1 => by
    unfold bennettLineTrace bennettSteps
    simp only [List.length_append, List.length_map, List.length_reverse]
    rw [bennettLineTrace_length kept lo k, bennettLineTrace_length _ _ k]
    unfold bennettSteps
    rw [Nat.pow_succ]
    omega

theorem bennettLineTrace_realSteps :
    ∀ (kept : List Nat) (lo k : Nat),
      countRealSteps (bennettLineTrace kept lo k) = bennettSteps k
  | kept, lo, 0 => by
    unfold bennettLineTrace countRealSteps bennettSteps
    have hne : kept ≠ (lo + 1) :: kept := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [hne, countRealSteps]
  | kept, lo, k + 1 => by
    unfold bennettLineTrace
    let mid := lo + 2 ^ k
    let hi := lo + 2 ^ (k + 1)
    have hhi_eq : mid + 2 ^ k = hi := by
      show (lo + 2 ^ k) + 2 ^ k = lo + 2 ^ (k + 1)
      rw [Nat.pow_succ]; omega
    have h12 : countRealSteps (bennettLineTrace kept lo k ++ bennettLineTrace (mid :: kept) mid k) =
        countRealSteps (bennettLineTrace kept lo k) + countRealSteps (bennettLineTrace (mid :: kept) mid k) := by
      apply countRealSteps_append_same _ _ (bennettLineTrace_ne_nil _ _ _) (bennettLineTrace_ne_nil _ _ _)
      rw [bennettLineTrace_last, bennettLineTrace_head]
    have h123 : countRealSteps ((bennettLineTrace kept lo k ++ bennettLineTrace (mid :: kept) mid k) ++
          (bennettLineTrace kept lo k).reverse.map (hi :: ·)) =
        countRealSteps (bennettLineTrace kept lo k ++ bennettLineTrace (mid :: kept) mid k) +
        countRealSteps ((bennettLineTrace kept lo k).reverse.map (hi :: ·)) := by
      apply countRealSteps_append_same _ _ (by simp [bennettLineTrace_ne_nil]) (by simp [bennettLineTrace_ne_nil])
      rw [getLastD_app_ne _ _ (bennettLineTrace_ne_nil _ _ _), bennettLineTrace_last, hhi_eq]
      have hne3 : (bennettLineTrace kept lo k).reverse ≠ [] := by simp [bennettLineTrace_ne_nil]
      cases hr : (bennettLineTrace kept lo k).reverse with
      | nil => exact absurd hr hne3
      | cons a as =>
        have hh := reverse_headD_eq (bennettLineTrace kept lo k)
        rw [hr, bennettLineTrace_last] at hh
        simp only [List.headD] at hh; subst hh
        simp [List.headD, mid]
    have heq_all :
        countRealSteps ((bennettLineTrace kept lo k ++ bennettLineTrace (mid :: kept) mid k) ++
          (bennettLineTrace kept lo k).reverse.map (hi :: ·)) =
        3 * bennettSteps k := by
      rw [h123, h12, countRealSteps_map_cons, countRealSteps_reverse]
      rw [bennettLineTrace_realSteps kept lo k, bennettLineTrace_realSteps (mid :: kept) mid k]
      omega
    rw [heq_all]
    unfold bennettSteps
    rw [Nat.pow_succ]
    omega

theorem bennett_realSteps_sweep_2_4_8_16 :
    countRealSteps (bennettLineTrace [0] 0 2) = 9 ∧
    countRealSteps (bennettLineTrace [0] 0 4) = 81 ∧
    countRealSteps (bennettLineTrace [0] 0 8) = 6561 ∧
    countRealSteps (bennettLineTrace [0] 0 16) = 43046721 := by
  exact ⟨by rw [bennettLineTrace_realSteps]; rfl,
         by rw [bennettLineTrace_realSteps]; rfl,
         by rw [bennettLineTrace_realSteps]; rfl,
         by rw [bennettLineTrace_realSteps]; rfl⟩

-- =====================================================================
-- 3. Reversible Uncomputation Overhead Separation Lemma
-- =====================================================================

/-- In a valid reversible step `cur → next`, uncomputing `u ∈ cur \ next`
    while keeping `v ∈ next` forces `v :: preds u` to all reside in `next`
    (blocking immediate free reuse of the peak register). -/
theorem rev_uncompute_holds_output (preds : Nat → List Nat) (cur next : List Nat) (u v : Nat)
    (hstep : validRevStep preds cur next)
    (hu_cur : u ∈ cur) (hu_not : u ∉ next)
    (hv_next : v ∈ next) :
    v ∈ next ∧ ∀ w ∈ preds u, w ∈ next :=
  ⟨hv_next, hstep.2 u hu_cur hu_not⟩

-- =====================================================================
-- 4. Bennett Reversible Height-`h` Pyramid DAG (`S = 2h + 1`, `O(h)`)
-- =====================================================================

/-- Exact Bennett reversible peak space for a height-`h` pyramid: `2h + 1`. -/
def revPyrSpace (h : Nat) : Nat := 2 * h + 1

/-- Exact non-stutter transition count of `revPyrTraceAt`: `T(0) = 1`, `T(h+1) = 4·T(h) + 1`. -/
def revPyrSteps : Nat → Nat
  | 0 => 1
  | h + 1 => 4 * revPyrSteps h + 1

/-- Recursive reversible (Bennett) pebbling trace computing pyramid node `(r, c)`
    while keeping `kept` on the board throughout. Ends with `pyrEnc r c :: kept`. -/
def revPyrTraceAt (kept : List Nat) : Nat → Nat → List (List Nat)
  | 0, c => [kept, pyrEnc 0 c :: kept]
  | r + 1, c =>
    let leftApex := pyrEnc r c
    let rightApex := pyrEnc r (c + 1)
    let apex := pyrEnc (r + 1) c
    let tL := revPyrTraceAt kept r c
    let tR := revPyrTraceAt (leftApex :: kept) r (c + 1)
    let tStep := [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]
    let tUnR := tR.reverse.map (apex :: ·)
    let tUnL := tL.reverse.map (apex :: ·)
    tL ++ tR ++ tStep ++ tUnR ++ tUnL

private theorem maxPebbles_app :
    ∀ (xs ys : List (List Nat)),
      maxPebbles (xs ++ ys) = max (maxPebbles xs) (maxPebbles ys)
  | [], ys => by simp [maxPebbles]
  | x :: rest, ys => by simp [maxPebbles, maxPebbles_app rest ys, Nat.max_assoc]

private theorem maxPebbles_rev :
    ∀ (xs : List (List Nat)), maxPebbles xs.reverse = maxPebbles xs
  | [] => rfl
  | x :: rest => by
    simp only [List.reverse_cons, maxPebbles_app, maxPebbles_rev rest, maxPebbles]
    omega

private theorem maxPebbles_mcons (extra : Nat) :
    ∀ (xs : List (List Nat)), xs ≠ [] →
      maxPebbles (xs.map (extra :: ·)) = maxPebbles xs + 1
  | [], hne => absurd rfl hne
  | [x], _ => by simp [maxPebbles]
  | x :: y :: rest, _ => by
    have ih := maxPebbles_mcons extra (y :: rest) (by simp)
    change max (extra :: x).length (maxPebbles ((y :: rest).map (extra :: ·))) =
           max x.length (maxPebbles (y :: rest)) + 1
    rw [ih, List.length_cons]
    omega

private theorem isValidRevTrace_app_head (preds : Nat → List Nat) :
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
    refine ⟨h1.1, isValidRevTrace_app_head preds (c1' :: r1) t2 (by simp) h1.2 h2 ?_⟩
    simpa [List.getLastD] using hlink

private theorem rev_getLastD :
    ∀ (xs : List (List Nat)), xs.reverse.getLastD [] = xs.headD []
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => by
    rw [List.reverse_cons, getLastD_app_ne _ _ (by simp)]
    rfl

private theorem map_cons_getLastD (extra : Nat) :
    ∀ (xs : List (List Nat)), xs ≠ [] →
      (xs.map (extra :: ·)).getLastD [] = extra :: xs.getLastD []
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: b :: bs, _ => map_cons_getLastD extra (b :: bs) (by simp)

theorem revPyrTraceAt_ne_nil (kept : List Nat) (r c : Nat) :
    revPyrTraceAt kept r c ≠ [] := by
  induction r generalizing kept c with
  | zero => simp [revPyrTraceAt]
  | succ m ih =>
    unfold revPyrTraceAt
    simp [ih]

theorem revPyrTraceAt_head (kept : List Nat) :
    ∀ r c, (revPyrTraceAt kept r c).headD [] = kept
  | 0, _ => rfl
  | r + 1, c => by
    unfold revPyrTraceAt
    have hne := revPyrTraceAt_ne_nil kept r c
    cases h : revPyrTraceAt kept r c with
    | nil => exact absurd h hne
    | cons x xs =>
      have ih := revPyrTraceAt_head kept r c
      rw [h] at ih
      simpa [List.headD] using ih

theorem revPyrTraceAt_last (kept : List Nat) :
    ∀ r c, (revPyrTraceAt kept r c).getLastD [] = pyrEnc r c :: kept
  | 0, _ => rfl
  | r + 1, c => by
    unfold revPyrTraceAt
    rw [getLastD_app_ne _ _ (by simp [revPyrTraceAt_ne_nil])]
    rw [map_cons_getLastD _ _ (by simp [revPyrTraceAt_ne_nil])]
    rw [rev_getLastD, revPyrTraceAt_head]

theorem revPyrTraceAt_maxPebbles :
    ∀ (kept : List Nat) (r c : Nat),
      maxPebbles (revPyrTraceAt kept r c) = kept.length + revPyrSpace r
  | kept, 0, _ => by
    simp only [revPyrTraceAt, maxPebbles, revPyrSpace, List.length_cons]
    omega
  | kept, r + 1, c => by
    unfold revPyrTraceAt
    rw [maxPebbles_app, maxPebbles_app, maxPebbles_app, maxPebbles_app]
    rw [revPyrTraceAt_maxPebbles kept r c]
    rw [revPyrTraceAt_maxPebbles (pyrEnc r c :: kept) r (c + 1)]
    rw [maxPebbles_mcons _ _ (by simp [revPyrTraceAt_ne_nil]), maxPebbles_rev,
        revPyrTraceAt_maxPebbles (pyrEnc r c :: kept) r (c + 1)]
    rw [maxPebbles_mcons _ _ (by simp [revPyrTraceAt_ne_nil]), maxPebbles_rev,
        revPyrTraceAt_maxPebbles kept r c]
    simp only [maxPebbles, revPyrSpace, List.length_cons]
    omega

theorem revPyrTraceAt_valid :
    ∀ (kept : List Nat) (r c : Nat),
      isValidRevTrace pyrPreds (revPyrTraceAt kept r c)
  | kept, 0, c => by
    unfold revPyrTraceAt isValidRevTrace
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · intro v hv hnot u hu
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hvk
      · rw [pyrPreds_leaf] at hu; simp at hu
      · exact absurd hvk hnot
    · intro v hv hnot
      exact absurd (List.mem_cons_of_mem _ hv) hnot
  | kept, r + 1, c => by
    unfold revPyrTraceAt
    let leftApex := pyrEnc r c
    let rightApex := pyrEnc r (c + 1)
    let apex := pyrEnc (r + 1) c
    have hL := revPyrTraceAt_valid kept r c
    have hR := revPyrTraceAt_valid (leftApex :: kept) r (c + 1)
    have hStep : isValidRevTrace pyrPreds
        [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept] := by
      unfold isValidRevTrace
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · intro v hv hnot u hu
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hvr
        · rw [pyrPreds_step] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [leftApex, rightApex]
        · exact absurd (by simpa [List.mem_cons] using hvr) hnot
      · intro v hv hnot
        exact absurd (List.mem_cons_of_mem _ hv) hnot
    have hUnR : isValidRevTrace pyrPreds ((revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) :=
      isValidRevTrace_map_cons apex (isValidRevTrace_reverse hR)
    have hUnL : isValidRevTrace pyrPreds ((revPyrTraceAt kept r c).reverse.map (apex :: ·)) :=
      isValidRevTrace_map_cons apex (isValidRevTrace_reverse hL)
    have hLR : isValidRevTrace pyrPreds (revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) := by
      apply isValidRevTrace_app_head pyrPreds _ _ (revPyrTraceAt_ne_nil _ _ _) hL hR
      rw [revPyrTraceAt_last]
      cases htR : revPyrTraceAt (leftApex :: kept) r (c + 1) with
      | nil => exact absurd htR (revPyrTraceAt_ne_nil _ _ _)
      | cons hd tl =>
        have hh := revPyrTraceAt_head (leftApex :: kept) r (c + 1)
        rw [htR] at hh; simp only [List.headD] at hh; subst hh
        exact ⟨fun _ hv hn _ _ => absurd hv hn, fun _ hv hn _ _ => absurd hv hn⟩
    have hLRS : isValidRevTrace pyrPreds
        ((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
         [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) := by
      apply isValidRevTrace_app_head pyrPreds _ _ (by simp [revPyrTraceAt_ne_nil]) hLR hStep
      rw [getLastD_app_ne _ _ (revPyrTraceAt_ne_nil _ _ _), revPyrTraceAt_last]
      exact ⟨fun _ hv hn _ _ => absurd hv hn, fun _ hv hn _ _ => absurd hv hn⟩
    have hLRSUR : isValidRevTrace pyrPreds
        (((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) ++
         (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) := by
      apply isValidRevTrace_app_head pyrPreds _ _ (by simp) hLRS hUnR
      rw [getLastD_app_ne _ _ (by simp)]
      have hneR : (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse ≠ [] := by simp [revPyrTraceAt_ne_nil]
      cases hr : (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse with
      | nil => exact absurd hr hneR
      | cons a as =>
        have hh := reverse_headD_eq (revPyrTraceAt (leftApex :: kept) r (c + 1))
        rw [hr, revPyrTraceAt_last] at hh; simp only [List.headD] at hh; subst hh
        simp only [List.getLastD, List.map_cons]
        exact ⟨fun _ hv hn _ _ => absurd hv hn, fun _ hv hn _ _ => absurd hv hn⟩
    apply isValidRevTrace_app_head pyrPreds _ _ (by simp) hLRSUR hUnL
    rw [getLastD_app_ne _ _ (by simp [revPyrTraceAt_ne_nil])]
    rw [map_cons_getLastD _ _ (by simp [revPyrTraceAt_ne_nil])]
    rw [rev_getLastD, revPyrTraceAt_head]
    have hneL : (revPyrTraceAt kept r c).reverse ≠ [] := by simp [revPyrTraceAt_ne_nil]
    cases hl : (revPyrTraceAt kept r c).reverse with
    | nil => exact absurd hl hneL
    | cons a as =>
      have hh := reverse_headD_eq (revPyrTraceAt kept r c)
      rw [hl, revPyrTraceAt_last] at hh; simp only [List.headD] at hh; subst hh
      simp only [List.map_cons]
      exact ⟨fun _ hv hn _ _ => absurd hv hn, fun _ hv hn _ _ => absurd hv hn⟩

theorem revPyrTraceAt_realSteps :
    ∀ (kept : List Nat) (r c : Nat),
      countRealSteps (revPyrTraceAt kept r c) = revPyrSteps r
  | kept, 0, c => by
    unfold revPyrTraceAt countRealSteps revPyrSteps
    have hne : kept ≠ pyrEnc 0 c :: kept := by
      intro h; have := congrArg List.length h; simp at this
    simp [hne, countRealSteps]
  | kept, r + 1, c => by
    unfold revPyrTraceAt
    let leftApex := pyrEnc r c
    let rightApex := pyrEnc r (c + 1)
    let apex := pyrEnc (r + 1) c
    have hneS : rightApex :: leftApex :: kept ≠ apex :: rightApex :: leftApex :: kept := by
      intro h; have := congrArg List.length h; simp at this
    have h12 : countRealSteps (revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) =
        countRealSteps (revPyrTraceAt kept r c) + countRealSteps (revPyrTraceAt (leftApex :: kept) r (c + 1)) := by
      apply countRealSteps_append_same _ _ (revPyrTraceAt_ne_nil _ _ _) (revPyrTraceAt_ne_nil _ _ _)
      rw [revPyrTraceAt_last, revPyrTraceAt_head]
    have h123 : countRealSteps ((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) =
        countRealSteps (revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) + 1 := by
      rw [countRealSteps_append_same _ _ (by simp [revPyrTraceAt_ne_nil]) (by simp)
            (by rw [getLastD_app_ne _ _ (revPyrTraceAt_ne_nil _ _ _), revPyrTraceAt_last]; rfl)]
      simp [countRealSteps, hneS]
    have h1234 : countRealSteps (((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) ++
          (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) =
        countRealSteps ((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) +
        countRealSteps ((revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) := by
      apply countRealSteps_append_same _ _ (by simp) (by simp [revPyrTraceAt_ne_nil])
      rw [getLastD_app_ne _ _ (by simp)]
      have hneR : (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse ≠ [] := by simp [revPyrTraceAt_ne_nil]
      cases hr : (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse with
      | nil => exact absurd hr hneR
      | cons a as =>
        have hh := reverse_headD_eq (revPyrTraceAt (leftApex :: kept) r (c + 1))
        rw [hr, revPyrTraceAt_last] at hh; simp only [List.headD] at hh; subst hh
        simp [List.getLastD, List.headD, rightApex]
    have h12345 : countRealSteps ((((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) ++
          (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) ++
          (revPyrTraceAt kept r c).reverse.map (apex :: ·)) =
        countRealSteps (((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) ++
          (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) +
        countRealSteps ((revPyrTraceAt kept r c).reverse.map (apex :: ·)) := by
      apply countRealSteps_append_same _ _ (by simp) (by simp [revPyrTraceAt_ne_nil])
      rw [getLastD_app_ne _ _ (by simp [revPyrTraceAt_ne_nil])]
      rw [map_cons_getLastD _ _ (by simp [revPyrTraceAt_ne_nil])]
      rw [rev_getLastD, revPyrTraceAt_head]
      have hneL : (revPyrTraceAt kept r c).reverse ≠ [] := by simp [revPyrTraceAt_ne_nil]
      cases hl : (revPyrTraceAt kept r c).reverse with
      | nil => exact absurd hl hneL
      | cons a as =>
        have hh := reverse_headD_eq (revPyrTraceAt kept r c)
        rw [hl, revPyrTraceAt_last] at hh; simp only [List.headD] at hh; subst hh
        simp [List.headD, leftApex]
    show countRealSteps ((((revPyrTraceAt kept r c ++ revPyrTraceAt (leftApex :: kept) r (c + 1)) ++
          [rightApex :: leftApex :: kept, apex :: rightApex :: leftApex :: kept]) ++
          (revPyrTraceAt (leftApex :: kept) r (c + 1)).reverse.map (apex :: ·)) ++
          (revPyrTraceAt kept r c).reverse.map (apex :: ·)) = revPyrSteps (r + 1)
    rw [h12345, h1234, h123, h12]
    rw [countRealSteps_map_cons, countRealSteps_reverse,
        countRealSteps_map_cons, countRealSteps_reverse]
    rw [revPyrTraceAt_realSteps kept r c, revPyrTraceAt_realSteps (leftApex :: kept) r (c + 1)]
    rw [show revPyrSteps (r + 1) = 4 * revPyrSteps r + 1 from rfl]
    omega

/-- **Bennett Reversible Pyramid Theorem:**
    For every height `h : Nat`, `revPyrTraceAt [] h 0` is a valid reversible trace
    ending at `[pyrEnc h 0]` with peak space **`2h + 1`** and exact step count `revPyrSteps h`. -/
theorem bennett_pyramid_exact (h : Nat) :
    isValidRevTrace pyrPreds (revPyrTraceAt [] h 0) ∧
    (revPyrTraceAt [] h 0).getLastD [] = [pyrEnc h 0] ∧
    maxPebbles (revPyrTraceAt [] h 0) = revPyrSpace h ∧
    countRealSteps (revPyrTraceAt [] h 0) = revPyrSteps h := by
  refine ⟨revPyrTraceAt_valid [] h 0, revPyrTraceAt_last [] h 0, ?_, revPyrTraceAt_realSteps [] h 0⟩
  rw [revPyrTraceAt_maxPebbles]; simp

/-- Separation: Bennett reversible pyramid space strictly exceeds standard `h + 1`
    for all `h ≥ 1`, while strictly beating quadratic naive reversible `V(h)` for all `h ≥ 3`. -/
theorem rev_pyramid_space_sandwich (h : Nat) :
    (1 ≤ h → pyramidMinPebbles h < revPyrSpace h) ∧
    (3 ≤ h → 2 * revPyrSpace h < pyramidVertices2 h) := by
  constructor
  · intro hh; rw [pyramidMinPebbles_eq]; unfold revPyrSpace; omega
  · intro hh
    unfold revPyrSpace pyramidVertices2
    have hmul : 4 * (h + 1) ≤ (h + 2) * (h + 1) := Nat.mul_le_mul_right (h + 1) (by omega)
    have hlt : 2 * (2 * h + 1) < (h + 1) * (h + 2) := by
      have : (h + 1) * (h + 2) = (h + 2) * (h + 1) := Nat.mul_comm _ _
      rw [this]
      omega
    exact hlt

/-- Zero-axiom concrete tradeoff sweep across **`h ∈ {2, 4, 8, 16}`**. -/
theorem rev_pyramid_sweep_2_4_8_16 :
    (pyramidMinPebbles 2 = 3 ∧ revPyrSpace 2 = 5 ∧ revPyrSteps 2 = 21 ∧ pyramidVertices2 2 = 12) ∧
    (pyramidMinPebbles 4 = 5 ∧ revPyrSpace 4 = 9 ∧ revPyrSteps 4 = 341 ∧ pyramidVertices2 4 = 30) ∧
    (pyramidMinPebbles 8 = 9 ∧ revPyrSpace 8 = 17 ∧ revPyrSteps 8 = 87381 ∧ pyramidVertices2 8 = 90) ∧
    (pyramidMinPebbles 16 = 17 ∧ revPyrSpace 16 = 33 ∧ revPyrSteps 16 = 5726623061 ∧ pyramidVertices2 16 = 306) := by
  decide

end Stage8ReversibleExactAndPyramidSep
