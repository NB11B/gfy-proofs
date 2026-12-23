import DTBRCore
import Stage5SharpSATDAGBounds
import Stage8DAGPebbling
import Stage8PyramidBounds

/-!
# Stage8PyramidTightness

Exact tightness upper bound for the height-`h` pyramid DAG in pure `Nat`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. Bijective `Nat × Nat ↔ Nat` encoding `pyrEnc r c = 2^r · (2c + 1)` with
     exact inverse `pyrDec` (`pyrDec_pyrEnc`, `pyrEnc_inj`).
  2. Pyramid predecessor map `pyrPreds` compatible with `Stage8DAGPebbling.validStep`
     (`pyrPreds (pyrEnc 0 c) = []`, `pyrPreds (pyrEnc (r+1) c) = [pyrEnc r c, pyrEnc r (c+1)]`).
  3. Recursive trace `pyrTraceAt kept r c` achieving:
     - `isValidTrace pyrPreds (pyrTraceAt kept r c)` for ALL `kept, r, c`,
     - `(pyrTraceAt kept r c).getLastD [] = pyrEnc r c :: kept`,
     - **`maxPebbles (pyrTraceAt kept r c) = kept.length + r + 1`** (exact peak!).
  4. **Exact characterization (`pyramid_exact_tightness`):**
     for every height `h : Nat`, `pyrTraceAt [] h 0` is a valid trace ending at
     `[pyrEnc h 0]` with **`maxPebbles (pyrTraceAt [] h 0) = pyramidMinPebbles h = h + 1`**.
  5. Verified concrete sweep across **`h ∈ {0, 1, 2, 4, 8, 16}`**.
-/

namespace Stage8PyramidTightness

open Stage8DAGPebbling Stage8PyramidBounds

-- =====================================================================
-- 1. Bijective Encoding `Nat × Nat ↔ Nat`
-- =====================================================================

/-- Injectively encodes pyramid node `(row r, col c)` as `2^r * (2 * c + 1)`. -/
def pyrEnc (r c : Nat) : Nat := (2 ^ r) * (2 * c + 1)

theorem pyrEnc_pos (r c : Nat) : 0 < pyrEnc r c := by
  unfold pyrEnc
  have h1 : 0 < 2 ^ r := Nat.pow_pos (by decide)
  exact Nat.mul_pos h1 (by omega)

theorem pyrEnc_ne_zero (r c : Nat) : pyrEnc r c ≠ 0 :=
  Nat.ne_of_gt (pyrEnc_pos r c)

/-- Exact inverse of `pyrEnc`. -/
def pyrDec (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0)
  else if n % 2 = 1 then (0, n / 2)
  else
    let p := pyrDec (n / 2)
    (p.1 + 1, p.2)
termination_by n
decreasing_by omega

theorem pyrDec_pyrEnc (r c : Nat) : pyrDec (pyrEnc r c) = (r, c) := by
  induction r with
  | zero =>
    unfold pyrEnc
    simp only [Nat.pow_zero, Nat.one_mul]
    rw [pyrDec]
    have hne : 2 * c + 1 ≠ 0 := by omega
    have hmod : (2 * c + 1) % 2 = 1 := by omega
    simp [hmod]
    omega
  | succ k ih =>
    have hpow : pyrEnc (k + 1) c = 2 * pyrEnc k c := by
      unfold pyrEnc
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 * c + 1), ← Nat.mul_assoc, Nat.mul_comm]
    rw [hpow, pyrDec]
    have hne : 2 * pyrEnc k c ≠ 0 := by have := pyrEnc_pos k c; omega
    have hmod : (2 * pyrEnc k c) % 2 ≠ 1 := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
    have hdiv : 2 * pyrEnc k c / 2 = pyrEnc k c := by omega
    rw [hdiv, ih]

theorem pyrEnc_inj {r1 c1 r2 c2 : Nat} (h : pyrEnc r1 c1 = pyrEnc r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  have hd := congrArg pyrDec h
  rw [pyrDec_pyrEnc, pyrDec_pyrEnc] at hd
  exact Prod.mk.inj hd

-- =====================================================================
-- 2. Height-`h` Pyramid Predecessor Function
-- =====================================================================

/-- Predecessors of encoded pyramid node `n`:
    leaf `(0, c)` has `[]`; internal node `(r+1, c)` has `[(r, c), (r, c+1)]`. -/
def pyrPreds (n : Nat) : List Nat :=
  if n = 0 then []
  else
    match pyrDec n with
    | (0, _) => []
    | (r + 1, c) => [pyrEnc r c, pyrEnc r (c + 1)]

theorem pyrPreds_leaf (c : Nat) : pyrPreds (pyrEnc 0 c) = [] := by
  unfold pyrPreds
  simp only [pyrEnc_ne_zero 0 c, ↓reduceIte, pyrDec_pyrEnc]

theorem pyrPreds_step (r c : Nat) :
    pyrPreds (pyrEnc (r + 1) c) = [pyrEnc r c, pyrEnc r (c + 1)] := by
  unfold pyrPreds
  simp only [pyrEnc_ne_zero (r + 1) c, ↓reduceIte, pyrDec_pyrEnc]

-- =====================================================================
-- 3. Generic Trace Composition Helpers
-- =====================================================================

private theorem maxPebbles_append :
    ∀ (xs ys : List (List Nat)),
      maxPebbles (xs ++ ys) = max (maxPebbles xs) (maxPebbles ys)
  | [], ys => by simp [maxPebbles]
  | x :: rest, ys => by simp [maxPebbles, maxPebbles_append rest ys, Nat.max_assoc]

private theorem getLastD_append_of_ne_nil :
    ∀ (xs ys : List (List Nat)), ys ≠ [] → (xs ++ ys).getLastD [] = ys.getLastD []
  | [], _, _ => rfl
  | [_], y :: yr, _ => by simp [List.getLastD]
  | _ :: x' :: r', ys, hne => getLastD_append_of_ne_nil (x' :: r') ys hne

private theorem isValidTrace_append_head (preds : Nat → List Nat) :
    ∀ (t1 t2 : List (List Nat)),
      t1 ≠ [] →
      isValidTrace preds t1 →
      isValidTrace preds t2 →
      (match t2 with
       | [] => True
       | c2 :: _ => validStep preds (t1.getLastD []) c2) →
      isValidTrace preds (t1 ++ t2)
  | [], _, hne, _, _, _ => absurd rfl hne
  | [_], [], _, _, _, _ => by simp [isValidTrace]
  | [_], c2 :: r2, _, _, h2, hlink => by
    simp only [List.singleton_append, isValidTrace]
    exact ⟨hlink, h2⟩
  | _ :: c1' :: r1, t2, _, h1, h2, hlink => by
    simp only [List.cons_append, isValidTrace]
    refine ⟨h1.1, isValidTrace_append_head preds (c1' :: r1) t2 (by simp) h1.2 h2 ?_⟩
    simpa [List.getLastD] using hlink

private theorem isValidTrace_append_singleton (preds : Nat → List Nat) (t : List (List Nat)) (c : List Nat)
    (hne : t ≠ []) (ht : isValidTrace preds t) (hstep : validStep preds (t.getLastD []) c) :
    isValidTrace preds (t ++ [c]) :=
  isValidTrace_append_head preds t [c] hne ht trivial hstep

-- =====================================================================
-- 4. Recursive Tight Pyramid Pebbling Trace (`maxPebbles = h + 1`)
-- =====================================================================

/-- Recursive black-pebbling trace computing pyramid node `(r, c)` while
    retaining `kept` on the board throughout. -/
def pyrTraceAt (kept : List Nat) : Nat → Nat → List (List Nat)
  | 0, c => [kept, pyrEnc 0 c :: kept]
  | r + 1, c =>
    let tL := pyrTraceAt kept r c
    let tR := pyrTraceAt (pyrEnc r c :: kept) r (c + 1)
    tL ++ tR ++ [pyrEnc (r + 1) c :: kept]

theorem pyrTraceAt_ne_nil (kept : List Nat) (r c : Nat) : pyrTraceAt kept r c ≠ [] := by
  cases r with
  | zero => simp [pyrTraceAt]
  | succ k => simp [pyrTraceAt]

theorem pyrTraceAt_head (kept : List Nat) :
    ∀ r c, (pyrTraceAt kept r c).headD [] = kept
  | 0, _ => rfl
  | r + 1, c => by
    unfold pyrTraceAt
    have hne : pyrTraceAt kept r c ≠ [] := pyrTraceAt_ne_nil kept r c
    cases h : pyrTraceAt kept r c with
    | nil => exact absurd h hne
    | cons x xs =>
      have ih := pyrTraceAt_head kept r c
      rw [h] at ih
      simpa [List.headD] using ih

theorem pyrTraceAt_last (kept : List Nat) :
    ∀ r c, (pyrTraceAt kept r c).getLastD [] = pyrEnc r c :: kept
  | 0, _ => rfl
  | r + 1, c => by
    unfold pyrTraceAt
    rw [getLastD_append_of_ne_nil _ _ (by simp)]
    rfl

theorem pyrTraceAt_maxPebbles :
    ∀ (kept : List Nat) (r c : Nat),
      maxPebbles (pyrTraceAt kept r c) = kept.length + r + 1
  | kept, 0, _ => by
    simp only [pyrTraceAt, maxPebbles, List.length_cons]
    omega
  | kept, r + 1, c => by
    unfold pyrTraceAt
    rw [maxPebbles_append, maxPebbles_append]
    rw [pyrTraceAt_maxPebbles kept r c]
    rw [pyrTraceAt_maxPebbles (pyrEnc r c :: kept) r (c + 1)]
    simp only [maxPebbles, List.length_cons]
    omega

theorem pyrTraceAt_valid :
    ∀ (kept : List Nat) (r c : Nat),
      isValidTrace pyrPreds (pyrTraceAt kept r c)
  | kept, 0, c => by
    unfold pyrTraceAt isValidTrace
    refine ⟨?_, trivial⟩
    intro v hv hnot u hu
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv_kept
    · rw [pyrPreds_leaf] at hu; simp at hu
    · exact absurd hv_kept hnot
  | kept, r + 1, c => by
    unfold pyrTraceAt
    have hL := pyrTraceAt_valid kept r c
    have hR := pyrTraceAt_valid (pyrEnc r c :: kept) r (c + 1)
    have hLR : isValidTrace pyrPreds (pyrTraceAt kept r c ++ pyrTraceAt (pyrEnc r c :: kept) r (c + 1)) := by
      apply isValidTrace_append_head pyrPreds _ _ (pyrTraceAt_ne_nil kept r c) hL hR
      rw [pyrTraceAt_last]
      cases htr : pyrTraceAt (pyrEnc r c :: kept) r (c + 1) with
      | nil => exact absurd htr (pyrTraceAt_ne_nil _ _ _)
      | cons hd tl =>
        have hhd := pyrTraceAt_head (pyrEnc r c :: kept) r (c + 1)
        rw [htr] at hhd
        simp only [List.headD] at hhd
        subst hhd
        intro v hv hnot _ _
        exact absurd hv hnot
    apply isValidTrace_append_singleton pyrPreds _ _ (by simp [pyrTraceAt_ne_nil]) hLR
    rw [getLastD_append_of_ne_nil _ _ (pyrTraceAt_ne_nil _ _ _), pyrTraceAt_last]
    intro v hv hnot u hu
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv_kept
    · rw [pyrPreds_step] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp
      · simp
    · exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv_kept)) hnot

/-- **Exact Height-`h` Pyramid Tightness Theorem:**
    For every `h : Nat`, `pyrTraceAt [] h 0` is a valid black-pebbling trace
    ending at `[pyrEnc h 0]` with peak space **exactly** `pyramidMinPebbles h = h + 1`. -/
theorem pyramid_exact_tightness (h : Nat) :
    isValidTrace pyrPreds (pyrTraceAt [] h 0) ∧
    (pyrTraceAt [] h 0).getLastD [] = [pyrEnc h 0] ∧
    maxPebbles (pyrTraceAt [] h 0) = pyramidMinPebbles h := by
  refine ⟨pyrTraceAt_valid [] h 0, pyrTraceAt_last [] h 0, ?_⟩
  rw [pyrTraceAt_maxPebbles, pyramidMinPebbles_eq]
  simp

/-- Verified tightness sweep across **`h ∈ {0, 1, 2, 4, 8, 16}`**. -/
theorem pyramid_tightness_sweep_0_1_2_4_8_16 :
    maxPebbles (pyrTraceAt [] 0 0) = 1 ∧
    maxPebbles (pyrTraceAt [] 1 0) = 2 ∧
    maxPebbles (pyrTraceAt [] 2 0) = 3 ∧
    maxPebbles (pyrTraceAt [] 4 0) = 5 ∧
    maxPebbles (pyrTraceAt [] 8 0) = 9 ∧
    maxPebbles (pyrTraceAt [] 16 0) = 17 := by
  exact ⟨by rw [pyrTraceAt_maxPebbles]; rfl,
         by rw [pyrTraceAt_maxPebbles]; rfl,
         by rw [pyrTraceAt_maxPebbles]; rfl,
         by rw [pyrTraceAt_maxPebbles]; rfl,
         by rw [pyrTraceAt_maxPebbles]; rfl,
         by rw [pyrTraceAt_maxPebbles]; rfl⟩

end Stage8PyramidTightness
