import DTBRCore
import Stage8DAGPebbling
import Stage8PyramidTightness
import Stage8ClosedFormAndGrid

/-!
# Stage8Grid2Row

Multi-row 2D grid DAG pebbling witness extending `Stage8ClosedFormAndGrid`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  - `grid2RowTrace n`: valid sliding 2-row trace on `gridPreds` computing
    row `0` and row `1` through column `n`, ending at `[pyrEnc 0 n, pyrEnc 1 n]`.
  - **`grid2RowTrace_valid`:** for ALL `n : Nat`,
    `isValidTrace gridPreds (grid2RowTrace n)`,
    `maxPebbles (grid2RowTrace n) ≤ 3`, and
    `pyrEnc 1 n ∈ (grid2RowTrace n).getLastD []`.
  - Verified concrete sweep across **`n ∈ {0, 1, 2, 4, 8, 16}`**.
-/

namespace Stage8Grid2Row

open Stage8DAGPebbling Stage8PyramidTightness Stage8ClosedFormAndGrid

theorem gridPreds_col0_step (r : Nat) :
    gridPreds (pyrEnc (r + 1) 0) = [pyrEnc r 0] := by
  unfold gridPreds
  simp only [pyrEnc_ne_zero (r + 1) 0, ↓reduceIte, pyrDec_pyrEnc]

private theorem maxPebbles_app_2r :
    ∀ (xs ys : List (List Nat)),
      maxPebbles (xs ++ ys) = max (maxPebbles xs) (maxPebbles ys)
  | [], ys => by simp [maxPebbles]
  | x :: rest, ys => by simp [maxPebbles, maxPebbles_app_2r rest ys, Nat.max_assoc]

private theorem getLastD_app_2r :
    ∀ (xs ys : List (List Nat)), ys ≠ [] → (xs ++ ys).getLastD [] = ys.getLastD []
  | [], _, _ => rfl
  | [_], _ :: _, _ => by simp [List.getLastD]
  | _ :: x' :: r', ys, hne => getLastD_app_2r (x' :: r') ys hne

private theorem isValidTrace_app_head_2r (preds : Nat → List Nat) :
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
  | [_], _ :: _, _, _, h2, hlink => by
    simp only [List.singleton_append, isValidTrace]
    exact ⟨hlink, h2⟩
  | _ :: c1' :: r1, t2, _, h1, h2, hlink => by
    simp only [List.cons_append, isValidTrace]
    refine ⟨h1.1, isValidTrace_app_head_2r preds (c1' :: r1) t2 (by simp) h1.2 h2 ?_⟩
    simpa [List.getLastD] using hlink

/-- Sliding 2-row 3-pebble trace along the `2 × (n + 1)` grid DAG,
    maintaining the invariant `last = [pyrEnc 0 n, pyrEnc 1 n]`. -/
def grid2RowTrace : Nat → List (List Nat)
  | 0 => [[], [pyrEnc 0 0], [pyrEnc 0 0, pyrEnc 1 0]]
  | c + 1 =>
    grid2RowTrace c ++
    [ [pyrEnc 0 (c + 1), pyrEnc 0 c, pyrEnc 1 c]
    , [pyrEnc 0 (c + 1), pyrEnc 1 c]
    , [pyrEnc 1 (c + 1), pyrEnc 0 (c + 1), pyrEnc 1 c]
    , [pyrEnc 0 (c + 1), pyrEnc 1 (c + 1)]
    ]

theorem grid2RowTrace_ne_nil (n : Nat) : grid2RowTrace n ≠ [] := by
  cases n <;> simp [grid2RowTrace]

theorem grid2RowTrace_last (n : Nat) :
    (grid2RowTrace n).getLastD [] = [pyrEnc 0 n, pyrEnc 1 n] := by
  cases n with
  | zero => rfl
  | succ c =>
    unfold grid2RowTrace
    rw [getLastD_app_2r _ _ (by simp)]
    rfl

theorem grid2RowTrace_maxPebbles_le_3 : ∀ n : Nat, maxPebbles (grid2RowTrace n) ≤ 3
  | 0 => by simp [grid2RowTrace, maxPebbles]
  | c + 1 => by
    have ih := grid2RowTrace_maxPebbles_le_3 c
    unfold grid2RowTrace
    rw [maxPebbles_app_2r]
    have htail : maxPebbles
        [ [pyrEnc 0 (c + 1), pyrEnc 0 c, pyrEnc 1 c]
        , [pyrEnc 0 (c + 1), pyrEnc 1 c]
        , [pyrEnc 1 (c + 1), pyrEnc 0 (c + 1), pyrEnc 1 c]
        , [pyrEnc 0 (c + 1), pyrEnc 1 (c + 1)]
        ] = 3 := by simp [maxPebbles]
    rw [htail]
    omega

/-- **Multi-Row 2D Grid Upper Bound:**
    For ALL `n : Nat`, `grid2RowTrace n` is a valid `gridPreds` trace computing
    `(1, n)` in peak space **`≤ 3`**. -/
theorem grid2RowTrace_valid :
    ∀ n : Nat,
      isValidTrace gridPreds (grid2RowTrace n) ∧
      maxPebbles (grid2RowTrace n) ≤ 3 ∧
      pyrEnc 1 n ∈ (grid2RowTrace n).getLastD []
  | 0 => by
    refine ⟨?_, grid2RowTrace_maxPebbles_le_3 0, by rw [grid2RowTrace_last]; simp⟩
    unfold grid2RowTrace isValidTrace
    refine ⟨?_, ?_, trivial⟩
    · intro v hv hnot u hu
      simp only [List.mem_singleton] at hv; subst hv
      rw [gridPreds_origin] at hu; simp at hu
    · intro v hv hnot u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact absurd (by simp) hnot
      · rw [gridPreds_col0_step] at hu
        simp only [List.mem_singleton] at hu; subst hu; simp
  | c + 1 => by
    have ih := grid2RowTrace_valid c
    refine ⟨?_, grid2RowTrace_maxPebbles_le_3 (c + 1), by rw [grid2RowTrace_last]; simp⟩
    unfold grid2RowTrace
    apply isValidTrace_app_head_2r gridPreds _ _ (grid2RowTrace_ne_nil c) ih.1
    · unfold isValidTrace
      refine ⟨?_, ?_, ?_, trivial⟩
      · intro v hv hnot _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact absurd (by simp) hnot
      · intro v hv hnot u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · rw [gridPreds_interior] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp
        · exact absurd (by simp) hnot
        · exact absurd (by simp) hnot
      · intro v hv hnot _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact absurd (by simp) hnot
    · rw [grid2RowTrace_last]
      intro v hv hnot u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rw [gridPreds_row0_step] at hu
        simp only [List.mem_singleton] at hu; subst hu; simp
      · exact absurd (by simp) hnot
      · exact absurd (by simp) hnot

theorem grid2Row_sweep_2_4_8_16 :
    maxPebbles (grid2RowTrace 2) ≤ 3 ∧
    maxPebbles (grid2RowTrace 4) ≤ 3 ∧
    maxPebbles (grid2RowTrace 8) ≤ 3 ∧
    maxPebbles (grid2RowTrace 16) ≤ 3 :=
  ⟨grid2RowTrace_maxPebbles_le_3 2,
   grid2RowTrace_maxPebbles_le_3 4,
   grid2RowTrace_maxPebbles_le_3 8,
   grid2RowTrace_maxPebbles_le_3 16⟩

end Stage8Grid2Row
