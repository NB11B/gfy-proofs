import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage9ResolutionEntry

/-!
# Stage9PigeonholeCNF

Pure-`Nat` **Pigeonhole Principle (`PHP_{n+1}^n`) CNF** reusing
`Stage5InclusionPigeonholeShannon.encoder_collision_of_gt_keyVol`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. Variable encoding `phpVar n i j := i * n + j` (pigeon `i ∈ [0..n]`, hole `j ∈ [0..n-1]`).
  2. `phpCNF n`:
     - pigeon-must-fly clauses `⋁_{j < n} x_{i, j}` (width `n`),
     - hole-exclusivity clauses `¬x_{i1, j} ∨ ¬x_{i2, j}` for `i1 < i2` (width `2`).
  3. **`php_pow2_unsat_via_stage5`:** for ANY `k : Nat` (`n = keyVol k = 2^k` holes,
     `n + 1` pigeons), ANY assignment `α` satisfying `phpCNF (keyVol k)` induces a
     hole-assignment function violating `Stage5InclusionPigeonholeShannon.encoder_collision_of_gt_keyVol`
     — proving `evalCNF α (phpCNF (keyVol k)) = false` with zero duplicated pigeonhole combinatorics.
  4. Verified concrete clause-count & width sweep across **`n ∈ {1, 2, 3, 4}`** (`php_sweep_1_2_3_4`).
-/

namespace Stage9PigeonholeCNF

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon Stage9ResolutionEntry

/-- Variable index for "pigeon `i` flies into hole `j`" (with `n` holes). -/
def phpVar (n i j : Nat) : Nat := i * n + j

/-- Pigeon `i` must occupy at least one hole `0 ≤ j < n`. -/
def pigeonClause (n i : Nat) : Clause :=
  (List.range n).map (fun j => (phpVar n i j, true))

/-- All pigeon-must-fly clauses for `n + 1` pigeons and `n` holes. -/
def pigeonClauses (n : Nat) : List Clause :=
  (List.range (n + 1)).map (pigeonClause n)

/-- No two distinct pigeons `i1 < i2` may share hole `j`. -/
def holePairClauses (n : Nat) : List Clause :=
  (List.range (n + 1)).flatMap fun i1 =>
    (List.range (n + 1)).flatMap fun i2 =>
      if i1 < i2 then
        (List.range n).map fun j => [(phpVar n i1 j, false), (phpVar n i2 j, false)]
      else []

/-- Full `PHP_{n+1}^n` CNF formula. -/
def phpCNF (n : Nat) : List Clause :=
  pigeonClauses n ++ holePairClauses n

theorem pigeonClause_width (n i : Nat) :
    clauseWidth (pigeonClause n i) = n := by
  unfold clauseWidth pigeonClause
  simp [List.length_map, List.length_range]

/-- Helper: extract a chosen hole `j < n` from a satisfied `pigeonClause n i`. -/
private theorem exists_hole_of_pigeon_sat (α : Assignment) (n i : Nat)
    (hsat : evalClause α (pigeonClause n i) = true) :
    ∃ j < n, α (phpVar n i j) = true := by
  unfold evalClause pigeonClause at hsat
  rw [List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_ev⟩ := hsat
  rw [List.mem_map] at hl_mem
  obtain ⟨j, hj_mem, rfl⟩ := hl_mem
  rw [List.mem_range] at hj_mem
  refine ⟨j, hj_mem, ?_⟩
  unfold evalLit at hl_ev
  simpa using hl_ev

/-- Helper: from a satisfied `holePairClauses n`, two pigeons `i1 < i2` cannot both pick `j`. -/
private theorem not_both_in_hole_of_sat (α : Assignment) (n i1 i2 j : Nat)
    (hi1 : i1 < n + 1) (hi2 : i2 < n + 1) (hlt : i1 < i2) (hj : j < n)
    (hsat : evalCNF α (holePairClauses n) = true) :
    ¬ (α (phpVar n i1 j) = true ∧ α (phpVar n i2 j) = true) := by
  intro ⟨h1, h2⟩
  have hmem : [(phpVar n i1 j, false), (phpVar n i2 j, false)] ∈ holePairClauses n := by
    unfold holePairClauses
    rw [List.mem_flatMap]
    refine ⟨i1, List.mem_range.mpr hi1, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨i2, List.mem_range.mpr hi2, ?_⟩
    rw [ite_eq_left hlt, List.mem_map]
    exact ⟨j, List.mem_range.mpr hj, rfl⟩
  unfold evalCNF at hsat
  have hcl := (List.all_eq_true.mp hsat) _ hmem
  unfold evalClause at hcl
  simp [evalLit, h1, h2] at hcl

/-- **Exact Unsatisfiability of `PHP_{2^k + 1}^{2^k}` via Stage 5 Pigeonhole:**
    routes any satisfying assignment directly through
    `Stage5InclusionPigeonholeShannon.encoder_collision_of_gt_keyVol`. -/
theorem php_pow2_unsat_via_stage5 (k : Nat) (α : Assignment) :
    evalCNF α (phpCNF (keyVol k)) = false := by
  classical
  cases hF : evalCNF α (phpCNF (keyVol k)) with
  | false => rfl
  | true =>
    let n := keyVol k
    have hsplit : evalCNF α (pigeonClauses n) = true ∧ evalCNF α (holePairClauses n) = true := by
      unfold evalCNF phpCNF at hF
      rw [List.all_append, Bool.and_eq_true] at hF
      exact hF
    -- Extract a total encoder enc : Nat → Nat choosing a hole j < n for each pigeon i < n + 1
    let enc : Nat → Nat := fun i =>
      if h : ∃ j < n, α (phpVar n i j) = true then Classical.choose h else 0
    have hpos : 0 < n := Nat.pow_pos (by decide)
    have hbound : ∀ i ∈ List.range (n + 1), enc i < keyVol k := by
      intro i _
      dsimp only [enc]
      by_cases h : ∃ j < n, α (phpVar n i j) = true
      · rw [dite_eq_left h]; exact (Classical.choose_spec h).1
      · rw [dite_eq_right h]; exact hpos
    have hgt : keyVol k < (List.range (n + 1)).length := by
      rw [List.length_range]; show n < n + 1; omega
    have hcol := encoder_collision_of_gt_keyVol (List.range (n + 1)) List.nodup_range enc k hbound hgt
    obtain ⟨i1, hi1_mem, i2, hi2_mem, hne, heq⟩ := hcol
    have hi1 : i1 < n + 1 := List.mem_range.mp hi1_mem
    have hi2 : i2 < n + 1 := List.mem_range.mp hi2_mem
    have hsat_p : ∀ i < n + 1, ∃ j < n, α (phpVar n i j) = true := by
      intro i hi
      have hmem : pigeonClause n i ∈ pigeonClauses n :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact exists_hole_of_pigeon_sat α n i ((List.all_eq_true.mp hsplit.1) _ hmem)
    have hp1 := hsat_p i1 hi1
    have hp2 := hsat_p i2 hi2
    have henc1 : enc i1 < n ∧ α (phpVar n i1 (enc i1)) = true := by
      dsimp only [enc]; rw [dite_eq_left hp1]; exact Classical.choose_spec hp1
    have henc2 : enc i2 < n ∧ α (phpVar n i2 (enc i2)) = true := by
      dsimp only [enc]; rw [dite_eq_left hp2]; exact Classical.choose_spec hp2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
    · have hbad := not_both_in_hole_of_sat α n i1 i2 (enc i1) hi1 hi2 hlt henc1.1 hsplit.2
      exact absurd ⟨henc1.2, heq ▸ henc2.2⟩ hbad
    · have hbad := not_both_in_hole_of_sat α n i2 i1 (enc i2) hi2 hi1 hgt' henc2.1 hsplit.2
      exact absurd ⟨henc2.2, heq.symm ▸ henc1.2⟩ hbad

/-- Zero-axiom concrete clause-count & pigeon-clause width sweep across **`n ∈ {1, 2, 3, 4}`**. -/
theorem php_sweep_1_2_3_4 :
    ((phpCNF 1).length = 3 ∧ clauseWidth (pigeonClause 1 0) = 1) ∧
    ((phpCNF 2).length = 9 ∧ clauseWidth (pigeonClause 2 0) = 2) ∧
    ((phpCNF 3).length = 22 ∧ clauseWidth (pigeonClause 3 0) = 3) ∧
    ((phpCNF 4).length = 45 ∧ clauseWidth (pigeonClause 4 0) = 4) := by
  decide

end Stage9PigeonholeCNF
