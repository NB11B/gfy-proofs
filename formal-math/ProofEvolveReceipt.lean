/-!
# PROOFEVOLVE-RECEIPT-001 — Kernel-Checked Schema Recombination (Lean 4)

Mathlib-free Lean 4.37.1 kernel model of the ProofEvolve-style schema store:
  - A `Schema` enters the store only when `verified = true` and `sorryFree = true`.
  - `applySchema` succeeds iff `s.conclusion = goal` (exact definitional equality
    on structured `GoalType`, never label/similarity matching).
  - Leftover `s.premises` remain explicitly returned as `UNFINISHED` residual goals.
  - A root closes with zero unfinished goals iff the residual list is empty.

Zero `sorry`, zero custom axioms, zero floating-point numbers.
-/

namespace ProofEvolveReceipt

/-- Structured typed goal (never a bare human label). -/
structure GoalType where
  family : String
  domain : String
  exactQ : String
  deriving DecidableEq, Repr

/-- Candidate sub-receipt emitted by a frozen proposer. -/
structure Schema where
  schemaId : String
  premises : List GoalType
  conclusion : GoalType
  verified : Bool
  sorryFree : Bool
  retained : Bool
  deriving DecidableEq, Repr

/-- Admission gate: only verified, sorry-free, retained-fraction schemas enter. -/
def admit (s : Schema) : Option Schema :=
  if s.verified && s.sorryFree && s.retained then some s else none

theorem admitted_is_closed {s t : Schema} (h : admit s = some t) :
    t.verified = true ∧ t.sorryFree = true ∧ t.retained = true := by
  unfold admit at h
  split at h
  · rename_i hcond
    cases h
    simp [Bool.and_eq_true] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
  · cases h

theorem unverified_rejected (s : Schema) (hv : s.verified = false) :
    admit s = none := by
  simp [admit, hv]

theorem sorry_rejected (s : Schema) (hs : s.sorryFree = false) :
    admit s = none := by
  simp [admit, hs]

/-- Result of typed schema application: explicit residual `UNFINISHED` premises. -/
structure RecombResult where
  goal : GoalType
  schemaId : String
  unfinished : List GoalType
  deriving DecidableEq, Repr

/-- Strictly typed recombination: applies `s` only when `s.conclusion = goal`. -/
def applySchema (s : Schema) (goal : GoalType) : Option RecombResult :=
  if s.verified && s.sorryFree && s.retained && (s.conclusion == goal) then
    some { goal := goal, schemaId := s.schemaId, unfinished := s.premises }
  else
    none

theorem apply_matches_goal {s : Schema} {g : GoalType} {r : RecombResult}
    (h : applySchema s g = some r) :
    s.conclusion = g ∧ r.unfinished = s.premises := by
  unfold applySchema at h
  split at h
  · rename_i hcond
    cases h
    simp [Bool.and_eq_true] at hcond
    exact ⟨hcond.2, rfl⟩
  · cases h

/-- Name/family similarity without exact `GoalType` equality is rejected. -/
theorem name_match_insufficient :
    let g1 : GoalType := ⟨"thirds", "dyadic_2_2", "2/4"⟩
    let g2 : GoalType := ⟨"thirds", "ternary_3", "2/3"⟩
    let s  : Schema := ⟨"thirds_lemma_like", [], g1, true, true, true⟩
    g1.family = g2.family ∧ applySchema s g2 = none := by
  refine ⟨rfl, ?_⟩
  decide

/-- A recombined receipt is completely closed iff zero `UNFINISHED` premises remain. -/
def isClosed (r : RecombResult) : Bool := r.unfinished.isEmpty

theorem closed_iff_no_unfinished (r : RecombResult) :
    isClosed r = true ↔ r.unfinished = [] := by
  simp [isClosed, List.isEmpty_iff]

/-- Schema-library monotonicity: appending a newly admitted schema preserves all prior entries. -/
def insertSchema (lib : List Schema) (s : Schema) : List Schema :=
  match admit s with
  | some t => t :: lib
  | none => lib

theorem library_monotone (lib : List Schema) (s x : Schema) (hx : x ∈ lib) :
    x ∈ insertSchema lib s := by
  unfold insertSchema
  cases admit s with
  | none => exact hx
  | some t => exact List.mem_cons_of_mem t hx

end ProofEvolveReceipt
