/-!
# SHADOWS-SPACE-001 (WP 6.170) — Formal Logic & Proof Complexity: Resolution Soundness (Family 3)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `resolution_sound`: universally, if `σ` satisfies `C1 ∪ {pos v}` and `C2 ∪ {neg v}`,
     then `σ` satisfies the resolvent `C1 ++ C2`!
  2. `empty_clause_unsat`: no assignment satisfies `[]`
  3. `unit_prop_refutation_sound`: `{{pos 0}, {neg 0}} ⊢ []` proves UNSAT
  4. `bad_drop_both_unsound`: negative control showing dropping non-complementary literals is unsound
  5. `resolution_complexity_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV83ResolutionComplexity

inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
deriving DecidableEq

def evalLit (σ : Nat → Bool) : Lit → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

def evalClause (σ : Nat → Bool) : List Lit → Prop
  | [] => False
  | l :: rest => evalLit σ l = true ∨ evalClause σ rest

theorem evalClause_append (σ : Nat → Bool) (c1 c2 : List Lit) :
    evalClause σ (c1 ++ c2) ↔ evalClause σ c1 ∨ evalClause σ c2 := by
  induction c1 with
  | nil => simp [evalClause]
  | cons l rest ih =>
    simp only [List.cons_append, evalClause, ih]
    exact or_assoc.symm

theorem resolution_sound (σ : Nat → Bool) (v : Nat) (c1 c2 : List Lit)
    (h1 : evalClause σ (.pos v :: c1))
    (h2 : evalClause σ (.neg v :: c2)) :
    evalClause σ (c1 ++ c2) := by
  rw [evalClause_append]
  cases hσ : σ v with
  | false =>
    simp only [evalClause, evalLit, hσ] at h1
    cases h1 with
    | inl hfalse => cases hfalse
    | inr hc1 => exact Or.inl hc1
  | true =>
    simp only [evalClause, evalLit, hσ] at h2
    cases h2 with
    | inl hfalse => cases hfalse
    | inr hc2 => exact Or.inr hc2

theorem empty_clause_unsat : ¬ ∃ σ : Nat → Bool, evalClause σ [] := by
  intro ⟨_, h⟩
  exact h

theorem unit_prop_refutation_sound (σ : Nat → Bool)
    (h1 : evalClause σ [.pos 0]) (h2 : evalClause σ [.neg 0]) : False :=
  resolution_sound σ 0 [] [] h1 h2

theorem bad_drop_both_unsound :
    ∃ σ : Nat → Bool, evalClause σ [.pos 0] ∧ evalClause σ [.pos 0] ∧ ¬ evalClause σ [] := by
  refine ⟨fun _ => true, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · intro h; exact h

theorem resolution_complexity_master :
    (∀ σ : Nat → Bool, ∀ v : Nat, ∀ c1 c2 : List Lit,
      evalClause σ (.pos v :: c1) → evalClause σ (.neg v :: c2) → evalClause σ (c1 ++ c2)) ∧
    (¬ ∃ σ : Nat → Bool, evalClause σ []) ∧
    (∀ σ : Nat → Bool, evalClause σ [.pos 0] → evalClause σ [.neg 0] → False) ∧
    (∃ σ : Nat → Bool, evalClause σ [.pos 0] ∧ evalClause σ [.pos 0] ∧ ¬ evalClause σ []) := by
  exact ⟨resolution_sound, empty_clause_unsat, unit_prop_refutation_sound, bad_drop_both_unsound⟩

end DTBROrderNV83ResolutionComplexity
