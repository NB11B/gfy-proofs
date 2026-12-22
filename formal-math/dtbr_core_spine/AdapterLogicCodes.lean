import DTBRCore

/-!
# AdapterLogicCodes — Logic (Resolution) & Error-Correcting Codes on `DTBRCore.VerifiedStratum`

Brings formal logic and coding theory directly onto the shared `DTBRCore` spine contract
with machine-checked positive preservation and negative controls.
-/

namespace AdapterLogicCodes

open DTBRCore

inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit

def evalLit (σ : Nat → Bool) : Lit → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

def evalClause (σ : Nat → Bool) : List Lit → Prop
  | [] => False
  | l :: rest => evalLit σ l = true ∨ evalClause σ rest

theorem resolution_sound (σ : Nat → Bool) (v : Nat) (c1 c2 : List Lit)
    (h1 : evalClause σ (.pos v :: c1)) (h2 : evalClause σ (.neg v :: c2)) :
    evalClause σ (c1 ++ c2) := by
  have app_iff : ∀ a b : List Lit, evalClause σ (a ++ b) ↔ evalClause σ a ∨ evalClause σ b := by
    intro a b
    induction a with
    | nil => simp [evalClause]
    | cons l r ih => simp only [List.cons_append, evalClause, ih]; exact or_assoc.symm
  rw [app_iff]
  cases hσ : σ v with
  | false =>
    simp only [evalClause, evalLit, hσ] at h1
    cases h1 with
    | inl hf => cases hf
    | inr hc1 => exact Or.inl hc1
  | true =>
    simp only [evalClause, evalLit, hσ] at h2
    cases h2 with
    | inl hf => cases hf
    | inr hc2 => exact Or.inr hc2

def resolutionStratum : VerifiedStratum where
  name := "propositional_resolution_sat"
  α := List Lit
  op := fun c => .pos 0 :: c
  inv := fun c => evalClause (fun _ => true) c
  preserves := fun _ _ => Or.inl rfl
  negWitness := []
  negBreaks := fun h => h

-- Even-parity code on DTBR4 (w0 + w1 + w2 + w3 ≡ 0 mod 2)
def evenParity (s : DTBR4) : Prop := (s.w0 + s.w1 + s.w2 + s.w3) % 2 = 0

def parityStratum : VerifiedStratum where
  name := "dtbr4_even_parity_code"
  α := DTBR4
  op := fun s => ⟨s.w0 + 1, s.w1 + 1, s.w2, s.w3⟩
  inv := evenParity
  preserves := fun s hs => by
    cases s
    simp only [evenParity] at hs ⊢
    omega
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by
    unfold evenParity
    decide

end AdapterLogicCodes
