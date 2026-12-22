import DTBRCore

/-!
# AdapterCombinatorics — Inclusion-Exclusion & Pigeonhole Principle Importing `DTBRCore` (Pillar 3)
-/

namespace AdapterCombinatorics

open DTBRCore

-- Universal cleared inclusion-exclusion identity for indicator counts over 2 and 3 properties
theorem incl_excl_2 (a b : Bool) :
    ((if a || b then (1 : Int) else 0)) =
    (if a then 1 else 0) + (if b then 1 else 0) - (if a && b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem incl_excl_3 (a b c : Bool) :
    ((if a || b || c then (1 : Int) else 0)) =
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
    - (if a && b then 1 else 0) - (if a && c then 1 else 0) - (if b && c then 1 else 0)
    + (if a && b && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

-- Universal Pigeonhole Principle: no injection Fin 3 → Fin 2 (backs php_3_2_unsat.cnf!)
theorem php_3_2_no_inj (f : Fin 3 → Fin 2) :
    ∃ i j : Fin 3, i ≠ j ∧ f i = f j := by
  by_cases e01 : f 0 = f 1
  · exact ⟨0, 1, by decide, e01⟩
  · by_cases e02 : f 0 = f 2
    · exact ⟨0, 2, by decide, e02⟩
    · refine ⟨1, 2, by decide, ?_⟩
      apply Fin.ext
      have h0 : (f 0).val < 2 := (f 0).isLt
      have h1 : (f 1).val < 2 := (f 1).isLt
      have h2 : (f 2).val < 2 := (f 2).isLt
      have n01 : (f 0).val ≠ (f 1).val := fun h => e01 (Fin.ext h)
      have n02 : (f 0).val ≠ (f 2).val := fun h => e02 (Fin.ext h)
      omega

-- Sharp negative control: when codomain matches domain (Fin 2 → Fin 2), an injection EXISTS
theorem eq_card_has_inj : ∃ f : Fin 2 → Fin 2, ∀ i j : Fin 2, f i = f j → i = j := by
  exact ⟨id, fun _ _ h => h⟩

def phpStratum : VerifiedStratum where
  name := "pigeonhole_3_2_collision_free_false"
  α := Nat
  op := fun n => n + 1
  inv := fun n => n ≥ 3
  preserves := fun _ h => by omega
  negWitness := 2
  negBreaks := by decide

end AdapterCombinatorics
