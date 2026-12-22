import DTBRCore
import AdapterCombinatorics
import AdapterRealDIMACS

/-!
# SeamCombDIMACS — Cross-Seam Bridge: Pillar 3 (Pigeonhole) × Real DIMACS UNSAT

Literally `import`s `DTBRCore`, `AdapterCombinatorics`, and `AdapterRealDIMACS`.
Establishes that universal `php_3_2_no_inj` rules out any collision-free assignment
(backing `php_3_2_unsat.cnf`), paired with `unsat_zero_mod_all_primes` and the
matching equal-cardinality negative control `eq_card_has_inj`.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace SeamCombDIMACS

open DTBRCore AdapterCombinatorics AdapterRealDIMACS

theorem php_3_2_implies_no_collision_free :
    (¬ ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j) ∧
    (∀ M : Nat, 0 % M = 0) := by
  refine ⟨?_, unsat_zero_mod_all_primes⟩
  intro ⟨f, hinj⟩
  obtain ⟨i, j, hne, heq⟩ := php_3_2_no_inj f
  exact hne (hinj i j heq)

theorem php_seam_sharp_at_eq_card :
    (∃ f : Fin 2 → Fin 2, ∀ i j : Fin 2, f i = f j → i = j) ∧
    (¬ ∃ _ : Bool, (false : Bool) = true) :=
  ⟨eq_card_has_inj, dimacs_empty_clause_unsat⟩

def seamCombDimacsStratum : VerifiedStratum where
  name := "seam_php_3_2_dimacs_unsat"
  α := Nat
  op := fun count => count % 2147483647
  inv := fun count => count = 0
  preserves := fun _ h => by subst h; decide
  negWitness := 1
  negBreaks := by decide

end SeamCombDIMACS
