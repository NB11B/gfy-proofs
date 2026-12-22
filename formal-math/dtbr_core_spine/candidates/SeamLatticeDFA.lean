import DTBRCore
import AdapterLattice
import AdapterCategoryDFA

/-!
# SeamLatticeDFA — Cross-Seam Bridge: Pillar 1 (Closure/Order) × Pillar 6 (Category/DFA)

Literally `import`s `DTBRCore`, `AdapterLattice`, and `AdapterCategoryDFA`.
Pairs `ClosureOp` fixed-point idempotence (`ceilEvenClosure`) with endomorphism
category associativity, `foldOps` functoriality, and the even-ones parity DFA.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace SeamLatticeDFA

open DTBRCore AdapterLattice AdapterCategoryDFA

theorem closure_and_dfa_functor_laws :
    (∀ x : Nat, ceilEvenClosure.cl (ceilEvenClosure.cl x) = ceilEvenClosure.cl x) ∧
    (∀ xs ys : List (DTBR4 → DTBR4), ∀ x : DTBR4,
      foldOps (xs ++ ys) x = foldOps ys (foldOps xs x)) ∧
    (∀ q : Bool, ∀ u v : List Bool,
      dfaRun q (u ++ v) = dfaRun (dfaRun q u) v) :=
  ⟨closure_image_is_fixed_point ceilEvenClosure, foldOps_append, dfa_append_state⟩

theorem seam_lattice_dfa_both_neg_controls :
    (¬ (∀ n : Nat, n ≤ n - 1)) ∧ (dfaAccepts [true] = false) :=
  ⟨bad_dec_not_extensive, dfa_rejects_single_true⟩

def seamLatticeDfaStratum : VerifiedStratum where
  name := "seam_lattice_closure_dfa_parity"
  α := Nat
  op := ceilEven
  inv := fun n => n % 2 = 0
  preserves := fun n _ => by unfold ceilEven; split <;> omega
  negWitness := 1
  negBreaks := by decide

end SeamLatticeDFA
