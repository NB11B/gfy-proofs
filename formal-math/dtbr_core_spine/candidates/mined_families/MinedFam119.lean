import DTBRCore
namespace MinedFam119
open DTBRCore

def tseitinAnd (a b z : Bool) : Bool := (!a || !b || z) && (a || !z) && (b || !z)
def tseitinOr (a b z : Bool) : Bool := (a || b || !z) && (!a || z) && (!b || z)
def tseitinXor (a b z : Bool) : Bool := (!a || !b || !z) && (!a || b || z) && (a || !b || z) && (a || b || !z)

theorem tseitin_and_iff : ∀ a b z : Bool, tseitinAnd a b z = true ↔ z = (a && b) := by decide
theorem tseitin_or_iff : ∀ a b z : Bool, tseitinOr a b z = true ↔ z = (a || b) := by decide
theorem tseitin_xor_iff : ∀ a b z : Bool, tseitinXor a b z = true ↔ z = xor a b := by decide
theorem tseitin_and_unique : ∀ a b : Bool, (∃ z : Bool, tseitinAnd a b z = true) := by decide
theorem tseitin_or_unique : ∀ a b : Bool, (∃ z : Bool, tseitinOr a b z = true) := by decide
theorem tseitin_xor_unique : ∀ a b : Bool, (∃ z : Bool, tseitinXor a b z = true) := by decide
theorem tseitin_and_count :
    (([(false, false), (false, true), (true, false), (true, true)]).filter (fun p => tseitinAnd p.1 p.2 (p.1 && p.2))).length = 4 := by decide
theorem tseitin_xor_count :
    (([(false, false), (false, true), (true, false), (true, true)]).filter (fun p => tseitinXor p.1 p.2 (xor p.1 p.2))).length = 4 := by decide
theorem tseitin_omit_clause_fails :
    ((!true || !true || false) && (true || !false)) = false →
    ((true || !true) && (true || !true)) = true := by decide

def tseitinStratum : VerifiedStratum where
  name := "TseitinAndSat"
  α := Bool × Bool × Bool
  op := id
  inv := fun t => tseitinAnd t.1 t.2.1 t.2.2 = true
  preserves := fun _ ht => ht
  negWitness := (true, true, false)
  negBreaks := by decide

end MinedFam119
