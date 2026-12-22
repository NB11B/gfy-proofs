import DTBRCore
namespace MinedFam103
open DTBRCore

def catSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => catSum f k + f k
def catGo : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | fuel + 1, n + 1 => catSum (fun i => catGo fuel i * catGo fuel (n - i)) (n + 1)
def cat (n : Nat) : Nat := catGo n n

theorem cat_0 : cat 0 = 1 := by decide
theorem cat_1 : cat 1 = 1 := by decide
theorem cat_2 : cat 2 = 2 := by decide
theorem cat_3 : cat 3 = 5 := by decide
theorem cat_4 : cat 4 = 14 := by decide
theorem cat_5 : cat 5 = 42 := by decide
theorem cat_6 : cat 6 = 132 := by decide
theorem cat_3_not_even : cat 3 % 2 ≠ 0 := by decide
theorem cat_dyck_balance_3 : 0 ≤ (1 : Int) ∧ 0 ≤ 1 + 1 ∧ 0 ≤ 1 + 1 - 1 ∧ 1 + 1 - 1 - 1 = 0 := by decide

def catalanStratum : VerifiedStratum where
  name := "CatalanOddWitness"
  α := Nat
  op := fun x => x + 2
  inv := fun x => x % 2 = 1
  preserves := fun _ hx => by omega
  negWitness := 2
  negBreaks := by decide

end MinedFam103
