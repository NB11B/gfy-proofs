import DTBRCore
namespace MinedFam133
open DTBRCore
def c5Act (a x : Nat) : Nat := (a + x) % 5
def c5Fix (a : Nat) : Nat := ((List.range 5).filter (fun x => c5Act a x == x)).length
theorem c5_id : ∀ x : Fin 5, c5Act 0 x.val = x.val := by decide
theorem c5_assoc : ∀ a b x : Fin 5, c5Act (c5Act a.val b.val) x.val = c5Act a.val (c5Act b.val x.val) := by decide
theorem c5_fix_zero : c5Fix 0 = 5 := by decide
theorem c5_fix_g : c5Fix 3 = 0 := by decide
theorem c5_order_closed (a x : Nat) : c5Act a x < 5 := Nat.mod_lt _ (by decide)
theorem c5_burnside : (c5Fix 0 : Nat) = 5 * 1 := by decide
theorem c5_stab_mul : ∀ k : Nat, k * (5 / 1) = k * 5 := by intro k; omega
theorem c5_comm : ∀ a b : Nat, c5Act a b = c5Act b a := by intro a b; unfold c5Act; rw [Nat.add_comm]
theorem c5_extra_witness : ((List.range 5).filter (fun x => (2+x)%5 == x)).length = 0 := by decide
def c5Stratum : VerifiedStratum where
  name := "MinedFam133_c5Stratum"
  α := Nat
  op := c5Act 3
  inv := fun x => x < 5
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 5
  negBreaks := by decide
end MinedFam133
