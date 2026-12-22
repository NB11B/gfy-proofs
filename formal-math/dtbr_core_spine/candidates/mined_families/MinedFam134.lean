import DTBRCore
namespace MinedFam134
open DTBRCore
def c6Act (a x : Nat) : Nat := (a + x) % 6
def c6Fix (a : Nat) : Nat := ((List.range 6).filter (fun x => c6Act a x == x)).length
theorem c6_id : ∀ x : Fin 6, c6Act 0 x.val = x.val := by decide
theorem c6_assoc : ∀ a b x : Fin 6, c6Act (c6Act a.val b.val) x.val = c6Act a.val (c6Act b.val x.val) := by decide
theorem c6_fix_zero : c6Fix 0 = 6 := by decide
theorem c6_fix_g : c6Fix 4 = 0 := by decide
theorem c6_order_closed (a x : Nat) : c6Act a x < 6 := Nat.mod_lt _ (by decide)
theorem c6_burnside : (c6Fix 0 : Nat) = 6 * 1 := by decide
theorem c6_stab_mul : ∀ k : Nat, k * (6 / 1) = k * 6 := by intro k; omega
theorem c6_comm : ∀ a b : Nat, c6Act a b = c6Act b a := by intro a b; unfold c6Act; rw [Nat.add_comm]
theorem c6_extra_witness : ((List.range 6).filter (fun x => (3+x)%6 == x)).length = 0 := by decide
def c6Stratum : VerifiedStratum where
  name := "MinedFam134_c6Stratum"
  α := Nat
  op := c6Act 4
  inv := fun x => x < 6
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 6
  negBreaks := by decide
end MinedFam134
