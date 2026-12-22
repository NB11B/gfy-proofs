import DTBRCore
namespace MinedFam140
open DTBRCore
def c12Act (a x : Nat) : Nat := (a + x) % 12
def c12Fix (a : Nat) : Nat := ((List.range 12).filter (fun x => c12Act a x == x)).length
theorem c12_id : ∀ x : Fin 12, c12Act 0 x.val = x.val := by decide
theorem c12_assoc : ∀ a b x : Fin 12, c12Act (c12Act a.val b.val) x.val = c12Act a.val (c12Act b.val x.val) := by decide
theorem c12_fix_zero : c12Fix 0 = 12 := by decide
theorem c12_fix_g : c12Fix 5 = 0 := by decide
theorem c12_order_closed (a x : Nat) : c12Act a x < 12 := Nat.mod_lt _ (by decide)
theorem c12_burnside : (c12Fix 0 : Nat) = 12 * 1 := by decide
theorem c12_stab_mul : ∀ k : Nat, k * (12 / 1) = k * 12 := by intro k; omega
theorem c12_comm : ∀ a b : Nat, c12Act a b = c12Act b a := by intro a b; unfold c12Act; rw [Nat.add_comm]
theorem c12_extra_witness : ((List.range 12).filter (fun x => (6+x)%12 == x)).length = 0 := by decide
def c12Stratum : VerifiedStratum where
  name := "MinedFam140_c12Stratum"
  α := Nat
  op := c12Act 5
  inv := fun x => x < 12
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 12
  negBreaks := by decide
end MinedFam140
