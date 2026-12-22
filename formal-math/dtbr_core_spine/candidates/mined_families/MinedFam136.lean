import DTBRCore
namespace MinedFam136
open DTBRCore
def c8Act (a x : Nat) : Nat := (a + x) % 8
def c8Fix (a : Nat) : Nat := ((List.range 8).filter (fun x => c8Act a x == x)).length
theorem c8_id : ∀ x : Fin 8, c8Act 0 x.val = x.val := by decide
theorem c8_assoc : ∀ a b x : Fin 8, c8Act (c8Act a.val b.val) x.val = c8Act a.val (c8Act b.val x.val) := by decide
theorem c8_fix_zero : c8Fix 0 = 8 := by decide
theorem c8_fix_g : c8Fix 6 = 0 := by decide
theorem c8_order_closed (a x : Nat) : c8Act a x < 8 := Nat.mod_lt _ (by decide)
theorem c8_burnside : (c8Fix 0 : Nat) = 8 * 1 := by decide
theorem c8_stab_mul : ∀ k : Nat, k * (8 / 1) = k * 8 := by intro k; omega
theorem c8_comm : ∀ a b : Nat, c8Act a b = c8Act b a := by intro a b; unfold c8Act; rw [Nat.add_comm]
theorem c8_extra_witness : ((List.range 8).filter (fun x => (4+x)%8 == x)).length = 0 := by decide
def c8Stratum : VerifiedStratum where
  name := "MinedFam136_c8Stratum"
  α := Nat
  op := c8Act 6
  inv := fun x => x < 8
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 8
  negBreaks := by decide
end MinedFam136
