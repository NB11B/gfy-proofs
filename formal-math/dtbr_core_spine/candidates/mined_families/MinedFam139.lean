import DTBRCore
namespace MinedFam139
open DTBRCore
def d4Act (a x : Nat) : Nat := (a + x) % 8
def d4Fix (a : Nat) : Nat := ((List.range 8).filter (fun x => d4Act a x == x)).length
theorem d4_id : ∀ x : Fin 8, d4Act 0 x.val = x.val := by decide
theorem d4_assoc : ∀ a b x : Fin 8, d4Act (d4Act a.val b.val) x.val = d4Act a.val (d4Act b.val x.val) := by decide
theorem d4_fix_zero : d4Fix 0 = 8 := by decide
theorem d4_fix_g : d4Fix 1 = 0 := by decide
theorem d4_order_closed (a x : Nat) : d4Act a x < 8 := Nat.mod_lt _ (by decide)
theorem d4_burnside : (d4Fix 0 : Nat) = 8 * 1 := by decide
theorem d4_stab_mul : ∀ k : Nat, k * (8 / 1) = k * 8 := by intro k; omega
theorem d4_comm : ∀ a b : Nat, d4Act a b = d4Act b a := by intro a b; unfold d4Act; rw [Nat.add_comm]
theorem d4_extra_witness : (4 + 2) % 8 = 6 := by decide
def d4Stratum : VerifiedStratum where
  name := "MinedFam139_d4Stratum"
  α := Nat
  op := d4Act 1
  inv := fun x => x < 8
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 8
  negBreaks := by decide
end MinedFam139
