import DTBRCore
namespace MinedFam132
open DTBRCore
def c4Act (a x : Nat) : Nat := (a + x) % 4
def c4Fix (a : Nat) : Nat := ((List.range 4).filter (fun x => c4Act a x == x)).length
theorem c4_id : ∀ x : Fin 4, c4Act 0 x.val = x.val := by decide
theorem c4_assoc : ∀ a b x : Fin 4, c4Act (c4Act a.val b.val) x.val = c4Act a.val (c4Act b.val x.val) := by decide
theorem c4_fix_zero : c4Fix 0 = 4 := by decide
theorem c4_fix_g : c4Fix 2 = 0 := by decide
theorem c4_order_closed (a x : Nat) : c4Act a x < 4 := Nat.mod_lt _ (by decide)
theorem c4_burnside : (c4Fix 0 : Nat) = 4 * 1 := by decide
theorem c4_stab_mul : ∀ k : Nat, k * (4 / 1) = k * 4 := by intro k; omega
theorem c4_comm : ∀ a b : Nat, c4Act a b = c4Act b a := by intro a b; unfold c4Act; rw [Nat.add_comm]
theorem c4_extra_witness : ((List.range 4).filter (fun x => (1+x)%4 == x)).length = 0 := by decide
def c4Stratum : VerifiedStratum where
  name := "MinedFam132_c4Stratum"
  α := Nat
  op := c4Act 2
  inv := fun x => x < 4
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 4
  negBreaks := by decide
end MinedFam132
