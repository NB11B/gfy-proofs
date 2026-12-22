import DTBRCore
namespace MinedFam137
open DTBRCore
def v4Act (a x : Nat) : Nat := (a + x) % 4
def v4Fix (a : Nat) : Nat := ((List.range 4).filter (fun x => v4Act a x == x)).length
theorem v4_id : ∀ x : Fin 4, v4Act 0 x.val = x.val := by decide
theorem v4_assoc : ∀ a b x : Fin 4, v4Act (v4Act a.val b.val) x.val = v4Act a.val (v4Act b.val x.val) := by decide
theorem v4_fix_zero : v4Fix 0 = 4 := by decide
theorem v4_fix_g : v4Fix 1 = 0 := by decide
theorem v4_order_closed (a x : Nat) : v4Act a x < 4 := Nat.mod_lt _ (by decide)
theorem v4_burnside : (v4Fix 0 : Nat) = 4 * 1 := by decide
theorem v4_stab_mul : ∀ k : Nat, k * (4 / 1) = k * 4 := by intro k; omega
theorem v4_comm : ∀ a b : Nat, v4Act a b = v4Act b a := by intro a b; unfold v4Act; rw [Nat.add_comm]
theorem v4_extra_witness : Nat.xor 1 2 = 3 := by decide
def v4Stratum : VerifiedStratum where
  name := "MinedFam137_v4Stratum"
  α := Nat
  op := v4Act 1
  inv := fun x => x < 4
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 4
  negBreaks := by decide
end MinedFam137
