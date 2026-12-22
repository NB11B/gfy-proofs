import DTBRCore
namespace MinedFam135
open DTBRCore
def c7Act (a x : Nat) : Nat := (a + x) % 7
def c7Fix (a : Nat) : Nat := ((List.range 7).filter (fun x => c7Act a x == x)).length
theorem c7_id : ∀ x : Fin 7, c7Act 0 x.val = x.val := by decide
theorem c7_assoc : ∀ a b x : Fin 7, c7Act (c7Act a.val b.val) x.val = c7Act a.val (c7Act b.val x.val) := by decide
theorem c7_fix_zero : c7Fix 0 = 7 := by decide
theorem c7_fix_g : c7Fix 5 = 0 := by decide
theorem c7_order_closed (a x : Nat) : c7Act a x < 7 := Nat.mod_lt _ (by decide)
theorem c7_burnside : (c7Fix 0 : Nat) = 7 * 1 := by decide
theorem c7_stab_mul : ∀ k : Nat, k * (7 / 1) = k * 7 := by intro k; omega
theorem c7_comm : ∀ a b : Nat, c7Act a b = c7Act b a := by intro a b; unfold c7Act; rw [Nat.add_comm]
theorem c7_extra_witness : ((List.range 7).filter (fun x => (1+x)%7 == x)).length = 0 := by decide
def c7Stratum : VerifiedStratum where
  name := "MinedFam135_c7Stratum"
  α := Nat
  op := c7Act 5
  inv := fun x => x < 7
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 7
  negBreaks := by decide
end MinedFam135
