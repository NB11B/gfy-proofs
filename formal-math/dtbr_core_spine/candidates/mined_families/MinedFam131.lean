import DTBRCore
namespace MinedFam131
open DTBRCore
def c3Act (g x : Nat) : Nat := (g + x) % 3
def c3Fix (g : Nat) : Nat := ((List.range 3).filter (fun x => c3Act g x == x)).length
theorem c3_id : ∀ x : Fin 3, c3Act 0 x.val = x.val := by decide
theorem c3_assoc : ∀ g h x : Fin 3, c3Act (c3Act g.val h.val) x.val = c3Act g.val (c3Act h.val x.val) := by decide
theorem c3_fix_0 : c3Fix 0 = 3 := by decide
theorem c3_fix_1 : c3Fix 1 = 0 := by decide
theorem c3_fix_2 : c3Fix 2 = 0 := by decide
theorem c3_burnside : c3Fix 0 + c3Fix 1 + c3Fix 2 = 3 * 1 := by decide
theorem c3_orbit_stab : (3 : Nat) * 1 = 3 := by decide
theorem c3_order3 : ∀ x : Fin 3, c3Act 1 (c3Act 1 (c3Act 1 x.val)) = x.val := by decide
theorem c3_nonfix_1 : c3Act 1 0 ≠ 0 := by decide
def c3ActionStratum : VerifiedStratum where
  name := "M131_c3ActionStratum"
  α := Nat
  op := c3Act 1
  inv := fun x => x < 3
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 3
  negBreaks := by decide
end MinedFam131
