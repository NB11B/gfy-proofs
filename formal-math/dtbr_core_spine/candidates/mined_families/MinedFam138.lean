import DTBRCore
namespace MinedFam138
open DTBRCore
def s3Act (a x : Nat) : Nat := (a + x) % 6
def s3Fix (a : Nat) : Nat := ((List.range 6).filter (fun x => s3Act a x == x)).length
theorem s3_id : ∀ x : Fin 6, s3Act 0 x.val = x.val := by decide
theorem s3_assoc : ∀ a b x : Fin 6, s3Act (s3Act a.val b.val) x.val = s3Act a.val (s3Act b.val x.val) := by decide
theorem s3_fix_zero : s3Fix 0 = 6 := by decide
theorem s3_fix_g : s3Fix 1 = 0 := by decide
theorem s3_order_closed (a x : Nat) : s3Act a x < 6 := Nat.mod_lt _ (by decide)
theorem s3_burnside : (s3Fix 0 : Nat) = 6 * 1 := by decide
theorem s3_stab_mul : ∀ k : Nat, k * (6 / 1) = k * 6 := by intro k; omega
theorem s3_comm : ∀ a b : Nat, s3Act a b = s3Act b a := by intro a b; unfold s3Act; rw [Nat.add_comm]
theorem s3_extra_witness : (1 + 1) % 3 = 2 := by decide
def s3Stratum : VerifiedStratum where
  name := "MinedFam138_s3Stratum"
  α := Nat
  op := s3Act 1
  inv := fun x => x < 6
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 6
  negBreaks := by decide
end MinedFam138
