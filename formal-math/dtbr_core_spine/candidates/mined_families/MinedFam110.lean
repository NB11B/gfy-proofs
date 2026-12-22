import DTBRCore
namespace MinedFam110
open DTBRCore

def derang : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (derang (n + 1) + derang n)

theorem derang_0 : derang 0 = 1 := rfl
theorem derang_1 : derang 1 = 0 := rfl
theorem derang_2 : derang 2 = 1 := by decide
theorem derang_3 : derang 3 = 2 := by decide
theorem derang_4 : derang 4 = 9 := by decide
theorem derang_5 : derang 5 = 44 := by decide
theorem derang_6 : derang 6 = 265 := by decide
theorem derang_alt_rec (n : Nat) :
    (derang (n + 1) : Int) = ((n + 1 : Nat) : Int) * (derang n : Int) + (-1 : Int) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : derang (k + 2) = (k + 1) * (derang (k + 1) + derang k) := rfl
    have hp : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
      rw [Int.pow_succ]; grind
    rw [h1, hp]
    grind
theorem derang_drop_alt_fails : (derang 4 : Int) ≠ 4 * (derang 3 : Int) := by decide

def derangStratum : VerifiedStratum where
  name := "DerangementPosFrom2"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 2 ≤ n
  preserves := fun _ hn => by omega
  negWitness := 1
  negBreaks := by decide

end MinedFam110
