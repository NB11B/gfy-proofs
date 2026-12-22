import DTBRCore
import MinedFam67PellRecurrence
namespace MinedFam68LucasPellBridge
open DTBRCore MinedFam67PellRecurrence

def pellDouble (_d : Int) (p : Int × Int) : Int × Int :=
  (2 * p.1 * p.1 - 1, 2 * p.1 * p.2)

theorem pell_double_x_eq (d : Int) (p : Int × Int) (hp : pellInv d p) :
    (pellDouble d p).1 = (pellStep d p.1 p.2 p).1 := by
  unfold pellDouble pellStep pellInv at *
  grind

theorem pell_double_y_eq (d : Int) (p : Int × Int) :
    (pellDouble d p).2 = (pellStep d p.1 p.2 p).2 := by
  unfold pellDouble pellStep
  grind

theorem pell_double_preserves (d : Int) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (pellDouble d p) := by
  unfold pellDouble pellInv at *
  grind

theorem pell_double_iter_preserves (d : Int) (k : Nat) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (Iter (pellDouble d) k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (pellDouble d p) (pell_double_preserves d p hp)

def lucasPellStratum : VerifiedStratum where
  name := "PellDoublingInvariant"
  α := Int × Int
  op := pellDouble 2
  inv := pellInv 2
  preserves := pell_double_preserves 2
  negWitness := (3, 1)
  negBreaks := by decide

end MinedFam68LucasPellBridge
