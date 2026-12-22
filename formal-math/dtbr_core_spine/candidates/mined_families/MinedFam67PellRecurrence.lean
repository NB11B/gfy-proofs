import DTBRCore
namespace MinedFam67PellRecurrence
open DTBRCore

def pellStep (d x1 y1 : Int) (p : Int × Int) : Int × Int :=
  (x1 * p.1 + d * y1 * p.2, x1 * p.2 + y1 * p.1)

abbrev pellInv (d : Int) (p : Int × Int) : Prop :=
  p.1 * p.1 - d * p.2 * p.2 = 1

theorem pell_step_preserves (d x1 y1 : Int) (hu : pellInv d (x1, y1))
    (p : Int × Int) (hp : pellInv d p) : pellInv d (pellStep d x1 y1 p) := by
  unfold pellInv pellStep at *
  grind

theorem pell_iter_preserves (d x1 y1 : Int) (hu : pellInv d (x1, y1))
    (k : Nat) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (Iter (pellStep d x1 y1) k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (pellStep d x1 y1 p) (pell_step_preserves d x1 y1 hu p hp)

theorem pell2_iter_preserves (k : Nat) :
    pellInv 2 (Iter (pellStep 2 3 2) k (1, 0)) :=
  pell_iter_preserves 2 3 2 (by decide) k (1, 0) (by decide)

theorem pell3_iter_preserves (k : Nat) :
    pellInv 3 (Iter (pellStep 3 2 1) k (1, 0)) :=
  pell_iter_preserves 3 2 1 (by decide) k (1, 0) (by decide)

def pellStratum : VerifiedStratum where
  name := "Pell2Invariant"
  α := Int × Int
  op := pellStep 2 3 2
  inv := pellInv 2
  preserves := pell_step_preserves 2 3 2 (by decide)
  negWitness := (2, 1)
  negBreaks := by decide

end MinedFam67PellRecurrence
