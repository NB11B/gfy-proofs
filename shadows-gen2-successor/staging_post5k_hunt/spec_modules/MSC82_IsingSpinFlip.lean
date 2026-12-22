import DTBRCore
namespace MSC82_IsingSpinFlip

def isingEnergy : List Int → Int
  | [] => 0
  | [_] => 0
  | s1 :: s2 :: rest => -(s1 * s2) + isingEnergy (s2 :: rest)

theorem ising_z2_flip_invariant (spins : List Int) :
    isingEnergy (spins.map (fun s => -s)) = isingEnergy spins := by
  induction spins with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rs =>
      simp only [List.map_cons, isingEnergy] at ih ⊢
      rw [Int.neg_mul_neg, ih]

end MSC82_IsingSpinFlip
