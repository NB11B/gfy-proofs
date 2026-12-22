import DTBRCore
namespace MSC39_FibCassini
open DTBRCore

def fibStep (p : Int × Int) : Int × Int := (p.2, p.1 + p.2)

def fibPair (n : Nat) : Int × Int := DTBRCore.Iter fibStep n (0, 1)

private theorem iter_succ_pair (f : Int × Int → Int × Int) (k : Nat) (p : Int × Int) :
    DTBRCore.Iter f (k + 1) p = f (DTBRCore.Iter f k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ j ih => exact ih (f p)

theorem dtbr_root_to_msc39_fibonacci_cassini_identity (n : Nat) :
    (fibPair n).2 * (fibPair n).2 - (fibPair n).1 * ((fibPair n).1 + (fibPair n).2) =
    if n % 2 = 0 then 1 else -1 := by
  unfold fibPair
  induction n with
  | zero => decide
  | succ k ih =>
    have hs : DTBRCore.Iter fibStep (k + 1) (0, 1) = fibStep (DTBRCore.Iter fibStep k (0, 1)) :=
      iter_succ_pair fibStep k (0, 1)
    rw [hs]
    rcases hp : DTBRCore.Iter fibStep k (0, 1) with ⟨a, b⟩
    rw [hp] at ih
    dsimp only [fibStep] at ih ⊢
    by_cases he : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp only [he, hodd, ↓reduceIte] at ih ⊢
      grind
    · have hev : (k + 1) % 2 = 0 := by omega
      simp only [he, hev, ↓reduceIte] at ih ⊢
      grind

end MSC39_FibCassini
