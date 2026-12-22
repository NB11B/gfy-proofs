import DTBRCore
namespace MinedFam122
open DTBRCore

def mixedDiff (f : Nat → Nat → Int) (i j : Nat) : Int :=
  f (i + 1) (j + 1) - f (i + 1) j - f i (j + 1) + f i j
def sumRow (f : Nat → Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => sumRow f i n + mixedDiff f i n
def sumGrid (f : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | m + 1, n => sumGrid f m n + sumRow f m n

theorem green2d_row (f : Nat → Nat → Int) (i n : Nat) :
    sumRow f i n = (f (i + 1) n - f (i + 1) 0) - (f i n - f i 0) := by
  induction n with
  | zero => simp [sumRow]
  | succ k ih => simp only [sumRow, mixedDiff, ih]; omega

theorem green2d_rect (f : Nat → Nat → Int) (m n : Nat) :
    sumGrid f m n = f m n - f m 0 - f 0 n + f 0 0 := by
  induction m with
  | zero => simp [sumGrid]; omega
  | succ k ih => simp only [sumGrid, green2d_row, ih]; omega

theorem green2d_const_zero (c : Int) (m n : Nat) : sumGrid (fun _ _ => c) m n = 0 := by
  rw [green2d_rect]; omega
theorem green2d_add_sep (g h : Nat → Int) (m n : Nat) :
    sumGrid (fun i j => g i + h j) m n = 0 := by
  rw [green2d_rect]; omega
theorem green2d_prod_sep (g h : Nat → Int) (m n : Nat) :
    sumGrid (fun i j => g i * h j) m n = (g m - g 0) * (h n - h 0) := by
  rw [green2d_rect]; grind
theorem green2d_cell_1x1 (f : Nat → Nat → Int) :
    sumGrid f 1 1 = f 1 1 - f 1 0 - f 0 1 + f 0 0 := green2d_rect f 1 1
theorem green2d_witness_mul : sumGrid (fun i j => (i : Int) * (j : Int)) 3 4 = 12 := by
  rw [green2d_rect]; decide
theorem green2d_omit_corner_fails :
    (3 : Int) * 4 - 3 * 0 - 0 * 4 ≠ 3 * 4 - 3 * 0 - 0 * 4 + 1 := by decide
theorem green2d_zero_m (f : Nat → Nat → Int) (n : Nat) : sumGrid f 0 n = 0 := rfl

def green2dStratum : VerifiedStratum where
  name := "Green2DGridNonneg"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 0 ≤ sumGrid (fun i j => (i : Int) * (j : Int)) n n ∧ 1 ≤ n
  preserves := fun n hn => by
    refine ⟨?_, by omega⟩
    rw [green2d_rect]; grind
  negWitness := 0
  negBreaks := by decide

end MinedFam122
