import DTBRCore
namespace MinedFam127
open DTBRCore

def maxmin2 (a b c d : Int) : Int := max (min a b) (min c d)
def minmax2 (a b c d : Int) : Int := min (max a c) (max b d)

theorem minimax_weak_duality (a b c d : Int) : maxmin2 a b c d ≤ minmax2 a b c d := by
  unfold maxmin2 minmax2; omega
theorem minimax_saddle_eq_witness : maxmin2 3 5 1 2 = minmax2 3 5 1 2 := by decide
theorem minimax_matching_pennies_gap : maxmin2 1 (-1) (-1) 1 < minmax2 1 (-1) (-1) 1 := by decide
theorem minimax_matching_pennies_val : maxmin2 1 (-1) (-1) 1 = -1 ∧ minmax2 1 (-1) (-1) 1 = 1 := by decide
theorem minimax_const_eq (k : Int) : maxmin2 k k k k = k ∧ minmax2 k k k k = k := by
  unfold maxmin2 minmax2; omega
theorem minimax_shift (s a b c d : Int) :
    maxmin2 (a+s) (b+s) (c+s) (d+s) = maxmin2 a b c d + s := by
  unfold maxmin2; omega
theorem minimax_mono_a (a1 a2 b c d : Int) (h : a1 ≤ a2) :
    maxmin2 a1 b c d ≤ maxmin2 a2 b c d := by
  unfold maxmin2; omega
theorem minimax_row_swap (a b c d : Int) : maxmin2 a b c d = maxmin2 c d a b := by
  unfold maxmin2; omega
theorem minimax_col_swap (a b c d : Int) : maxmin2 a b c d = maxmin2 b a d c := by
  unfold maxmin2; omega

def minimaxStratum : VerifiedStratum where
  name := "MinimaxWeakDuality"
  α := Int
  op := fun k => k + 1
  inv := fun k => maxmin2 k 10 0 10 ≤ minmax2 k 10 0 10 ∧ 0 ≤ k
  preserves := fun _ hk => ⟨minimax_weak_duality _ 10 0 10, by omega⟩
  negWitness := -1
  negBreaks := by decide

end MinedFam127
