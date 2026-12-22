import DTBRCore
namespace MSC91_MinimaxWeak
theorem minimax_weak_2x2 (a b c d : Int) :
    max (min a b) (min c d) ≤ min (max a c) (max b d) := by
  exact Int.max_le.mpr
    ⟨ Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left a b) (Int.le_max_left a c),
                      Int.le_trans (Int.min_le_right a b) (Int.le_max_left b d)⟩
    , Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left c d) (Int.le_max_right a c),
                      Int.le_trans (Int.min_le_right c d) (Int.le_max_right b d)⟩ ⟩
end MSC91_MinimaxWeak
