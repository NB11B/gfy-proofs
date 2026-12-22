import DTBRCore
namespace MSC93_DiscreteLyapunov
theorem lyapunov_bounded_traj (V : Nat → Int)
    (hdesc : ∀ k, V (k + 1) ≤ V k) (n : Nat) :
    V n ≤ V 0 := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.le_trans (hdesc k) ih
end MSC93_DiscreteLyapunov
