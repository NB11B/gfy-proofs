import DTBRCore
namespace MSC37_PeriodicOrbit
def itN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => itN f n (f x)
theorem itN_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    itN f (a + b) x = itN f b (itN f a x) := by
  induction a generalizing x with
  | zero => simp [itN]
  | succ k ih =>
    have h : k + 1 + b = (k + b) + 1 := by omega
    rw [h]; exact ih (f x)
theorem periodic_multiple {α : Type} (f : α → α) (p : Nat) (x : α)
    (hper : itN f p x = x) (k : Nat) :
    itN f (k * p) x = x := by
  induction k with
  | zero => simp [itN]
  | succ j ih =>
    rw [Nat.succ_mul, itN_add, ih, hper]
end MSC37_PeriodicOrbit
