import DTBRCore
namespace MinedFam60DTBRCoreAlgebra
open DTBRCore

def swap01 (x : DTBR4) : DTBR4 := ⟨x.w1, x.w0, x.w2, x.w3⟩
def swap12 (x : DTBR4) : DTBR4 := ⟨x.w0, x.w2, x.w1, x.w3⟩

theorem comp_assoc {α : Type} (h g f : α → α) (x : α) :
    Comp (Comp h g) f x = Comp h (Comp g f) x := rfl

theorem comp_id_left {α : Type} (f : α → α) (x : α) :
    Comp id f x = f x := rfl

theorem comp_id_right {α : Type} (f : α → α) (x : α) :
    Comp f id x = f x := rfl

theorem iter_zero {α : Type} (f : α → α) (x : α) :
    Iter f 0 x = x := rfl

theorem iter_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    Iter f (k + 1) x = f (Iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    Iter f (m + n) x = Iter f n (Iter f m x) := by
  induction m generalizing x with
  | zero => simp [Iter]
  | succ k ih =>
    have : k + 1 + n = (k + n) + 1 := by omega
    rw [this]
    change Iter f (k + n) (f x) = Iter f n (Iter f k (f x))
    exact ih (f x)

theorem conj_comp {α : Type} (g1 g1_inv g2 g2_inv f : α → α) (x : α) :
    Conj g1 g1_inv (Conj g2 g2_inv f) x = g1_inv (g2_inv (f (g2 (g1 x)))) := rfl

theorem conj_iter {α : Type} (g g_inv f : α → α)
    (hinv : ∀ x, g_inv (g x) = x) (hinv2 : ∀ x, g (g_inv x) = x) (k : Nat) (x : α) :
    Iter (Conj g g_inv f) k x = Conj g g_inv (Iter f k) x := by
  induction k generalizing x with
  | zero =>
    change x = g_inv (g x)
    exact (hinv x).symm
  | succ m ih =>
    change Iter (Conj g g_inv f) m (g_inv (f (g x))) = g_inv (Iter f m (f (g x)))
    rw [ih (g_inv (f (g x)))]
    change g_inv (Iter f m (g (g_inv (f (g x))))) = g_inv (Iter f m (f (g x)))
    rw [hinv2 (f (g x))]

theorem foldOps_append {α : Type} (ops1 ops2 : List (α → α)) (x : α) :
    foldOps (ops1 ++ ops2) x = foldOps ops2 (foldOps ops1 x) := by
  induction ops1 generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih (f x)

theorem dtbr4_braid_swap01_swap12 (x : DTBR4) :
    swap01 (swap12 (swap01 x)) = swap12 (swap01 (swap12 x)) := by
  cases x; rfl

end MinedFam60DTBRCoreAlgebra
