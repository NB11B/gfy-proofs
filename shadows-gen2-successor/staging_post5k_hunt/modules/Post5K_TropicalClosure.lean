import DTBRCore
namespace Post5K_TropicalClosure
open DTBRCore

def tAdd (a b : Int) : Int := max a b
def tMul (a b : Int) : Int := a + b
def relaxEdge (d : Nat → Int) (u v : Nat) (w : Int) : Nat → Int :=
  fun x => if x == v then min (d v) (d u + w) else d x

theorem relax_noninc (d : Nat → Int) (u v : Nat) (w : Int) (x : Nat) :
    relaxEdge d u v w x ≤ d x := by
  unfold relaxEdge
  by_cases hx : x = v
  · subst hx
    have h1 : (x == x) = true := beq_self_eq_true x
    simp only [h1, ↓reduceIte]
    exact Int.min_le_left _ _
  · have h2 : (x == v) = false := beq_false_of_ne hx
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    exact Int.le_refl _

theorem relax_enforces_edge (d : Nat → Int) (u v : Nat) (w : Int) (huv : u ≠ v) :
    relaxEdge d u v w v ≤ relaxEdge d u v w u + w := by
  unfold relaxEdge
  have h1 : (v == v) = true := beq_self_eq_true v
  have h2 : (u == v) = false := beq_false_of_ne huv
  simp only [h1, h2, ↓reduceIte]
  exact Int.min_le_right _ _

def relaxAll (d : Nat → Int) : List (Nat × Nat × Int) → Nat → Int
  | [], x => d x
  | (u, v, w) :: rest, x => relaxAll (relaxEdge d u v w) rest x

theorem relaxAll_noninc (edges : List (Nat × Nat × Int)) (d : Nat → Int) (x : Nat) :
    relaxAll d edges x ≤ d x := by
  induction edges generalizing d with
  | nil => exact Int.le_refl _
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    exact Int.le_trans (ih (relaxEdge d u v w)) (relax_noninc d u v w x)

theorem tropical_distrib_left_chain (a : Int) (xs : List Int) (init : Int) :
    tMul a (xs.foldl tAdd init) = xs.foldl (fun acc x => tAdd acc (tMul a x)) (tMul a init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have h : tMul a (tAdd init x) = tAdd (tMul a init) (tMul a x) := by
      unfold tMul tAdd
      change a + (if init ≤ x then x else init) = if a + init ≤ a + x then a + x else a + init
      split <;> split <;> omega
    rw [ih (tAdd init x), h]

theorem tropical_closure_idempotent (d : Nat → Int) (u v : Nat) (w : Int) (huv : u ≠ v) (x : Nat) :
    relaxEdge (relaxEdge d u v w) u v w x = relaxEdge d u v w x := by
  unfold relaxEdge
  by_cases hx : x = v
  · subst hx
    have h1 : (x == x) = true := beq_self_eq_true x
    have h2 : (u == x) = false := beq_false_of_ne huv
    simp only [h1, h2, ↓reduceIte]
    exact Int.min_eq_left (Int.min_le_right _ _)
  · have h3 : (x == v) = false := beq_false_of_ne hx
    simp only [h3, Bool.false_eq_true, ↓reduceIte]

end Post5K_TropicalClosure
