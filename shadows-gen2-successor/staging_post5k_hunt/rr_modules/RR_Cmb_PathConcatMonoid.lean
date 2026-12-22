import DTBRCore
namespace RR_Cmb_PathConcatMonoid

def pathCost : List Int → Int
  | [] => 0
  | w :: ws => w + pathCost ws

theorem pathCost_append (p q : List Int) :
    pathCost (p ++ q) = pathCost p + pathCost q := by
  induction p with
  | nil => simp [pathCost]
  | cons w ws ih =>
    simp only [List.cons_append, pathCost, ih]; omega

theorem pathCost_reverse_eq (p : List Int) : pathCost p.reverse = pathCost p := by
  induction p with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.reverse_cons, pathCost_append, ih, pathCost]; omega

theorem pathCost_nonneg_of_all_nonneg (p : List Int) (hp : ∀ w ∈ p, 0 ≤ w) :
    0 ≤ pathCost p := by
  induction p with
  | nil => decide
  | cons w ws ih =>
    have hw : 0 ≤ w := hp w (List.mem_cons_self ..)
    have hws : ∀ x ∈ ws, 0 ≤ x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hih := ih hws
    simp only [pathCost]; omega

theorem bf_telescope_3 (d0 d1 d2 w01 w12 : Int)
    (h1 : d1 ≤ d0 + w01) (h2 : d2 ≤ d1 + w12) :
    d2 ≤ d0 + (w01 + w12) := by omega

end RR_Cmb_PathConcatMonoid
