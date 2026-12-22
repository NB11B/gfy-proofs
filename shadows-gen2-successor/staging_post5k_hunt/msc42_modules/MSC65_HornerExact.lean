import DTBRCore
namespace MSC65_HornerExact
def horner (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * horner x cs
def evalPoly (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + evalPoly x cs * x
theorem horner_eq_evalPoly (x : Int) (cs : List Int) :
    horner x cs = evalPoly x cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp only [horner, evalPoly, ih]; grind
end MSC65_HornerExact
