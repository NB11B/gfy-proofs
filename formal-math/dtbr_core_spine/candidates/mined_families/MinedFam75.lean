import DTBRCore
namespace MinedFam75
open DTBRCore

def evalP : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalP cs x

def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

def scaleP (k : Int) : List Int → List Int
  | [] => []
  | a :: p => (k * a) :: scaleP k p

theorem evalP_nil (x : Int) : evalP [] x = 0 := rfl
theorem evalP_const (c x : Int) : evalP [c] x = c := by simp [evalP]
theorem evalP_at_zero (a : Int) (p : List Int) : evalP (a :: p) 0 = a := by simp [evalP]
theorem evalP_add (p q : List Int) (x : Int) :
    evalP (addP p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [addP, evalP]
  | cons a as ih =>
    cases q with
    | nil => simp [addP, evalP]
    | cons b bs =>
      simp only [addP, evalP, ih]
      grind

theorem evalP_scale (k : Int) (p : List Int) (x : Int) :
    evalP (scaleP k p) x = k * evalP p x := by
  induction p with
  | nil => simp [scaleP, evalP]
  | cons a as ih =>
    simp only [scaleP, evalP, ih]
    grind

theorem evalP_shift_mul (p : List Int) (x : Int) :
    evalP (0 :: p) x = x * evalP p x := by
  simp [evalP]

theorem evalP_append (p q : List Int) (x : Int) :
    evalP (p ++ q) x = evalP p x + x ^ p.length * evalP q x := by
  induction p with
  | nil => simp [evalP]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evalP, ih, Int.pow_succ]
    grind

theorem evalP_linear (a b x : Int) : evalP [a, b] x = a + b * x := by
  simp [evalP]; grind

theorem evalP_quad (a b c x : Int) : evalP [a, b, c] x = a + b * x + c * x * x := by
  simp [evalP]; grind

def polyEvalStratum : VerifiedStratum where
  name := "PolyMonicZeroConst"
  α := List Int
  op := fun p => 0 :: p
  inv := fun p => evalP p 0 = 0
  preserves := fun p _ => evalP_at_zero 0 p
  negWitness := [5, 1]
  negBreaks := by decide

end MinedFam75
