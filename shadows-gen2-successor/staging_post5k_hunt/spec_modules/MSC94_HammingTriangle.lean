import DTBRCore
namespace MSC94_HammingTriangle

def bdist (a b : Bool) : Nat := if a == b then 0 else 1

def h4 (x y : Bool × Bool × Bool × Bool) : Nat :=
  bdist x.1 y.1 + bdist x.2.1 y.2.1 + bdist x.2.2.1 y.2.2.1 + bdist x.2.2.2 y.2.2.2

theorem bdist_tri (a b c : Bool) : bdist a c ≤ bdist a b + bdist b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem hamming4_triangle (x y z : Bool × Bool × Bool × Bool) :
    h4 x z ≤ h4 x y + h4 y z := by
  unfold h4
  have h0 := bdist_tri x.1 y.1 z.1
  have h1 := bdist_tri x.2.1 y.2.1 z.2.1
  have h2 := bdist_tri x.2.2.1 y.2.2.1 z.2.2.1
  have h3 := bdist_tri x.2.2.2 y.2.2.2 z.2.2.2
  omega

end MSC94_HammingTriangle
