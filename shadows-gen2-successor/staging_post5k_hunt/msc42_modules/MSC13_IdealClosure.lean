import DTBRCore
namespace MSC13_IdealClosure
def inPrincipal (g x : Int) : Prop := ∃ q : Int, x = g * q
theorem principal_ideal_lincomb (g x y r s : Int)
    (hx : inPrincipal g x) (hy : inPrincipal g y) :
    inPrincipal g (r * x + s * y) := by
  rcases hx with ⟨qx, rfl⟩
  rcases hy with ⟨qy, rfl⟩
  exact ⟨r * qx + s * qy, by grind⟩
end MSC13_IdealClosure
