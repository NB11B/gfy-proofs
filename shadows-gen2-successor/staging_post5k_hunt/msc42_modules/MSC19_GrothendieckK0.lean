import DTBRCore
namespace MSC19_GrothendieckK0
def k0Eq (x y : Nat × Nat) : Prop := x.1 + y.2 = y.1 + x.2
def k0Add (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)
theorem k0_add_compat (a b c d : Nat × Nat) (h1 : k0Eq a b) (h2 : k0Eq c d) :
    k0Eq (k0Add a c) (k0Add b d) := by
  unfold k0Eq k0Add at *; dsimp only at *; omega
end MSC19_GrothendieckK0
