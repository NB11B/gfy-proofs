import HyperellipticOre

-- Tampered Lean check: H(x) = (x^3 - 1)^2 = x^6 - 2x^3 + 1 IS a square (H(0) = 1 > 0),
-- so neg_const_not_square_ratFunc MUST reject it at type-check time.
namespace CoreConcrete
def H_bad_poly : Poly Q := ⟨[Q.ofInt 1, Q.ofInt 0, Q.ofInt 0, Q.ofInt (-2), Q.ofInt 0, Q.ofInt 0, Q.ofInt 1], show Q.ofInt 1 ≠ CoreRing.zero by decide⟩
theorem H_bad_not_square : ∀ a b : RatFunc Q,
    CoreRing.mul a a = CoreRing.mul (RatFunc.ofPoly H_bad_poly) (CoreRing.mul b b) →
    a = CoreRing.zero ∧ b = CoreRing.zero :=
  neg_const_not_square_ratFunc H_bad_poly (by decide) (by decide)
end CoreConcrete
