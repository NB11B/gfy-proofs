import DTBRCore
import MinedFam86
import MSC49_DiscreteEulerLagrange

/-!
# Stage3VietaDirichletBridge (WL #12: MinedFam86 × MSC 49)

Shows that Vieta's quadratic discriminant identity (`MinedFam86.vieta2_disc`)
directly equals the sharp lower bound of the discrete Euler-Lagrange Dirichlet
energy (`MSC49_DiscreteEulerLagrange.midpoint_minimizes_dirichlet`), and that
equality holds precisely at the midpoint `2 * x = a + b`.
-/

namespace Stage3VietaDirichletBridge

open DTBRCore

/-- Vieta discriminant lower-bounds `2 * dirichlet a x b` via `MinedFam86` and `MSC49`. -/
theorem dirichlet_ge_vieta_disc (a b x : Int) :
    (a + b) * (a + b) - 4 * (a * b) ≤ 2 * MSC49_DiscreteEulerLagrange.dirichlet a x b := by
  have hdisc := MinedFam86.vieta2_disc a b
  have hdir := MSC49_DiscreteEulerLagrange.midpoint_minimizes_dirichlet a b x
  have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by grind
  omega

/-- Exact excess of `2 * dirichlet a x b` over the Vieta discriminant is the midpoint residual square. -/
theorem dirichlet_excess_eq_midpoint_sq (a b x : Int) :
    2 * MSC49_DiscreteEulerLagrange.dirichlet a x b - ((a + b) * (a + b) - 4 * (a * b)) =
    (2 * x - (a + b)) * (2 * x - (a + b)) := by
  unfold MSC49_DiscreteEulerLagrange.dirichlet
  have hdisc := MinedFam86.vieta2_disc a b
  grind

/-- Shifting `(a, b, x)` uniformly by `t` preserves the discrete Dirichlet energy and Vieta gap. -/
theorem dirichlet_shift_invariant (a b x t : Int) :
    MSC49_DiscreteEulerLagrange.dirichlet (a + t) (x + t) (b + t) =
    MSC49_DiscreteEulerLagrange.dirichlet a x b := by
  unfold MSC49_DiscreteEulerLagrange.dirichlet
  grind

/-- Non-degenerate `DTBRCore.VerifiedStratum` preserving the Vieta-Dirichlet inequality under unit shift. -/
def vietaDirichletStratum : VerifiedStratum where
  name := "Stage3_WL12_VietaDirichlet_MinedFam86_MSC49"
  α := Int × Int × Int
  op := fun p => (p.1 + 1, p.2.1 + 1, p.2.2 + 1)
  inv := fun p =>
    2 * MSC49_DiscreteEulerLagrange.dirichlet p.1 p.2.2 p.2.1 =
      (p.1 + p.2.1) * (p.1 + p.2.1) - 4 * (p.1 * p.2.1) ∧
    p.1 ≠ p.2.1
  preserves := fun p ⟨heq, hne⟩ => by
    dsimp only at heq hne ⊢
    refine ⟨?_, by omega⟩
    rw [dirichlet_shift_invariant p.1 p.2.1 p.2.2 1]
    have hgap : ((p.1 + 1) + (p.2.1 + 1)) * ((p.1 + 1) + (p.2.1 + 1)) - 4 * ((p.1 + 1) * (p.2.1 + 1)) =
                (p.1 + p.2.1) * (p.1 + p.2.1) - 4 * (p.1 * p.2.1) := by grind
    omega
  negWitness := (0, 2, 0)
  negBreaks := by
    unfold MSC49_DiscreteEulerLagrange.dirichlet
    decide

end Stage3VietaDirichletBridge
