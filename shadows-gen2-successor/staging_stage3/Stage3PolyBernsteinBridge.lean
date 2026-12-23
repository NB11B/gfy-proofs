import DTBRCore
import MinedFam111
import MSC41_BernsteinUnity

namespace Stage3PolyBernsteinBridge
open DTBRCore

-- Non-degeneracy witness: x^2 - 5x + 6 has root 2, and Bernstein partition sums to 9 at s=3, t=1
theorem poly_bernstein_nondeg :
    MinedFam111.evalQ 1 (-5) 6 2 = 0 ∧
    MinedFam111.evalQ 1 (-5) 6 1 = 2 ∧
    ((3 : Int) - 1) * (3 - 1) + 2 * 1 * (3 - 1) + 1 * 1 = 9 := by
  exact ⟨MinedFam111.rem_quad_witness_1, MinedFam111.rem_quad_witness_3, by decide⟩

-- Universal bridge: quadratic remainder factorization + degree-2 Bernstein partition of unity
theorem bridge_wl05_minedfam111_msc41 (a b c r s t x : Int) :
    MinedFam111.evalQ a b c x = MinedFam111.evalQ a b c r + (x - r) * (a * (x + r) + b) ∧
    (s - t) * (s - t) + 2 * t * (s - t) + t * t = s * s :=
  ⟨by unfold MinedFam111.evalQ; grind, MSC41_BernsteinUnity.bernstein2_partition_unity s t⟩

def polyBernsteinStratum : VerifiedStratum where
  name := "WL_05_MinedFam111_MSC41_PolyBernstein"
  α := Int × Int
  op := fun p => (p.1, p.2 + 1)
  inv := fun p => (p.1 - p.2) * (p.1 - p.2) + 2 * p.2 * (p.1 - p.2) + p.2 * p.2 = p.1 * p.1 ∧ 1 ≤ p.1
  preserves := fun (s, t) ⟨_, hs⟩ =>
    ⟨MSC41_BernsteinUnity.bernstein2_partition_unity s (t + 1), hs⟩
  negWitness := (0, 0)
  negBreaks := by decide

theorem stage3_poly_bernstein_master (s t : Int) :
    MinedFam111.evalQ 1 (-5) 6 2 = 0 ∧
    (s - t) * (s - t) + 2 * t * (s - t) + t * t = s * s :=
  ⟨MinedFam111.rem_quad_witness_1, MSC41_BernsteinUnity.bernstein2_partition_unity s t⟩

end Stage3PolyBernsteinBridge
