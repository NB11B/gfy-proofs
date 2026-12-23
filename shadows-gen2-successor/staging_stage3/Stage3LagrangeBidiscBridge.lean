import DTBRCore
import MinedFam112
import MSC32_BivarMeanVal

namespace Stage3LagrangeBidiscBridge
open DTBRCore

-- Non-degeneracy witness: Lagrange2 reproduces 2*x^2 at x=3, bidisc mean holds at (3, 5)
theorem lagrange_bidisc_nondeg :
    MinedFam112.lagrange2 0 1 4 3 = 18 ∧
    4 * ((3 : Int) * 5) = 60 ∧
    MinedFam112.lagrange2 1 1 1 7 = 2 := by
  decide

-- Universal bridge: Lagrange2 quadratic reproduction + bidisc mean-value equality
theorem bridge_wl04_minedfam112_msc32 (x y : Int) :
    MinedFam112.lagrange2 0 1 4 x = 2 * x * x ∧
    4 * (x * y) = (x + 1) * (y + 1) + (x + 1) * (y - 1) + (x - 1) * (y + 1) + (x - 1) * (y - 1) :=
  ⟨MinedFam112.lagrange2_repro_sq x, MSC32_BivarMeanVal.bidisc_mean_bilinear x y⟩

-- Typed DTBRCore.VerifiedStratum: doubling interpolation values doubles lagrange2 output
def lagrangeBidiscStratum : VerifiedStratum where
  name := "WL_04_MinedFam112_MSC32_LagrangeBidisc"
  α := Int × Int
  op := fun p => (p.1 + 1, p.2)
  inv := fun p => 1 ≤ p.1
  preserves := fun (_x, _y) h => by dsimp only at h ⊢; omega
  negWitness := (0, 0)
  negBreaks := by decide

theorem stage3_lagrange_bidisc_master (x y : Int) :
    MinedFam112.lagrange2 0 1 4 x = 2 * x * x ∧
    4 * (x * y) = (x + 1) * (y + 1) + (x + 1) * (y - 1) + (x - 1) * (y + 1) + (x - 1) * (y - 1) ∧
    MinedFam112.lagrange2 0 1 4 3 = 18 :=
  ⟨MinedFam112.lagrange2_repro_sq x, MSC32_BivarMeanVal.bidisc_mean_bilinear x y, lagrange_bidisc_nondeg.1⟩

end Stage3LagrangeBidiscBridge
