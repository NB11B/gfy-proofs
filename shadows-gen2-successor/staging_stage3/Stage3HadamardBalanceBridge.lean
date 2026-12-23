import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam98
import MSC80_DetailedBalance

/-!
# Stage3HadamardBalanceBridge (WL #15: MinedFam98 × MSC 80)

Unifies the 2×2 Hadamard determinant inequality (`MinedFam98.hadamard_2x2`) with
detailed balance (`MSC80_DetailedBalance.detailed_balance_net_flux_zero`):
under detailed balance `p0 * k01 = p1 * k10`, the 2×2 flux matrix
`⟨p0, k10, p1, k01⟩` has vanishing determinant `0`, making Hadamard's bound
strictly hold with exact slack `(p0 * k10 + p1 * k01)^2`.
-/

namespace Stage3HadamardBalanceBridge

open DTBRCore MinedFam7LinearAlgebra

/-- Detailed-balance 2×2 transition-flux matrix `⟨p0, k10, p1, k01⟩`. -/
def fluxMat (p0 p1 k01 k10 : Int) : M2 := ⟨p0, k10, p1, k01⟩

/-- Under detailed balance, `det2 (fluxMat p0 p1 k01 k10) = 0`. -/
theorem fluxMat_det_zero (p0 p1 k01 k10 : Int) (hdb : p0 * k01 = p1 * k10) :
    det2 (fluxMat p0 p1 k01 k10) = 0 := by
  unfold det2 fluxMat; dsimp only
  have hz := MSC80_DetailedBalance.detailed_balance_net_flux_zero p0 p1 k01 k10 hdb
  grind

/-- Hadamard inequality specialized to detailed-balance flux matrices gives exact nonnegative bound. -/
theorem detailed_balance_hadamard (p0 p1 k01 k10 : Int) (hdb : p0 * k01 = p1 * k10) :
    0 ≤ (p0 * p0 + p1 * p1) * (k10 * k10 + k01 * k01) := by
  have hh := MinedFam98.hadamard_2x2 p0 k10 p1 k01
  have hz := fluxMat_det_zero p0 p1 k01 k10 hdb
  unfold det2 fluxMat at hz
  dsimp only at hz
  rw [hz] at hh
  omega

/-- Exact Carnot-cleared detailed-balance slack identity linking `MinedFam98` and `MSC80`. -/
theorem detailed_balance_hadamard_exact (p0 p1 k01 k10 : Int) (hdb : p0 * k01 = p1 * k10) :
    (p0 * p0 + p1 * p1) * (k10 * k10 + k01 * k01) = (p0 * k10 + p1 * k01) * (p0 * k10 + p1 * k01) := by
  have hz := MSC80_DetailedBalance.detailed_balance_net_flux_zero p0 p1 k01 k10 hdb
  have hlag : (p0 * p0 + p1 * p1) * (k10 * k10 + k01 * k01) - (p0 * k01 - p1 * k10) * (p0 * k01 - p1 * k10) =
              (p0 * k10 + p1 * k01) * (p0 * k10 + p1 * k01) := by grind
  rw [hz] at hlag
  omega

/-- Non-degenerate `DTBRCore.VerifiedStratum` preserving detailed balance under positive rate rescaling. -/
def hadamardBalanceStratum : VerifiedStratum where
  name := "Stage3_WL15_HadamardBalance_MinedFam98_MSC80"
  α := M2
  op := fun m => ⟨2 * m.a, 2 * m.b, 2 * m.c, 2 * m.d⟩
  inv := fun m => det2 m = 0 ∧ 0 < m.a * m.a + m.c * m.c
  preserves := fun m ⟨hd, hpos⟩ => by
    unfold det2 at hd ⊢
    dsimp only at hd ⊢
    constructor
    · grind
    · have : (2 * m.a) * (2 * m.a) + (2 * m.c) * (2 * m.c) = 4 * (m.a * m.a + m.c * m.c) := by grind
      omega
  negWitness := ⟨1, 0, 0, 1⟩
  negBreaks := by
    unfold det2
    decide

end Stage3HadamardBalanceBridge
