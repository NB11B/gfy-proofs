import DTBRCore
import MinedFam82
import MSC62_SampleCenteredSum

namespace Stage3LaplacianVarianceBridge
open DTBRCore

-- Non-degeneracy witness: path P3 energy at (1, 2, 9) is strictly positive (50) while centered sum is 0
theorem lap_var_nondeg :
    MinedFam82.lapP3 1 2 9 = 50 ∧
    (let s := (1 : Int) + 2 + 9; (3 * 1 - s) + (3 * 2 - s) + (3 * 9 - s) = 0) := by
  decide

-- Universal bridge: path P3 PSD Laplacian + zero-sum centered sample residuals
theorem bridge_wl09_minedfam82_msc62 (x0 x1 x2 : Int) :
    0 ≤ MinedFam82.lapP3 x0 x1 x2 ∧
    (let s := x0 + x1 + x2; (3 * x0 - s) + (3 * x1 - s) + (3 * x2 - s) = 0) :=
  ⟨MinedFam82.lapP3_psd x0 x1 x2, MSC62_SampleCenteredSum.centered_sum_zero_3 x0 x1 x2⟩

-- Shift invariance of P3 Laplacian energy as a typed DTBRCore.VerifiedStratum
def lapVarStratum : VerifiedStratum where
  name := "WL_09_MinedFam82_MSC62_LaplacianVariance"
  α := Int × Int × Int
  op := fun (a, b, c) => (a + 4, b + 4, c + 4)
  inv := fun (a, b, c) => 1 ≤ MinedFam82.lapP3 a b c
  preserves := fun (a, b, c) h => by
    dsimp only at h ⊢
    have he : MinedFam82.lapP3 (a + 4) (b + 4) (c + 4) = MinedFam82.lapP3 a b c := by
      unfold MinedFam82.lapP3; grind
    rw [he]; exact h
  negWitness := (7, 7, 7)
  negBreaks := by decide

theorem stage3_lap_var_master (x0 x1 x2 : Int) :
    0 ≤ MinedFam82.lapP3 x0 x1 x2 ∧
    (let s := x0 + x1 + x2; (3 * x0 - s) + (3 * x1 - s) + (3 * x2 - s) = 0) ∧
    MinedFam82.lapP3 1 2 9 = 50 :=
  ⟨MinedFam82.lapP3_psd x0 x1 x2,
   MSC62_SampleCenteredSum.centered_sum_zero_3 x0 x1 x2,
   lap_var_nondeg.1⟩

end Stage3LaplacianVarianceBridge
