import DTBRCore
import MinedFam85
import MSC42_HadamardParseval

namespace Stage3HadamardParsevalBridge
open DTBRCore

-- 2-point Walsh-Hadamard transform on Int × Int
def had2 (v : Int × Int) : Int × Int := (v.1 + v.2, v.1 - v.2)
def energy2 (v : Int × Int) : Int := v.1 * v.1 + v.2 * v.2

-- Non-degeneracy witness with mixed signs (so cross-terms +2ab and -2ab genuinely cancel!)
theorem hadamard_mixed_sign_nondeg :
    had2 (3, -5) = (-2, 8) ∧
    (3 : Int) * (-5) ≠ 0 ∧
    energy2 (had2 (3, -5)) = 2 * energy2 (3, -5) ∧
    energy2 (had2 (3, -5)) = 68 := by
  decide

-- Exact Parseval energy doubling from MSC42_HadamardParseval
theorem had2_parseval_exact (v : Int × Int) :
    energy2 (had2 v) = 2 * energy2 v :=
  MSC42_HadamardParseval.parseval_hadamard_2 v.1 v.2

-- Double Hadamard scales by exact 2 * I and quadruples energy (involution up to scale)
theorem had2_sq_scales_by_two (v : Int × Int) :
    had2 (had2 v) = (2 * v.1, 2 * v.2) ∧
    energy2 (had2 (had2 v)) = 4 * energy2 v := by
  rcases v with ⟨a, b⟩
  refine ⟨by unfold had2; dsimp only; exact Prod.ext (by omega) (by omega), ?_⟩
  rw [had2_parseval_exact, had2_parseval_exact]; omega

-- Bridge with MinedFam85.cauchy_schwarz_2 on the transformed Hadamard vectors
theorem bridge_wl03_minedfam85_msc42 (a b c d : Int) :
    energy2 (had2 (a, b)) = 2 * energy2 (a, b) ∧
    (had2 (a, b)).1 * (had2 (c, d)).1 + (had2 (a, b)).2 * (had2 (c, d)).2 =
      2 * (a * c + b * d) ∧
    (a * c + b * d) * (a * c + b * d) ≤ energy2 (a, b) * energy2 (c, d) :=
  ⟨ had2_parseval_exact (a, b)
  , by unfold had2; dsimp only; grind
  , MinedFam85.cauchy_schwarz_2 a b c d
  ⟩

-- Typed DTBRCore.VerifiedStratum: energy conservation under Hadamard orthogonal map
def hadParsevalStratum : VerifiedStratum where
  name := "WL_03_MinedFam85_MSC42_HadamardParseval"
  α := Int × Int
  op := had2
  inv := fun v => 1 ≤ energy2 v
  preserves := fun v hv => by
    rw [had2_parseval_exact]; omega
  negWitness := (0, 0)
  negBreaks := by decide

theorem stage3_hadamard_parseval_master (a b c d : Int) :
    energy2 (had2 (a, b)) = 2 * energy2 (a, b) ∧
    energy2 (had2 (had2 (a, b))) = 4 * energy2 (a, b) ∧
    (a * c + b * d) * (a * c + b * d) ≤ energy2 (a, b) * energy2 (c, d) ∧
    had2 (3, -5) = (-2, 8) :=
  ⟨ had2_parseval_exact (a, b)
  , (had2_sq_scales_by_two (a, b)).2
  , MinedFam85.cauchy_schwarz_2 a b c d
  , hadamard_mixed_sign_nondeg.1
  ⟩

end Stage3HadamardParsevalBridge
