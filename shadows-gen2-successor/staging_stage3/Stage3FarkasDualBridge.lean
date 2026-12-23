import DTBRCore
import MinedFam146
import MSC90_FarkasCert

namespace Stage3FarkasDualBridge
open DTBRCore

-- Strictly positive separating certificate witness over Int × Int
def sepDot (y : Int × Int) (v : Int × Int) : Int := y.1 * v.1 + y.2 * v.2

theorem farkas_pos_cert_nondeg :
    sepDot (1, 1) (2, 3) = 5 ∧
    sepDot (1, 1) (2, 3) > 0 ∧
    MinedFam146.specQuad 2 3 = 1 ∧
    MinedFam146.specTrace = 10 := by
  exact ⟨by decide, by decide, by decide, MinedFam146.t1_trace_eq⟩

-- Universal link: MinedFam146 quadratic energy PSD + shift invariance + Farkas impossibility
theorem bridge_wl07_minedfam146_msc90
    (x y s x1 x2 : Int) (h1 : x1 + x2 ≤ 1) (h2 : -x1 - x2 ≤ -2) :
    0 ≤ MinedFam146.specQuad x y ∧
    MinedFam146.specQuad (x + s) (y + s) = MinedFam146.specQuad x y ∧
    False :=
  ⟨ MinedFam146.t3_quad_psd x y
  , MinedFam146.t5_shift_inv s x y
  , MSC90_FarkasCert.farkas_infeas_cert x1 x2 h1 h2
  ⟩

-- Constructive positive VerifiedStratum: shift preserves strictly positive quadratic separation
def farkasDualStratum : VerifiedStratum where
  name := "WL_07_MinedFam146_MSC90_FarkasDual"
  α := Int × Int
  op := fun p => (p.1 + 7, p.2 + 7)
  inv := fun p => 1 ≤ MinedFam146.specQuad p.1 p.2
  preserves := fun (x, y) h => by
    have hs := MinedFam146.t5_shift_inv 7 x y
    rw [hs]; exact h
  negWitness := (5, 5)
  negBreaks := by decide

theorem stage3_farkas_dual_master (x y s : Int) :
    0 ≤ MinedFam146.specQuad x y ∧
    MinedFam146.specQuad (x + s) (y + s) = MinedFam146.specQuad x y ∧
    sepDot (1, 1) (2, 3) > 0 :=
  ⟨MinedFam146.t3_quad_psd x y, MinedFam146.t5_shift_inv s x y, farkas_pos_cert_nondeg.2.1⟩

end Stage3FarkasDualBridge
