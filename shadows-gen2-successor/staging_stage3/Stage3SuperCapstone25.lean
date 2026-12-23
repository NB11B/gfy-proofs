import DTBRCore
import Stage3SuperCapstone21
import Stage3LagrangeBidiscBridge
import Stage3PolyBernsteinBridge
import Stage3GraphMeasureBridge
import Stage3LaplacianVarianceBridge

namespace Stage3SuperCapstone25
open DTBRCore

def stage3AllStrata25 : List VerifiedStratum :=
  Stage3SuperCapstone21.stage3AllStrata21 ++
  [ Stage3LagrangeBidiscBridge.lagrangeBidiscStratum
  , Stage3PolyBernsteinBridge.polyBernsteinStratum
  , Stage3GraphMeasureBridge.graphMeasureStratum
  , Stage3LaplacianVarianceBridge.lapVarStratum
  ]

theorem stage3_all_25_strata_count : stage3AllStrata25.length = 25 := rfl

theorem stage3_super_capstone_25_master
    (x y s t muA muB muInter x0 x1 x2 : Int) (hI : 0 ≤ muInter) :
    stage3AllStrata25.length = 25 ∧
    MinedFam112.lagrange2 0 1 4 x = 2 * x * x ∧
    (s - t) * (s - t) + 2 * t * (s - t) + t * t = s * s ∧
    (muA + muB - muInter) ≤ muA + muB ∧
    0 ≤ MinedFam82.lapP3 x0 x1 x2 :=
  ⟨ stage3_all_25_strata_count
  , MinedFam112.lagrange2_repro_sq x
  , MSC41_BernsteinUnity.bernstein2_partition_unity s t
  , MSC28_FiniteMeasure.meas_incl_excl_2 muA muB muInter hI
  , MinedFam82.lapP3_psd x0 x1 x2
  ⟩

end Stage3SuperCapstone25
