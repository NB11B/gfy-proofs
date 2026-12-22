import Lake
open Lake DSL

package dtbr_core_spine_v2 where
  leanOptions := #[]

@[default_target]
lean_lib DTBRCoreSpineV2 where
  roots := #[
    `DTBRCore,
    `AdapterMonoid,
    `AdapterSmooth,
    `AdapterFold,
    `AdapterTetrahedron,
    `AdapterLogicCodes,
    `AdapterRNS,
    `AdapterSpectral3x3,
    `AdapterReedSolomon,
    `AdapterTotientMobius,
    `AdapterWeightedDAG,
    `AdapterRealDIMACS,
    `SpineMaster,
    `TetraSpineMaster,
    `FullSpineCapstone14
  ]
