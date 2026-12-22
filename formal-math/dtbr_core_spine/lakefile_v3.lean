import Lake
open Lake DSL

package dtbr_core_spine_v3 where
  leanOptions := #[]

@[default_target]
lean_lib DTBRCoreSpineV3 where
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
    `AdapterLattice,
    `AdapterGroupHom,
    `AdapterCombinatorics,
    `AdapterProbability,
    `AdapterChebyshev,
    `AdapterHomology,
    `AdapterCategoryDFA,
    `SpineMaster,
    `TetraSpineMaster,
    `FullSpineCapstone14,
    `MonographSpineCapstone22
  ]
