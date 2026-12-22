import Lake
open Lake DSL

package dtbr_core_spine

@[default_target]
lean_lib DTBRCoreSpine where
  roots := #[
    `DTBRCore, `AdapterMonoid, `AdapterSmooth, `AdapterFold,
    `AdapterTetrahedron, `AdapterLogicCodes, `AdapterRNS,
    `AdapterSpectral3x3, `AdapterReedSolomon, `AdapterTotientMobius,
    `AdapterWeightedDAG, `AdapterRealDIMACS,
    `AdapterLattice, `AdapterGroupHom, `AdapterCombinatorics,
    `AdapterProbability, `AdapterHomology, `AdapterCategoryDFA,
    `AdapterChebyshev, `AdapterChebyshevList,
    `SpineMaster, `TetraSpineMaster, `FullSpineCapstone14,
    `MonographSpineCapstone22, `MonographSpineCapstone23,
    `SeamCombDIMACS, `SeamHomologyProb,
    `SeamLatticeDFA, `SeamRNSWeightedDAG,
    `MonographSpineCapstone25
  ]
