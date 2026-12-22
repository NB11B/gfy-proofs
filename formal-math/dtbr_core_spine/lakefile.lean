import Lake
open Lake DSL

package dtbr_core_spine where
  leanOptions := #[]

@[default_target]
lean_lib DTBRCoreSpine where
  roots := #[`DTBRCore, `AdapterMonoid, `AdapterSmooth, `AdapterFold, `AdapterTetrahedron, `AdapterLogicCodes, `AdapterRNS, `SpineMaster, `TetraSpineMaster]
