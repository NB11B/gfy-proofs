import DTBRCore
namespace MSC55_ChainComplex
open DTBRCore

structure Chain2 where
  C : Type
  d : C → C
  zeroC : C
  d_sq_zero : ∀ s : C, DTBRCore.Comp d d s = zeroC

theorem chain_boundary_sq_zero_dtbr (K : Chain2) (s : K.C) :
    DTBRCore.Comp K.d K.d s = K.zeroC :=
  K.d_sq_zero s

def triChain : Chain2 where
  C := Int × Int × Int
  d := fun (c2, _e01, _e12) => (0, c2, c2)
  zeroC := (0, 0, 0)
  d_sq_zero := fun (_, _, _) => rfl

theorem dtbr_root_to_msc55_chain_complex_boundary_sq_zero (s : Int × Int × Int) :
    DTBRCore.Comp triChain.d triChain.d s = (0, 0, 0) :=
  chain_boundary_sq_zero_dtbr triChain s

end MSC55_ChainComplex
