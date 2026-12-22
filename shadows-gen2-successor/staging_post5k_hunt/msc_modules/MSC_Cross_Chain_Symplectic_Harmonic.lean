import DTBRCore
import MSC55_ChainComplex
import MSC70_SymplecticMomentum
import MSC31_DiscreteHarmonic
namespace MSC_Cross_Chain_Symplectic_Harmonic
open DTBRCore

theorem common_ancestor_omega_comp_dtbr4
    (s : Int × Int × Int) (dp : Int) (w : DTBR4) (u M : Int)
    (hmean : 4 * u = w.w0 + w.w1 + w.w2 + w.w3)
    (h0 : w.w0 ≤ M) (h1 : w.w1 ≤ M) (h2 : w.w2 ≤ M) (h3 : w.w3 ≤ M) :
    DTBRCore.Comp MSC55_ChainComplex.triChain.d MSC55_ChainComplex.triChain.d s = (0, 0, 0) ∧
    (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w0 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w1 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w2 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w3 =
      w.w0 + w.w1 + w.w2 + w.w3 ∧
    u ≤ M :=
  ⟨ MSC55_ChainComplex.dtbr_root_to_msc55_chain_complex_boundary_sq_zero s
  , MSC70_SymplecticMomentum.dtbr_root_to_msc70_symplectic_area_preserve_step dp w
  , MSC31_DiscreteHarmonic.dtbr_root_to_msc31_discrete_harmonic_max_principle w u M hmean h0 h1 h2 h3
  ⟩

end MSC_Cross_Chain_Symplectic_Harmonic
