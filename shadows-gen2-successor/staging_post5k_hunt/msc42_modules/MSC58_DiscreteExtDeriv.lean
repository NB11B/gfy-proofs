import DTBRCore
namespace MSC58_DiscreteExtDeriv
theorem stokes_2plaquette_cancel (e01 e12 e23 e30 e13 : Int) :
    (e01 + e13 + e30) + (-e13 + e12 + e23) = e01 + e12 + e23 + e30 := by omega
end MSC58_DiscreteExtDeriv
