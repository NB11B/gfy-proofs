import DTBRCore
namespace MSC76_KirchhoffFlux
theorem kirchhoff_3node_div_zero (f12 f23 f31 : Int) :
    (f31 - f12) + (f12 - f23) + (f23 - f31) = 0 := by omega
end MSC76_KirchhoffFlux
