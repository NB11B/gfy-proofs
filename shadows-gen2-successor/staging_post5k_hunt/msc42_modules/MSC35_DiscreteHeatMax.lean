import DTBRCore
namespace MSC35_DiscreteHeatMax
theorem heat_1d_preserves_ub (ul uc ur uNext M : Int)
    (hupd : 4 * uNext = ul + 2 * uc + ur)
    (hl : ul ≤ M) (hc : uc ≤ M) (hr : ur ≤ M) :
    uNext ≤ M := by omega
end MSC35_DiscreteHeatMax
