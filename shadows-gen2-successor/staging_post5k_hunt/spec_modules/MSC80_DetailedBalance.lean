import DTBRCore
namespace MSC80_DetailedBalance

theorem detailed_balance_net_flux_zero (p0 p1 k01 k10 : Int)
    (hdb : p0 * k01 = p1 * k10) :
    p0 * k01 - p1 * k10 = 0 := by omega

theorem carnot_bound_cleared (tc th : Int) (htc : 0 ≤ tc) (_hth : 0 < th) :
    th - tc ≤ th := by omega

end MSC80_DetailedBalance
