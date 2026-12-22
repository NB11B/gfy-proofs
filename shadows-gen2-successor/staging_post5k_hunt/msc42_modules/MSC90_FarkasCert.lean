import DTBRCore
namespace MSC90_FarkasCert
theorem farkas_infeas_cert (x1 x2 : Int)
    (h1 : x1 + x2 ≤ 1) (h2 : -x1 - x2 ≤ -2) : False := by omega
end MSC90_FarkasCert
