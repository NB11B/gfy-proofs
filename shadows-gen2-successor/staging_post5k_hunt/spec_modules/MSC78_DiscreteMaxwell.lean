import DTBRCore
namespace MSC78_DiscreteMaxwell

theorem discrete_div_curl_zero (hx hy hz : Int) :
    ((hz - hy) + (hx - hz) + (hy - hx)) = 0 := by omega

theorem poynting_flux_antisymm (ex ey bx by_ : Int) :
    (ex * by_ - ey * bx) = -(ey * bx - ex * by_) := by omega

end MSC78_DiscreteMaxwell
