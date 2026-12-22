import DTBRCore
namespace MSC83_MinkowskiBoost
open DTBRCore

def minkInterval (t x : Int) : Int := t * t - x * x

theorem lorentz_pythag_preserves_interval (a b t x : Int)
    (hunit : a * a - b * b = 1) :
    minkInterval (a * t + b * x) (b * t + a * x) = minkInterval t x := by
  unfold minkInterval
  have he : (a * t + b * x) * (a * t + b * x) - (b * t + a * x) * (b * t + a * x)
      = (a * a - b * b) * (t * t - x * x) := by grind
  rw [he, hunit, Int.one_mul]

theorem dtbr_root_to_msc83_minkowski_interval_invariant (w : DTBR4) :
    minkInterval w.w0 w.w1 = minkInterval (-w.w0) w.w1 := by
  unfold minkInterval; grind

end MSC83_MinkowskiBoost
