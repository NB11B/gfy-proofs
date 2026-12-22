import DTBRCore
namespace MSC12_QuadDiscShift

def disc (a b c : Int) : Int := b * b - 4 * a * c

theorem disc_shift_invariant (a b c k : Int) :
    disc a (b + 2 * a * k) (a * k * k + b * k + c) = disc a b c := by
  unfold disc; grind

theorem disc_scale_quad (s a b c : Int) :
    disc (s * a) (s * b) (s * c) = s * s * disc a b c := by
  unfold disc; grind

end MSC12_QuadDiscShift
