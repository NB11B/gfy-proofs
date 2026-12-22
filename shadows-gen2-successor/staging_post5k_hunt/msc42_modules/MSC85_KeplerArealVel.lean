import DTBRCore
namespace MSC85_KeplerArealVel
def angMom2 (rx ry vx vy : Int) : Int := rx * vy - ry * vx
theorem central_force_preserves_L (rx ry vx vy k : Int) :
    angMom2 rx ry (vx + k * rx) (vy + k * ry) = angMom2 rx ry vx vy := by
  unfold angMom2; grind
end MSC85_KeplerArealVel
