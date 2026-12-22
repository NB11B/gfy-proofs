import DTBRCore
namespace MSC47_AdjointInvol
def dot2 (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2
def matVec (a b c d : Int) (v : Int × Int) : Int × Int := (a * v.1 + b * v.2, c * v.1 + d * v.2)
theorem adjoint_transpose_2x2 (a b c d : Int) (u v : Int × Int) :
    dot2 (matVec a b c d u) v = dot2 u (matVec a c b d v) := by
  unfold dot2 matVec; grind
end MSC47_AdjointInvol
