import DTBRCore
namespace MSC51_AffineCollinear
def orient2 (ax ay bx by_ cx cy : Int) : Int :=
  (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
theorem orient2_translate_inv (tx ty ax ay bx by_ cx cy : Int) :
    orient2 (ax + tx) (ay + ty) (bx + tx) (by_ + ty) (cx + tx) (cy + ty) =
    orient2 ax ay bx by_ cx cy := by
  unfold orient2; grind
end MSC51_AffineCollinear
