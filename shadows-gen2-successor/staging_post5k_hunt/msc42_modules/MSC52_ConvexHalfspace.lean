import DTBRCore
namespace MSC52_ConvexHalfspace
theorem convex_combo_halfspace (x y h t w : Int) (hx : x ≤ h) (hy : y ≤ h)
    (ht : 0 ≤ t) (hw : 0 ≤ w) :
    t * x + w * y ≤ (t + w) * h := by
  have h1 : t * x ≤ t * h := Int.mul_le_mul_of_nonneg_left hx ht
  have h2 : w * y ≤ w * h := Int.mul_le_mul_of_nonneg_left hy hw
  rw [Int.add_mul]; omega
end MSC52_ConvexHalfspace
