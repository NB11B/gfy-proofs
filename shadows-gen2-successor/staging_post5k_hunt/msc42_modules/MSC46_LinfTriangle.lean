import DTBRCore
namespace MSC46_LinfTriangle
def absI (z : Int) : Int := if 0 ≤ z then z else -z
def linf2 (x : Int × Int) : Int := max (absI x.1) (absI x.2)
theorem linf2_triangle (x y : Int × Int) :
    linf2 (x.1 + y.1, x.2 + y.2) ≤ linf2 x + linf2 y := by
  unfold linf2 absI
  have h1 : (if 0 ≤ x.1 + y.1 then x.1 + y.1 else -(x.1 + y.1)) ≤
      (if 0 ≤ x.1 then x.1 else -x.1) + (if 0 ≤ y.1 then y.1 else -y.1) := by
    split <;> split <;> split <;> omega
  have h2 : (if 0 ≤ x.2 + y.2 then x.2 + y.2 else -(x.2 + y.2)) ≤
      (if 0 ≤ x.2 then x.2 else -x.2) + (if 0 ≤ y.2 then y.2 else -y.2) := by
    split <;> split <;> split <;> omega
  exact Int.max_le.mpr ⟨by omega, by omega⟩
end MSC46_LinfTriangle
