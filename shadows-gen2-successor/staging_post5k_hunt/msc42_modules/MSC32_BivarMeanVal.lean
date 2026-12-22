import DTBRCore
namespace MSC32_BivarMeanVal
theorem bidisc_mean_bilinear (x y : Int) :
    4 * (x * y) = (x + 1) * (y + 1) + (x + 1) * (y - 1) + (x - 1) * (y + 1) + (x - 1) * (y - 1) := by
  grind
end MSC32_BivarMeanVal
