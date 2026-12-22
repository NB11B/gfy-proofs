import DTBRCore
namespace MSC62_SampleCenteredSum
theorem centered_sum_zero_3 (x1 x2 x3 : Int) :
    let s := x1 + x2 + x3
    (3 * x1 - s) + (3 * x2 - s) + (3 * x3 - s) = 0 := by
  dsimp only; omega
end MSC62_SampleCenteredSum
