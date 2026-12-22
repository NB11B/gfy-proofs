import DTBRCore
namespace MSC41_BernsteinUnity
theorem bernstein2_partition_unity (s t : Int) :
    (s - t) * (s - t) + 2 * t * (s - t) + t * t = s * s := by grind
end MSC41_BernsteinUnity
