import DTBRCore
namespace MSC28_FiniteMeasure
theorem meas_incl_excl_2 (muA muB muInter : Int) (h : 0 ≤ muInter) :
    (muA + muB - muInter) ≤ muA + muB := by omega
end MSC28_FiniteMeasure
