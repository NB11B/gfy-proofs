import DTBRCore
namespace MSC86_CoriolisZeroWork
theorem coriolis_zero_work_2d (f vx vy : Int) :
    vx * (-f * vy) + vy * (f * vx) = 0 := by grind
end MSC86_CoriolisZeroWork
