import DTBRCore
namespace MSC92_SIRPopInvariant
theorem sir_total_pop_conserved (s i r inf rec : Int) :
    (s - inf) + (i + inf - rec) + (r + rec) = s + i + r := by omega
end MSC92_SIRPopInvariant
