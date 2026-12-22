import DTBRCore
namespace MSC42_HadamardParseval
theorem parseval_hadamard_2 (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by grind
end MSC42_HadamardParseval
