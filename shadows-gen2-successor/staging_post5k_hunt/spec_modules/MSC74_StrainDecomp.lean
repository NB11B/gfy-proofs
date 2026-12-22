import DTBRCore
namespace MSC74_StrainDecomp

theorem strain_symm_skew_recon (a b c d : Int) :
    ((a + a) + (a - a) = 2 * a) ∧
    ((b + c) + (b - c) = 2 * b) ∧
    ((c + b) + (c - b) = 2 * c) ∧
    ((d + d) + (d - d) = 2 * d) := by omega

theorem skew_zero_work (b c x y : Int) :
    (b - c) * x * y + (c - b) * y * x = 0 := by grind

end MSC74_StrainDecomp
