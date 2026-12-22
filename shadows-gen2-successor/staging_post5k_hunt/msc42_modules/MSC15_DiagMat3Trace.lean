import DTBRCore
namespace MSC15_DiagMat3Trace
def detDiag3 (d : Int × Int × Int) : Int := d.1 * d.2.1 * d.2.2
def mulDiag3 (x y : Int × Int × Int) : Int × Int × Int := (x.1 * y.1, x.2.1 * y.2.1, x.2.2 * y.2.2)
theorem diag3_det_mul (x y : Int × Int × Int) :
    detDiag3 (mulDiag3 x y) = detDiag3 x * detDiag3 y := by
  unfold detDiag3 mulDiag3; grind
end MSC15_DiagMat3Trace
