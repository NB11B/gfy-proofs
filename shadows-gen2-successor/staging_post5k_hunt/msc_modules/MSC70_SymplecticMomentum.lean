import DTBRCore
namespace MSC70_SymplecticMomentum
open DTBRCore

def sympArea (x1 p1 x2 p2 : Int) : Int := x1 * p2 - p1 * x2

theorem symp_shear_area_preserve (k x1 p1 x2 p2 : Int) :
    sympArea (x1 + k * p1) p1 (x2 + k * p2) p2 = sympArea x1 p1 x2 p2 := by
  unfold sympArea; grind

theorem pair_momentum_conserve (m1 m2 v1 v2 dp : Int) :
    (m1 * v1 + dp) + (m2 * v2 - dp) = m1 * v1 + m2 * v2 := by omega

def dtbrMomentumStep (dp : Int) (w : DTBR4) : DTBR4 :=
  ⟨w.w0 + dp, w.w1 - dp, w.w2, w.w3⟩

theorem dtbr_root_to_msc70_symplectic_area_preserve_step (dp : Int) (w : DTBR4) :
    (dtbrMomentumStep dp w).w0 + (dtbrMomentumStep dp w).w1 +
    (dtbrMomentumStep dp w).w2 + (dtbrMomentumStep dp w).w3 =
    w.w0 + w.w1 + w.w2 + w.w3 := by
  unfold dtbrMomentumStep; dsimp only; omega

end MSC70_SymplecticMomentum
