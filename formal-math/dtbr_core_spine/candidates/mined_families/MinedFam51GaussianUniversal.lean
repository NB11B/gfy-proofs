import DTBRCore
namespace MinedFam51GaussianUniversal
open DTBRCore

structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq

def gZero : Gauss := ⟨0, 0⟩
def gOne : Gauss := ⟨1, 0⟩
def gAdd (x y : Gauss) : Gauss := ⟨x.re + y.re, x.im + y.im⟩
def gMul (x y : Gauss) : Gauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gConj (x : Gauss) : Gauss := ⟨x.re, -x.im⟩
def gNorm (x : Gauss) : Int := x.re * x.re + x.im * x.im

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hm

theorem g_mul_comm (x y : Gauss) : gMul x y = gMul y x := by
  cases x; cases y; unfold gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_mul_assoc (x y z : Gauss) : gMul (gMul x y) z = gMul x (gMul y z) := by
  cases x; cases y; cases z; unfold gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_mul_one (x : Gauss) : gMul x gOne = x := by
  cases x; unfold gMul gOne; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_one_mul (x : Gauss) : gMul gOne x = x := by
  cases x; unfold gMul gOne; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_add_comm (x y : Gauss) : gAdd x y = gAdd y x := by
  cases x; cases y; unfold gAdd; simp only [Gauss.mk.injEq]; exact ⟨by omega, by omega⟩

theorem g_conj_invol (x : Gauss) : gConj (gConj x) = x := by
  cases x; unfold gConj; simp only [Gauss.mk.injEq]; exact ⟨trivial, by omega⟩

theorem g_conj_mul (x y : Gauss) : gConj (gMul x y) = gMul (gConj x) (gConj y) := by
  cases x; cases y; unfold gConj gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_norm_conj (x : Gauss) : gNorm (gConj x) = gNorm x := by
  cases x; unfold gNorm gConj; grind

theorem g_norm_mul (a b c d : Int) : gNorm (gMul ⟨a, b⟩ ⟨c, d⟩) = gNorm ⟨a, b⟩ * gNorm ⟨c, d⟩ := by
  unfold gNorm gMul; grind

theorem g_norm_nonneg (x : Gauss) : 0 ≤ gNorm x := by
  unfold gNorm
  exact Int.add_nonneg (sq_nonneg x.re) (sq_nonneg x.im)

end MinedFam51GaussianUniversal
