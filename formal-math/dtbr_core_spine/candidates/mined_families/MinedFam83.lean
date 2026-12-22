import DTBRCore
namespace MinedFam83
open DTBRCore

def omega4 (w : DTBR4) : Int := w.w0 + w.w1 + w.w2 + w.w3
def mix01 (p : Int) (w : DTBR4) : DTBR4 :=
  ⟨(p - 1) * w.w0 + w.w1, w.w0 + (p - 1) * w.w1, p * w.w2, p * w.w3⟩
def mix12 (p : Int) (w : DTBR4) : DTBR4 :=
  ⟨p * w.w0, (p - 1) * w.w1 + w.w2, w.w1 + (p - 1) * w.w2, p * w.w3⟩
def swap01 (w : DTBR4) : DTBR4 := ⟨w.w1, w.w0, w.w2, w.w3⟩

theorem mix01_mass_scale (p : Int) (w : DTBR4) : omega4 (mix01 p w) = p * omega4 w := by
  cases w; unfold omega4 mix01; grind

theorem mix12_mass_scale (p : Int) (w : DTBR4) : omega4 (mix12 p w) = p * omega4 w := by
  cases w; unfold omega4 mix12; grind

theorem swap01_mass_pres (w : DTBR4) : omega4 (swap01 w) = omega4 w := by
  cases w; unfold omega4 swap01; dsimp only; omega

theorem mix01_p2_sum_pres (w : DTBR4) :
    (mix01 2 w).w0 + (mix01 2 w).w1 = 2 * (w.w0 + w.w1) := by
  cases w; unfold mix01; grind

theorem mix01_p2_tail_scaled (w : DTBR4) :
    (mix01 2 w).w2 = 2 * w.w2 ∧ (mix01 2 w).w3 = 2 * w.w3 := by
  cases w; unfold mix01; exact ⟨rfl, rfl⟩

theorem mix01_nonneg_pres (p : Int) (hp : 1 ≤ p) (w : DTBR4)
    (h0 : 0 ≤ w.w0) (h1 : 0 ≤ w.w1) (h2 : 0 ≤ w.w2) (h3 : 0 ≤ w.w3) :
    0 ≤ (mix01 p w).w0 ∧ 0 ≤ (mix01 p w).w1 ∧ 0 ≤ (mix01 p w).w2 ∧ 0 ≤ (mix01 p w).w3 := by
  unfold mix01
  refine ⟨Int.add_nonneg (Int.mul_nonneg (by omega) h0) h1,
          Int.add_nonneg h0 (Int.mul_nonneg (by omega) h1),
          Int.mul_nonneg (by omega) h2,
          Int.mul_nonneg (by omega) h3⟩

theorem mix01_centroid_fixed (p : Int) (c : Int) :
    mix01 p ⟨c, c, c, c⟩ = ⟨p * c, p * c, p * c, p * c⟩ := by
  unfold mix01; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mix01_swap01_comm (p : Int) (w : DTBR4) :
    mix01 p (swap01 w) = swap01 (mix01 p w) := by
  cases w; unfold mix01 swap01; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mix01_zero_tail_pres (p : Int) (w : DTBR4) (h2 : w.w2 = 0) (h3 : w.w3 = 0) :
    (mix01 p w).w2 = 0 ∧ (mix01 p w).w3 = 0 := by
  unfold mix01; rw [h2, h3]; exact ⟨by grind, by grind⟩

def baryStratum : VerifiedStratum where
  name := "BarycentricSimplexMass"
  α := DTBR4
  op := swap01
  inv := fun w => omega4 w = 4
  preserves := fun w hw => by rw [swap01_mass_pres]; exact hw
  negWitness := ⟨1, 1, 1, 0⟩
  negBreaks := by decide

end MinedFam83
