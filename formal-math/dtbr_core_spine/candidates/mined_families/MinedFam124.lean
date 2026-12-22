import DTBRCore
namespace MinedFam124
open DTBRCore

-- Galois connection (f a = 2*a) ⊣ (g b = b/2) on Nat
def fMul2 (a : Nat) : Nat := 2 * a
def gDiv2 (b : Nat) : Nat := b / 2

theorem galois_adj (a b : Nat) : fMul2 a ≤ b ↔ a ≤ gDiv2 b := by
  unfold fMul2 gDiv2; omega
theorem galois_unit (a : Nat) : a ≤ gDiv2 (fMul2 a) := by
  exact (galois_adj a (fMul2 a)).mp (Nat.le_refl _)
theorem galois_counit (b : Nat) : fMul2 (gDiv2 b) ≤ b := by
  exact (galois_adj (gDiv2 b) b).mpr (Nat.le_refl _)
theorem galois_f_mono (a1 a2 : Nat) (h : a1 ≤ a2) : fMul2 a1 ≤ fMul2 a2 := by
  unfold fMul2; omega
theorem galois_g_mono (b1 b2 : Nat) (h : b1 ≤ b2) : gDiv2 b1 ≤ gDiv2 b2 := by
  unfold gDiv2; omega
theorem galois_closure_idem (a : Nat) :
    gDiv2 (fMul2 (gDiv2 (fMul2 a))) = gDiv2 (fMul2 a) := by
  unfold fMul2 gDiv2; omega
theorem galois_kernel_idem (b : Nat) :
    fMul2 (gDiv2 (fMul2 (gDiv2 b))) = fMul2 (gDiv2 b) := by
  unfold fMul2 gDiv2; omega
theorem galois_strict_counit_odd : fMul2 (gDiv2 5) < 5 := by decide
theorem galois_reverse_fails : ¬ (∀ b : Nat, b ≤ fMul2 (gDiv2 b)) := by
  intro h; have h5 : 5 ≤ fMul2 (gDiv2 5) := h 5; unfold fMul2 gDiv2 at h5; omega

def galoisStratum : VerifiedStratum where
  name := "GaloisEvenSublattice"
  α := Nat
  op := fun b => fMul2 (gDiv2 b)
  inv := fun b => b % 2 = 0
  preserves := fun _ _ => by unfold fMul2 gDiv2; omega
  negWitness := 5
  negBreaks := by decide

end MinedFam124
