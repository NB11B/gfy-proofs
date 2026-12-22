import DTBRCore
namespace MinedFam105
open DTBRCore

def pop4 (x : Nat) : Nat := (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)
def hDist4 (x y : Nat) : Nat := pop4 (Nat.xor x y)

theorem hdist_self (x : Nat) : hDist4 x x = 0 := by unfold hDist4 pop4; simp [Nat.xor_self]
theorem hdist_symm (x y : Nat) : hDist4 x y = hDist4 y x := by unfold hDist4; change pop4 (x ^^^ y) = pop4 (y ^^^ x); rw [Nat.xor_comm]
theorem hdist_0_15 : hDist4 0 15 = 4 := by decide
theorem hdist_5_10 : hDist4 5 10 = 4 := by decide
theorem hdist_3_5 : hDist4 3 5 = 2 := by decide
theorem hdist_tri_all : ∀ x y z : Fin 16, hDist4 x.val z.val ≤ hDist4 x.val y.val + hDist4 y.val z.val := by decide
theorem hdist_le_4 : ∀ x y : Fin 16, hDist4 x.val y.val ≤ 4 := by decide
theorem hdist_non_additive_overlap : hDist4 3 5 ≠ hDist4 3 15 + hDist4 15 5 := by decide
theorem hdist_eq_zero_all : ∀ x y : Fin 16, hDist4 x.val y.val = 0 → x = y := by decide

def hammingDistStratum : VerifiedStratum where
  name := "Hamming4BitBound"
  α := Fin 16
  op := fun x => ⟨Nat.xor x.val 0, by have := Nat.xor_lt_two_pow (n := 4) x.isLt (by decide : 0 < 2^4); exact this⟩
  inv := fun x => hDist4 x.val 0 ≤ 3
  preserves := fun x hx => by simpa [Nat.xor_zero] using hx
  negWitness := ⟨15, by decide⟩
  negBreaks := by decide

end MinedFam105
