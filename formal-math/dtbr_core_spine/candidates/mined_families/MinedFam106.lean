import DTBRCore
namespace MinedFam106
open DTBRCore

def bxor (a b : Nat) : Nat := (a + b) % 2
def encode74 (d1 d2 d3 d4 : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let p1 := (d1 + d2 + d4) % 2
  let p2 := (d1 + d3 + d4) % 2
  let p3 := (d2 + d3 + d4) % 2
  (p1, p2, d1, p3, d2, d3, d4)
def syn74 (c : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (c1, c2, c3, c4, c5, c6, c7) := c
  ((c1 + c3 + c5 + c7) % 2) + 2 * ((c2 + c3 + c6 + c7) % 2) + 4 * ((c4 + c5 + c6 + c7) % 2)

theorem syn_zero_0000 : syn74 (encode74 0 0 0 0) = 0 := by decide
theorem syn_zero_1010 : syn74 (encode74 1 0 1 0) = 0 := by decide
theorem syn_zero_1111 : syn74 (encode74 1 1 1 1) = 0 := by decide
theorem syn_flip_pos1 : syn74 (1, 0, 0, 0, 0, 0, 0) = 1 := by decide
theorem syn_flip_pos2 : syn74 (0, 1, 0, 0, 0, 0, 0) = 2 := by decide
theorem syn_flip_pos3 : syn74 (0, 0, 1, 0, 0, 0, 0) = 3 := by decide
theorem syn_flip_pos4 : syn74 (0, 0, 0, 1, 0, 0, 0) = 4 := by decide
theorem syn_flip_pos7 : syn74 (0, 0, 0, 0, 0, 0, 1) = 7 := by decide
theorem syn_double_flip_alias : syn74 (1, 1, 0, 0, 0, 0, 0) = syn74 (0, 0, 1, 0, 0, 0, 0) := by decide

def hamming74Stratum : VerifiedStratum where
  name := "Hamming74ValidSyndrome"
  α := Nat × Nat × Nat × Nat × Nat × Nat × Nat
  op := id
  inv := fun c => syn74 c = 0
  preserves := fun _ hc => hc
  negWitness := (1, 0, 0, 0, 0, 0, 0)
  negBreaks := by decide

end MinedFam106
