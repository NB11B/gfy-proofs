import DTBRCore
import AdapterWeightedDAG
namespace MinedFam120
open DTBRCore AdapterWeightedDAG

theorem bitcost_mono_n (n1 n2 w b : Nat) (hn : n1 ≤ n2) :
    (n1 * 2 ^ w + 1) * b ≤ (n2 * 2 ^ w + 1) * b := by
  have hm : n1 * 2 ^ w ≤ n2 * 2 ^ w := Nat.mul_le_mul_right _ hn
  exact Nat.mul_le_mul_right b (by omega)

theorem bitcost_mono_b (n w b1 b2 : Nat) (hb : b1 ≤ b2) :
    (n * 2 ^ w + 1) * b1 ≤ (n * 2 ^ w + 1) * b2 :=
  Nat.mul_le_mul_left _ hb

theorem bitcost_depth_add (c1 c2 : Nat) : c1 ≤ c1 + c2 ∧ c2 ≤ c1 + c2 := ⟨by omega, by omega⟩

theorem bitcost_pow2_gt_lin_4 : 4 * (4 + 1) < 4 * 2 ^ 4 := by decide
theorem bitcost_pow2_gt_lin_8 : 8 * (8 + 1) < 8 * 2 ^ 8 := by decide
theorem bitcost_pow2_gt_lin_16 : 16 * (16 + 1) < 16 * 2 ^ 16 := by decide
theorem bitcost_unshared_tree_exp (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]; omega

theorem bitcost_linear_tree_fails : ¬ (2 ^ 4 ≤ 4 + 1) := by decide
theorem bitcost_base_pos (n w : Nat) : 0 < n * 2 ^ w + 1 := by omega

def bitcostStratum : VerifiedStratum where
  name := "BitCostPositiveBound"
  α := Nat
  op := fun b => b + 1
  inv := fun b => 0 < (4 * 2 ^ 2 + 1) * b
  preserves := fun _ _ => Nat.mul_pos (by decide) (by omega)
  negWitness := 0
  negBreaks := by decide

end MinedFam120
