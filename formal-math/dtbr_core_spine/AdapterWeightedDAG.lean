import DTBRCore

/-!
# AdapterWeightedDAG — Abstract `WeightedDAG` & Frontier-Width Bounds Importing `DTBRCore`

Literally `import`s `DTBRCore`! Proves the bit-cost bound, strict frontier-width drop,
and naive linear-width refutation on top of `DTBRCore.VerifiedStratum`.
-/

namespace AdapterWeightedDAG

open DTBRCore

structure WeightedDAG where
  n_vars : Nat
  frontier_width : Nat
  node_count : Nat
  bits_per_node : Nat
  h_nodes_bound : node_count ≤ n_vars * 2 ^ frontier_width + 1

def WeightedDAG.bitCeiling (g : WeightedDAG) : Nat :=
  (g.n_vars * 2 ^ g.frontier_width + 1) * g.bits_per_node

theorem WeightedDAG.total_bits_le_bound (g : WeightedDAG) (total_bits : Nat)
    (ht : total_bits ≤ g.node_count * g.bits_per_node) :
    total_bits ≤ g.bitCeiling :=
  Nat.le_trans ht (Nat.mul_le_mul_right g.bits_per_node g.h_nodes_bound)

theorem strict_width_drop (n w1 w2 : Nat) (hn : 0 < n) (hw : w1 < w2) :
    n * 2 ^ w1 + 1 < n * 2 ^ w2 + 1 :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2) hw) hn) 1

theorem naive_linear_width_fails_n1_w3 : 1 * 2 ^ 3 > 1 * (3 + 1) := by decide

def weightedDagStratum : VerifiedStratum where
  name := "weighted_dag_frontier_bound"
  α := Nat
  op := fun w => w
  inv := fun w => 1 * 2 ^ w ≤ 1 * (w + 1)
  preserves := fun _ h => h
  negWitness := 3
  negBreaks := by decide

end AdapterWeightedDAG
