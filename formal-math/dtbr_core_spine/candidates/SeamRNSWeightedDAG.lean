import DTBRCore
import AdapterRNS
import AdapterWeightedDAG

/-!
# SeamRNSWeightedDAG — Cross-Seam Bridge: RNS/CRT × Abstract `WeightedDAG`

Literally `import`s `DTBRCore`, `AdapterRNS`, and `AdapterWeightedDAG`.
Proves that any multi-prime modulus product `P_mod > g.bitCeiling` uniquely identifies
all exact bit-cost totals bounded by `g.node_count * g.bits_per_node`, paired with the
strict frontier-width drop law and sharp negative controls on both sides.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace SeamRNSWeightedDAG

open DTBRCore AdapterRNS AdapterWeightedDAG

theorem rns_recovers_dag_total_bits (g : WeightedDAG) (P_mod a b : Nat)
    (hcov : g.bitCeiling < P_mod)
    (ha : a ≤ g.node_count * g.bits_per_node)
    (hb : b ≤ g.node_count * g.bits_per_node)
    (hmod : a % P_mod = b % P_mod) : a = b :=
  rns_prime_count_prevents_aliasing g.bitCeiling P_mod a b hcov
    (g.total_bits_le_bound a ha)
    (g.total_bits_le_bound b hb)
    hmod

theorem seam_rns_dag_sharp_controls :
    (∀ n w1 w2 : Nat, 0 < n → w1 < w2 → n * 2 ^ w1 + 1 < n * 2 ^ w2 + 1) ∧
    (1 * 2 ^ 3 > 1 * (3 + 1)) ∧
    (¬ (7 < 7)) :=
  ⟨strict_width_drop, naive_linear_width_fails_n1_w3, by decide⟩

def seamRnsDagStratum : VerifiedStratum where
  name := "seam_rns_mod7_weighted_dag"
  α := Nat
  op := fun x => x % 7
  inv := fun x => x < 7
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 7
  negBreaks := by decide

end SeamRNSWeightedDAG
