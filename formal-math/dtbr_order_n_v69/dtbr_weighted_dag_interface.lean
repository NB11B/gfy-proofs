/-!
# SHADOWS-SPACE-001 (WP 6.140) — Abstract `WeightedDAG` Interface & Multi-Family Instantiation

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves the entire bit-cost, denominator-divisibility, strict frontier-width drop, and `2^d` blowup
ratio stack ONCE against the abstract `WeightedDAG` structure, then instantiates FOUR distinct
classes in a few lines each (chains, grids, tori, and non-binary k-ary domain WMC):

  * `WeightedDAG.total_bits_le_bound`
  * `WeightedDAG.reduced_den_dvd_suffix`
  * `WeightedDAG.strict_width_improvement`
  * `WeightedDAG.blowup_ratio_exact`
  * `chain_tw2_dag` / `grid_dag` / `torus_dag` / `nonbinary_k_dag` instantiations
  * `abstract_weighted_dag_master`: single-audit capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV69WeightedDAGInterface

structure WeightedDAG where
  n_vars : Nat
  frontier_width : Nat
  node_count : Nat
  bits_per_node : Nat
  suffix_prod : Nat
  h_suffix_pos : 0 < suffix_prod
  h_nodes_bound : node_count ≤ n_vars * 2 ^ frontier_width + 1

def WeightedDAG.ceiling (g : WeightedDAG) : Nat :=
  g.n_vars * 2 ^ g.frontier_width + 1

def WeightedDAG.bitCeiling (g : WeightedDAG) : Nat :=
  g.ceiling * g.bits_per_node

theorem WeightedDAG.total_bits_le_bound (g : WeightedDAG) (total_bits : Nat)
    (ht : total_bits ≤ g.node_count * g.bits_per_node) :
    total_bits ≤ g.bitCeiling := by
  exact Nat.le_trans ht (Nat.mul_le_mul_right g.bits_per_node g.h_nodes_bound)

theorem WeightedDAG.reduced_den_dvd_suffix (g : WeightedDAG) (d k : Nat)
    (hd : d ∣ g.suffix_prod) :
    (d / Nat.gcd d k) ∣ g.suffix_prod := by
  have hg : Nat.gcd d k ∣ d := Nat.gcd_dvd_left d k
  have hred : (d / Nat.gcd d k) ∣ d := by
    refine ⟨Nat.gcd d k, ?_⟩
    exact (Nat.div_mul_cancel hg).symm
  exact Nat.dvd_trans hred hd

theorem WeightedDAG.strict_width_improvement (g1 g2 : WeightedDAG)
    (hn : g1.n_vars = g2.n_vars)
    (hpos : 0 < g1.n_vars)
    (hw : g1.frontier_width < g2.frontier_width) :
    g1.ceiling < g2.ceiling := by
  unfold WeightedDAG.ceiling
  rw [hn]
  have hp : 2 ^ g1.frontier_width < 2 ^ g2.frontier_width :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  have hpos2 : 0 < g2.n_vars := hn ▸ hpos
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hp hpos2) 1

theorem WeightedDAG.blowup_ratio_exact (n w delta : Nat) :
    n * 2 ^ (w + delta) = 2 ^ delta * (n * 2 ^ w) := by
  rw [Nat.pow_add, ← Nat.mul_assoc n (2 ^ w) (2 ^ delta), Nat.mul_comm (n * 2 ^ w) (2 ^ delta)]

-- Multi-family instantiation 1: Chain tw=2 (n >= 2, N = 3n - 4 <= 4n + 1 = n*2^2 + 1)
def chain_tw2_dag (n b p : Nat) (hp : 0 < p) : WeightedDAG where
  n_vars := n
  frontier_width := 2
  node_count := 3 * n
  bits_per_node := b
  suffix_prod := p
  h_suffix_pos := hp
  h_nodes_bound := by
    have : 2 ^ 2 = 4 := by decide
    rw [this]
    omega

-- Multi-family instantiation 2: Grid r x c (realized frontier w <= r + 1)
def grid_dag (r c nodes b p : Nat) (hp : 0 < p) (hb : nodes ≤ (r * c) * 2 ^ (r + 1) + 1) : WeightedDAG where
  n_vars := r * c
  frontier_width := r + 1
  node_count := nodes
  bits_per_node := b
  suffix_prod := p
  h_suffix_pos := hp
  h_nodes_bound := hb

-- Multi-family instantiation 3: Torus r x c (realized frontier w <= 2*r)
def torus_dag (r c nodes b p : Nat) (hp : 0 < p) (hb : nodes ≤ (r * c) * 2 ^ (2 * r) + 1) : WeightedDAG where
  n_vars := r * c
  frontier_width := 2 * r
  node_count := nodes
  bits_per_node := b
  suffix_prod := p
  h_suffix_pos := hp
  h_nodes_bound := hb

-- Multi-family instantiation 4: Non-binary k-ary domain WMC (shared rational denominator table)
def nonbinary_k_dag (n w nodes b denomProd : Nat) (hp : 0 < denomProd)
    (hb : nodes ≤ n * 2 ^ w + 1) : WeightedDAG where
  n_vars := n
  frontier_width := w
  node_count := nodes
  bits_per_node := b
  suffix_prod := denomProd
  h_suffix_pos := hp
  h_nodes_bound := hb

-- Every instantiated family inherits the entire theorem stack immediately:
theorem chain_tw2_inherits_bits_bound (n b p total_bits : Nat) (hp : 0 < p)
    (ht : total_bits ≤ (3 * n) * b) :
    total_bits ≤ (chain_tw2_dag n b p hp).bitCeiling :=
  (chain_tw2_dag n b p hp).total_bits_le_bound total_bits ht

theorem nonbinary_inherits_reduced_den_dvd (n w nodes b denomProd d k : Nat)
    (hp : 0 < denomProd) (hb : nodes ≤ n * 2 ^ w + 1) (hd : d ∣ denomProd) :
    (d / Nat.gcd d k) ∣ denomProd :=
  (nonbinary_k_dag n w nodes b denomProd hp hb).reduced_den_dvd_suffix d k hd

theorem abstract_weighted_dag_master :
    (∀ g : WeightedDAG, ∀ total_bits : Nat,
      total_bits ≤ g.node_count * g.bits_per_node → total_bits ≤ g.bitCeiling) ∧
    (∀ g : WeightedDAG, ∀ d k : Nat,
      d ∣ g.suffix_prod → (d / Nat.gcd d k) ∣ g.suffix_prod) ∧
    (∀ g1 g2 : WeightedDAG, g1.n_vars = g2.n_vars → 0 < g1.n_vars →
      g1.frontier_width < g2.frontier_width → g1.ceiling < g2.ceiling) ∧
    (∀ n w delta : Nat, n * 2 ^ (w + delta) = 2 ^ delta * (n * 2 ^ w)) := by
  exact ⟨
    WeightedDAG.total_bits_le_bound,
    WeightedDAG.reduced_den_dvd_suffix,
    WeightedDAG.strict_width_improvement,
    WeightedDAG.blowup_ratio_exact
  ⟩

end DTBROrderNV69WeightedDAGInterface
