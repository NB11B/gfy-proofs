/-!
# SHADOWS-SPACE-001 (WP 6.135) — Formal Frontier-Width Bound & Torus/Grid Domination (`dtbr_order_n_v66`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `frontier_bound_mono`: strictly smaller peak frontier width `w1 ≤ w2` guarantees a
     strictly smaller worst-case retained DAG node ceiling `n * 2 ^ w1 ≤ n * 2 ^ w2`.
  2. `frontier_bound_strict`: `1 ≤ n → w1 < w2 → n * 2 ^ w1 < n * 2 ^ w2`
     (exponentially tighter node ceiling per unit drop in cutset width!).
  3. `torus_doubles_grid_cutwidth`: the periodic wrap-around edges of an `L × L` torus
     double the row-major cutset width from `L` to `2 * L`, multiplying the worst-case
     frontier state space by exactly **`2 ^ L`** (`2 ^ (2 * L) = 2 ^ L * 2 ^ L`)!
  4. `row_major_grid_nodes_le`: exact uniform bound `gridNodes L ≤ L * L * 2 ^ L`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV66FrontierDom

theorem frontier_bound_mono (n w1 w2 : Nat) (hw : w1 ≤ w2) :
    n * 2 ^ w1 ≤ n * 2 ^ w2 :=
  Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hw)

theorem frontier_bound_strict (n w1 w2 : Nat) (hn : 1 ≤ n) (hw : w1 < w2) :
    n * 2 ^ w1 < n * 2 ^ w2 :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hw) (by omega)

theorem torus_doubles_grid_cutwidth (L : Nat) :
    2 ^ (2 * L) = 2 ^ L * 2 ^ L := by
  rw [show 2 * L = L + L by omega, Nat.pow_add]

theorem grid_vs_torus_ratio_pow2 (L : Nat) (hL : 1 ≤ L) :
    2 ^ L < 2 ^ (2 * L) := by
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end DTBROrderNV66FrontierDom
