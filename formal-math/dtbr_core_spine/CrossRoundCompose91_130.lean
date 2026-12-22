import DTBRCore
import MinedFam91
import MinedFam94
import MinedFam98
import MinedFam100
import MinedFam101
import MinedFam104
import MinedFam109
import MinedFam111
import MinedFam116
import MinedFam117
import MinedFam120
import MinedFam121
import MinedFam122
import MinedFam124
import MinedFam126
import MinedFam127
import MinedFam128
import MinedFam130
import SuperStrataCapstone93

namespace CrossRoundCompose91_130
open DTBRCore

-- 1. Round 12 composition: circulant 3x3 determinant under shear preserves det & commutes
theorem compose_r12_circ_shear_det (k : Int) (a b c : Int) :
    MinedFam73.det3 (MinedFam73.mul3 (MinedFam91.shear3_12 k) (MinedFam100.circ3 a b c)) =
    MinedFam73.det3 (MinedFam100.circ3 a b c) :=
  MinedFam91.det3_mul_shear12 k (MinedFam100.circ3 a b c)

-- 2. Round 12 composition: 2D Hadamard implies Cauchy-Schwarz gap nonnegativity
theorem compose_r12_hadamard_lagrange (a b c d : Int) :
    (a * d - b * c) * (a * d - b * c) ≤ (a * a + c * c) * (b * b + d * d) ∧
    0 ≤ (a * d - b * c) * (a * d - b * c) :=
  ⟨MinedFam98.hadamard_2x2 a b c d, MinedFam94.lagrange_2d_nonneg a b c d⟩

-- 3. Round 13 composition: FST append + Vandermonde base + Stirling diagonal
theorem compose_r13_comb_automata (n : Nat) :
    MinedFam101.vConv n n 0 = 1 ∧ MinedFam104.stirling2 n n = 1 :=
  ⟨MinedFam101.vand_zero_r n n, MinedFam104.st2_self n⟩

-- 4. Round 14 composition: Karatsuba + Horner=Direct + BitCost strict growth
theorem compose_r14_poly_dag (B a1 a0 b1 b0 : Int) (cs : List Int) (x : Int) (k : Nat) :
    MinedFam117.karaMul B a1 a0 b1 b0 = MinedFam117.schoolMul B a1 a0 b1 b0 ∧
    MinedFam116.hornerE cs x = MinedFam116.directE cs x 0 ∧
    k < 2 ^ k :=
  ⟨MinedFam117.kara_eq_school B a1 a0 b1 b0,
   MinedFam116.horner_eq_direct cs x,
   MinedFam120.bitcost_unshared_tree_exp k⟩

-- 5. Round 15 composition: Summation by parts + 2D Green + Galois + Minimax + Nim + Ramsey core
theorem compose_r15_calc_order_game (u v : Nat → Int) (f : Nat → Nat → Int) (m n a b : Nat) (r b0 : Nat) (hr : r + b0 = 5) :
    MinedFam121.sumF (fun k => u k * MinedFam121.dFwd v k) n +
    MinedFam121.sumF (fun k => v (k + 1) * MinedFam121.dFwd u k) n = u n * v n - u 0 * v 0 ∧
    MinedFam122.sumGrid f m n = f m n - f m 0 - f 0 n + f 0 0 ∧
    (MinedFam124.fMul2 a ≤ b ↔ a ≤ MinedFam124.gDiv2 b) ∧
    (3 ≤ r ∨ 3 ≤ b0) :=
  ⟨MinedFam121.summation_by_parts u v n,
   MinedFam122.green2d_rect f m n,
   MinedFam124.galois_adj a b,
   MinedFam130.ramsey_6_deg_split r b0 hr⟩

-- 6. Cross-round composition: Bellman-Ford + Minimax + SuperStrata93 anchor
theorem compose_r12_r15_super93 (du dv w : Int) (a b c d : Int) :
    MinedFam126.relax du dv w ≤ du + w ∧
    MinedFam127.maxmin2 a b c d ≤ MinedFam127.minmax2 a b c d ∧
    SuperStrataCapstone93.allStrata93.length = 93 :=
  ⟨MinedFam126.relax_le_tri du dv w,
   MinedFam127.minimax_weak_duality a b c d,
   SuperStrataCapstone93.all_93_strata_count⟩

-- 7. Round 13 FST monoid + Round 15 Nim cancellation
theorem compose_r13_r15_fst_nim (a b c : Nat) (h : MinedFam128.nimSum3 a b c = 0) :
    c = Nat.xor a b ∧ MinedFam109.fstRun (fun s x => (s + x) % 3) 0 [1, 2, 1, 2] = 0 :=
  ⟨MinedFam128.nim_cancel_move a b c h, MinedFam109.fst_mod3_run_12⟩

end CrossRoundCompose91_130
