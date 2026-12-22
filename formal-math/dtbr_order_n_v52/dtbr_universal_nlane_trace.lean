/-!
# SHADOWS-SPACE-001 (WP 6.106) — Universal `n`-Lane Path-Chain Trace Law (`dtbr_order_n_v52`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves the **universal telescoping recurrence** of the exact `n`-lane path-chain trace formula
  `trPath(p_1, ..., p_{n-1}) = n - 2 * sum(1/p_i) + sum(1/(p_i * p_{i+1}))`
in exact cleared-denominator integer form across ALL chain lengths:
  1. `trPath_base_1`: `[p]` → `2p - 2`.
  2. `trPath_step_exact`: extending `p :: rest` by prepending `a` adds `1 - 2/a + 1/(a * p)`.
  3. `trPath_recovers_2edge`: recovers `c1(p, q) = 2pq - 2p - 2q + 1` (WP 6.98).
  4. `trPath_recovers_3edge`: recovers `c1_4(p, q, r) = 3pqr - 2pq - 2pr - 2qr + p + r` (WP 6.100).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV52NLaneTrace

def prodList : List Int → Int
  | [] => 1
  | p :: t => p * prodList t

def sumInvNum : List Int → Int
  | [] => 0
  | p :: t => prodList t + p * sumInvNum t

def sumAdjInvNum : List Int → Int
  | [] => 0
  | [_] => 0
  | p :: q :: t => prodList t + p * sumAdjInvNum (q :: t)

def trPathNum (ps : List Int) : Int :=
  ((ps.length + 1 : Nat) : Int) * prodList ps - 2 * sumInvNum ps + sumAdjInvNum ps

theorem trPath_base_1 (p : Int) : trPathNum [p] = 2 * p - 2 := by
  simp [trPathNum, prodList, sumInvNum, sumAdjInvNum]

theorem trPath_step_exact (a p : Int) (rest : List Int) :
    trPathNum (a :: p :: rest) =
      a * trPathNum (p :: rest) + (a - 2) * prodList (p :: rest) + prodList rest := by
  unfold trPathNum
  simp only [List.length_cons, prodList, sumInvNum, sumAdjInvNum]
  simp only [Int.natCast_add, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  rw [show a * ((rest.length : Int) * (p * prodList rest)) =
          (rest.length : Int) * (a * (p * prodList rest)) by
        rw [← Int.mul_assoc, Int.mul_comm a (rest.length : Int), Int.mul_assoc]]
  rw [show a * (2 * prodList rest) = 2 * (a * prodList rest) by
        rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]]
  rw [show a * (2 * (p * sumInvNum rest)) = 2 * (a * (p * sumInvNum rest)) by
        rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]]
  rw [show a * (((1 : Nat) : Int) * (p * prodList rest)) = a * (p * prodList rest) by simp]
  simp only [Int.natCast_one, Int.one_mul]
  omega

theorem trPath_recovers_2edge (p q : Int) :
    trPathNum [p, q] = p * q + (2 * p * q - 2 * p - 2 * q + 1) := by
  simp only [trPathNum, prodList, sumInvNum, sumAdjInvNum, List.length_cons, List.length_nil]
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_assoc]
  omega

theorem trPath_recovers_3edge (p q r : Int) :
    trPathNum [p, q, r] = p * q * r + (3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r) := by
  simp only [trPathNum, prodList, sumInvNum, sumAdjInvNum, List.length_cons, List.length_nil]
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_assoc]
  omega

end DTBROrderNV52NLaneTrace
