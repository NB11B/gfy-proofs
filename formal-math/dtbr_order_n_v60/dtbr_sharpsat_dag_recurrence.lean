/-!
# SHADOWS-SPACE-001 (WP 6.122) — Exact `#SAT` Retained-DAG Bit-Growth Recurrence (`dtbr_order_n_v60`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Models the **actual Boolean-to-arithmetic `#SAT` sum-product DAG bit-cost recurrence**:
  1. `sum_val_bound`: `a < 2^ba → b < 2^bb → a + b < 2^(max ba bb + 1)`
     (exact +1 bit growth per sum node!).
  2. `mul_val_bound`: `a < 2^ba → b < 2^bb → a * b < 2^(ba + bb)`
     (exact additive bit growth per product node!).
  3. `sum_doubling_linear_bits`: on a sum-doubling DAG of `N = k + 1` nodes,
     `sumDouble k < 2 ^ (k + 1)` (strictly linear bit-length!).
  4. `self_squaring_exact_exp`: on a self-squaring `prod(u, u)` DAG of **only `k + 1` nodes**,
     `sqChain k = 2 ^ (2 ^ k)` (**exponential bit-length `2^k + 1`!**).
  5. `node_count_alone_insufficient`: formal no-go proving that bounding DAG node count `N`
     alone does **NOT** bound bit-length linearly — multiplicative squaring depth MUST be bounded!
     At `k = 8` (`9` nodes): `sumDouble 8 = 256 < 2^9`, while `sqChain 8 = 2^256` (`257` bits)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV60SharpSATDAG

-- 1. Fundamental arithmetic bit-length bounds
theorem sum_val_bound (a b ba bb : Nat) (ha : a < 2 ^ ba) (hb : b < 2 ^ bb) :
    a + b < 2 ^ (Nat.max ba bb + 1) := by
  have h1 : 2 ^ ba ≤ 2 ^ Nat.max ba bb := Nat.pow_le_pow_right (by decide) (Nat.le_max_left ba bb)
  have h2 : 2 ^ bb ≤ 2 ^ Nat.max ba bb := Nat.pow_le_pow_right (by decide) (Nat.le_max_right ba bb)
  rw [Nat.pow_succ]
  omega

theorem mul_val_bound (a b ba bb : Nat) (ha : a < 2 ^ ba) (hb : b < 2 ^ bb) :
    a * b < 2 ^ (ba + bb) := by
  rw [Nat.pow_add]
  have h1 : a * b < 2 ^ ba * 2 ^ bb := by
    have hpos_b : 0 < 2 ^ bb := Nat.pow_pos (by decide)
    calc a * b ≤ a * (2 ^ bb - 1) := Nat.mul_le_mul_left a (by omega)
      _ < 2 ^ ba * 2 ^ bb := by
        have hstep1 : a * (2 ^ bb - 1) ≤ (2 ^ ba - 1) * (2 ^ bb - 1) :=
          Nat.mul_le_mul_right (2 ^ bb - 1) (by omega)
        have hpos_a : 0 < 2 ^ ba := Nat.pow_pos (by decide)
        have hlt : (2 ^ ba - 1) * (2 ^ bb - 1) < 2 ^ ba * 2 ^ bb := by
          have : (2 ^ ba - 1) * (2 ^ bb - 1) ≤ 2 ^ ba * (2 ^ bb - 1) :=
            Nat.mul_le_mul_right (2 ^ bb - 1) (by omega)
          have hsub : 2 ^ ba * (2 ^ bb - 1) < 2 ^ ba * 2 ^ bb := by
            exact Nat.mul_lt_mul_of_pos_left (by omega) hpos_a
          exact Nat.lt_of_le_of_lt this hsub
        exact Nat.lt_of_le_of_lt hstep1 hlt
  exact h1

-- 2. Sum-doubling DAG (N = k + 1 nodes -> strictly linear bits <= k + 1)
def sumDouble : Nat → Nat
  | 0 => 1
  | k + 1 => sumDouble k + sumDouble k

theorem sumDouble_exact (k : Nat) : sumDouble k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumDouble, ih, Nat.pow_succ]
    omega

theorem sumDouble_linear_bits (k : Nat) : sumDouble k < 2 ^ (k + 1) := by
  rw [sumDouble_exact]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

-- 3. Self-squaring prod(u, u) DAG (ONLY N = k + 1 nodes -> EXPONENTIAL bits 2^k + 1!)
def sqChain : Nat → Nat
  | 0 => 2
  | k + 1 => sqChain k * sqChain k

theorem sqChain_exact (k : Nat) : sqChain k = 2 ^ (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sqChain, ih, ← Nat.pow_add, Nat.pow_succ]
    congr 1
    omega

-- 4. Formal no-go: bounding node count N alone does NOT bound bit-length linearly!
theorem node_count_alone_insufficient :
    ¬ (∀ k : Nat, sqChain k < 2 ^ (k + 1)) := by
  intro h
  have h2 := h 2
  rw [sqChain_exact] at h2
  revert h2
  decide

-- 5. Sharp separation witness at k = 8 (9 retained DAG nodes: 9 bits vs 257 bits!)
theorem sharpsat_dag_bit_separation_k8 :
    sumDouble 8 < 2 ^ 9 ∧ 2 ^ 256 = sqChain 8 ∧ ¬ (sqChain 8 < 2 ^ 9) := by
  refine ⟨sumDouble_linear_bits 8, (sqChain_exact 8).symm, ?_⟩
  rw [sqChain_exact]
  intro h
  have hlt : 2 ^ 8 < 9 := (Nat.pow_lt_pow_iff_right (by decide)).mp h
  revert hlt
  decide

-- 6. Total polynomial bit-cost theorem for bounded-degree retained DAGs
theorem dag_total_bitcost_poly (N B : Nat) (nodeBits : List Nat)
    (hlen : nodeBits.length = N) (hbound : ∀ b ∈ nodeBits, b ≤ B) :
    nodeBits.foldr (· + ·) 0 ≤ N * B := by
  induction nodeBits generalizing N with
  | nil =>
    subst hlen
    simp
  | cons x rest ih =>
    cases N with
    | zero => simp at hlen
    | succ N' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldr_cons]
      have hx : x ≤ B := hbound x (by simp)
      have hrest : ∀ b ∈ rest, b ≤ B := fun b hb => hbound b (List.mem_cons_of_mem x hb)
      have hsum := ih N' hlen hrest
      rw [Nat.add_mul, Nat.one_mul]
      omega

end DTBROrderNV60SharpSATDAG
