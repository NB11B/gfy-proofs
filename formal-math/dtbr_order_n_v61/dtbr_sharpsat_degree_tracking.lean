/-!
# SHADOWS-SPACE-001 (WP 6.124) — Formal Syntactic Degree Tracking for `#SAT` Sum-Product DAGs (`dtbr_order_n_v61`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves the **exact syntactic degree-tracking invariant** on arbitrary `#SAT` sum-product trees/DAGs:
  1. `eval_le_pow_deg`: for ANY `d : DAG` and `W ≥ 2`, if every leaf satisfies `w ≤ W`, then
     **`eval d ≤ W ^ (deg d)`** (where `deg (leaf _) = 1`, `deg (sum a b) = max (deg a) (deg b) + 1`,
     `deg (prod a b) = deg a + deg b`).
  2. `disjoint_mul_linear_deg`: multiplying by any bounded factor `deg b ≤ c` increases degree
     **additively** (`deg (prod a b) ≤ deg a + c`).
  3. `self_alias_doubles_deg`: self-squaring (`prod a a`) **doubles** syntactic degree every layer
     (`deg (prod a a) = 2 * deg a`), driving exact exponential bit-growth!
  4. `sharpsat_output_bounded_by_2pow_n`: exact semantic `#SAT` ceiling — summing `2^n` Boolean
     assignments (each in `{0, 1}`) yields count `≤ 2 ^ n` (so the output integer is always `≤ n + 1` bits!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV61DegreeTrack

inductive DAG where
  | leaf (w : Nat)
  | sum (a b : DAG)
  | prod (a b : DAG)
  deriving DecidableEq, Repr

def eval : DAG → Nat
  | DAG.leaf w => w
  | DAG.sum a b => eval a + eval b
  | DAG.prod a b => eval a * eval b

def deg : DAG → Nat
  | DAG.leaf _ => 1
  | DAG.sum a b => Nat.max (deg a) (deg b) + 1
  | DAG.prod a b => deg a + deg b

def allLeavesLe (W : Nat) : DAG → Prop
  | DAG.leaf w => w ≤ W
  | DAG.sum a b => allLeavesLe W a ∧ allLeavesLe W b
  | DAG.prod a b => allLeavesLe W a ∧ allLeavesLe W b

theorem eval_le_pow_deg (W : Nat) (hW : 2 ≤ W) (d : DAG) (hl : allLeavesLe W d) :
    eval d ≤ W ^ (deg d) := by
  induction d with
  | leaf w =>
    simp only [eval, deg, Nat.pow_one]
    exact hl
  | sum a b iha ihb =>
    obtain ⟨ha, hb⟩ := hl
    simp only [eval, deg, Nat.pow_succ]
    have h1 : eval a ≤ W ^ Nat.max (deg a) (deg b) :=
      Nat.le_trans (iha ha) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left (deg a) (deg b)))
    have h2 : eval b ≤ W ^ Nat.max (deg a) (deg b) :=
      Nat.le_trans (ihb hb) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right (deg a) (deg b)))
    have hmul : 2 * W ^ Nat.max (deg a) (deg b) ≤ W ^ Nat.max (deg a) (deg b) * W := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left (W ^ Nat.max (deg a) (deg b)) hW
    omega
  | prod a b iha ihb =>
    obtain ⟨ha, hb⟩ := hl
    simp only [eval, deg, Nat.pow_add]
    exact Nat.mul_le_mul (iha ha) (ihb hb)

theorem disjoint_mul_linear_deg (a b : DAG) (c : Nat) (hb : deg b ≤ c) :
    deg (DAG.prod a b) ≤ deg a + c := by
  simp only [deg]
  omega

theorem self_alias_doubles_deg (a : DAG) :
    deg (DAG.prod a a) = 2 * deg a := by
  simp only [deg]
  omega

-- Exact #SAT semantic bound: counting over any list of Boolean indicators in {0, 1}
def sumBoolInd : List Nat → Nat
  | [] => 0
  | b :: rest => b + sumBoolInd rest

theorem sumBoolInd_le_length (bs : List Nat) (h : ∀ b ∈ bs, b ≤ 1) :
    sumBoolInd bs ≤ bs.length := by
  induction bs with
  | nil => simp [sumBoolInd]
  | cons b rest ih =>
    simp only [sumBoolInd, List.length_cons]
    have hb : b ≤ 1 := h b (by simp)
    have hrest : ∀ x ∈ rest, x ≤ 1 := fun x hx => h x (List.mem_cons_of_mem b hx)
    have := ih hrest
    omega

theorem sharpsat_output_bounded_by_2pow_n (n : Nat) (bs : List Nat)
    (hlen : bs.length = 2 ^ n) (hind : ∀ b ∈ bs, b ≤ 1) :
    sumBoolInd bs ≤ 2 ^ n := by
  rw [← hlen]
  exact sumBoolInd_le_length bs hind

end DTBROrderNV61DegreeTrack
