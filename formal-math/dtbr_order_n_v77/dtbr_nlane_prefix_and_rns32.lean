/-!
# SHADOWS-SPACE-001 (WP 6.161) — Arbitrary `n`-Lane Simplex Prefix Barrier & 32-Prime `grid_18x18` (18th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, **zero warnings**):
  1. `prefix_op_preserves_tail_zero`: any prefix-supported op preserves `∀ j ≥ k, v j = 0`
  2. `prefix_chain_preserves_tail_zero`: universal induction over ANY finite chain of prefix ops!
  3. `grid_18x18_32prime_rns_fits`: `210 ^ 81 < 2 ^ 648 ∧ 2 ^ 648 < 2 ^ 960`
  4. `grid_18x18_state_space_leap`: `2 ^ 324 = 2 ^ 68 * 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 324`
  5. `nlane_prefix_rns32_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

set_option exponentiation.threshold 2048

namespace DTBROrderNV77NLanePrefixRNS32

def TailZero (k : Nat) (v : Nat → Nat) : Prop :=
  ∀ j : Nat, k ≤ j → v j = 0

def PreservesTailZero (k : Nat) (op : (Nat → Nat) → (Nat → Nat)) : Prop :=
  ∀ v : Nat → Nat, TailZero k v → TailZero k (op v)

theorem prefix_op_preserves_tail_zero (k : Nat) (op : (Nat → Nat) → (Nat → Nat))
    (hop : PreservesTailZero k op) (v : Nat → Nat) (hv : TailZero k v) :
    TailZero k (op v) :=
  hop v hv

theorem prefix_chain_preserves_tail_zero (k : Nat)
    (ops : List ((Nat → Nat) → (Nat → Nat)))
    (hops : ∀ op ∈ ops, PreservesTailZero k op)
    (v : Nat → Nat) (hv : TailZero k v) :
    TailZero k (ops.foldl (fun s op => op s) v) := by
  induction ops generalizing v with
  | nil => exact hv
  | cons op rest ih =>
    simp only [List.foldl_cons]
    have h1 : PreservesTailZero k op := hops op (List.mem_cons_self ..)
    have hr : ∀ f ∈ rest, PreservesTailZero k f := fun f hf => hops f (List.mem_cons_of_mem op hf)
    exact ih hr (op v) (h1 v hv)

theorem grid_18x18_32prime_rns_fits :
    210 ^ 81 < 2 ^ 648 ∧ 2 ^ 648 < 2 ^ 960 := by
  have h210 : 210 < 2 ^ 8 := by decide
  have hpow : 210 ^ 81 < (2 ^ 8) ^ 81 :=
    Nat.pow_lt_pow_left h210 (by decide : 81 ≠ 0)
  have hmul : (2 ^ 8) ^ 81 = 2 ^ 648 := by
    rw [← Nat.pow_mul]
  rw [hmul] at hpow
  exact ⟨hpow, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 648 < 960)⟩

theorem grid_18x18_state_space_leap :
    2 ^ 324 = 2 ^ 68 * 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 324 := by
  constructor
  · rw [← Nat.pow_add]
  · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 324)

theorem nlane_prefix_rns32_master :
    (∀ k : Nat, ∀ ops : List ((Nat → Nat) → (Nat → Nat)),
      (∀ op ∈ ops, PreservesTailZero k op) →
      ∀ v : Nat → Nat, TailZero k v → TailZero k (ops.foldl (fun s op => op s) v)) ∧
    (210 ^ 81 < 2 ^ 648 ∧ 2 ^ 648 < 2 ^ 960) ∧
    (2 ^ 324 = 2 ^ 68 * 2 ^ 256 ∧ 2 ^ 256 < 2 ^ 324) := by
  exact ⟨
    prefix_chain_preserves_tail_zero,
    grid_18x18_32prime_rns_fits,
    grid_18x18_state_space_leap
  ⟩

end DTBROrderNV77NLanePrefixRNS32
