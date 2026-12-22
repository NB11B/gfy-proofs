import DTBRCore
namespace MinedFam123
open DTBRCore

-- Complete finite lattice on Fin 4 under ≤
def iter4 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter4 f k (f x)

theorem kt_chain_step (f : Nat → Nat) (hmono : ∀ x y : Nat, x ≤ y → f x ≤ f y)
    (k : Nat) : iter4 f k 0 ≤ iter4 f (k + 1) 0 := by
  induction k with
  | zero => simp [iter4]
  | succ m ih =>
    change iter4 f m (f 0) ≤ iter4 f (m + 1) (f 0)
    have : ∀ (j : Nat) (x y : Nat), x ≤ y → iter4 f j x ≤ iter4 f j y := by
      intro j; induction j with
      | zero => intro x y h; exact h
      | succ p ihp => intro x y h; exact ihp (f x) (f y) (hmono x y h)
    exact this m (f 0) (f (f 0)) (hmono 0 (f 0) (Nat.zero_le _))

theorem kt_fixed_ceil2 : ∀ x : Fin 5, (let y := min 4 ((x.val + 1) / 2 * 2); y ≤ 4) := by decide
theorem kt_lfp_zero_id : iter4 (fun x => x) 3 0 = 0 := by decide
theorem kt_lfp_const2 : iter4 (fun _ => 2) 1 0 = 2 := by decide
theorem kt_lfp_min3 : iter4 (fun x => min 3 (x + 1)) 3 0 = 3 := by decide
theorem kt_lfp_min3_fixed : min 3 (3 + 1) = 3 := by decide
theorem kt_prefix_le_lfp : ∀ p : Fin 4, min 3 (p.val + 1) = p.val → p.val = 3 := by decide
theorem kt_toggle_no_fixed : ∀ b : Bool, (!b) ≠ b := by decide
theorem kt_nonmono_witness : (1 : Nat) ≤ 2 ∧ ¬ ((fun x => 3 - x) 1 ≤ (fun x => 3 - x) 2) := by decide

def ktStratum : VerifiedStratum where
  name := "LatticeMonotoneCap4"
  α := Nat
  op := fun x => min 4 (x + 1)
  inv := fun x => x ≤ 4
  preserves := fun _ _ => by omega
  negWitness := 5
  negBreaks := by decide

end MinedFam123
