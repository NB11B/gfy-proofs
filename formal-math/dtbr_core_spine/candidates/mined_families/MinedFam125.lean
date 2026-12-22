import DTBRCore
namespace MinedFam125
open DTBRCore

-- 2-path diamond network s -> {a, b} -> t with capacities (c_sa, c_sb, c_at, c_bt)
def validFlow (csa csb cat cbt fsa fsb fat fbt : Nat) : Prop :=
  fsa ≤ csa ∧ fsb ≤ csb ∧ fat ≤ cat ∧ fbt ≤ cbt ∧ fsa = fat ∧ fsb = fbt

theorem weak_duality_st_cut (csa csb cat cbt fsa fsb fat fbt : Nat)
    (hf : validFlow csa csb cat cbt fsa fsb fat fbt) :
    fsa + fsb ≤ csa + csb := by
  unfold validFlow at hf; omega

theorem weak_duality_at_cut (csa csb cat cbt fsa fsb fat fbt : Nat)
    (hf : validFlow csa csb cat cbt fsa fsb fat fbt) :
    fsa + fsb ≤ cat + cbt := by
  unfold validFlow at hf; omega

theorem weak_duality_mixed_1 (csa csb cat cbt fsa fsb fat fbt : Nat)
    (hf : validFlow csa csb cat cbt fsa fsb fat fbt) :
    fsa + fsb ≤ csa + cbt := by
  unfold validFlow at hf; omega

theorem weak_duality_mixed_2 (csa csb cat cbt fsa fsb fat fbt : Nat)
    (hf : validFlow csa csb cat cbt fsa fsb fat fbt) :
    fsa + fsb ≤ cat + csb := by
  unfold validFlow at hf; omega

theorem maxflow_eq_mincut_witness : validFlow 3 4 5 2 3 2 3 2 ∧ 3 + 2 = 3 + 2 := by
  unfold validFlow; omega
theorem zero_flow_valid (csa csb cat cbt : Nat) :
    validFlow csa csb cat cbt 0 0 0 0 := by
  unfold validFlow; omega
theorem flow_cap_mono (c1 c2 f : Nat) (hf : f ≤ c1) (hc : c1 ≤ c2) : f ≤ c2 := by omega
theorem flow_conservation_req : ¬ (validFlow 3 4 5 2 3 4 1 2) := by
  unfold validFlow; omega
theorem maxflow_mincut_3_4_5_2 : (3 + 2 : Nat) = min (3 + 4) (min (5 + 2) (min (3 + 2) (5 + 4))) := by decide

def maxflowStratum : VerifiedStratum where
  name := "FlowCapacityBound"
  α := Nat
  op := fun f => min 5 (f + 1)
  inv := fun f => f ≤ 5
  preserves := fun _ _ => by omega
  negWitness := 6
  negBreaks := by decide

end MinedFam125
