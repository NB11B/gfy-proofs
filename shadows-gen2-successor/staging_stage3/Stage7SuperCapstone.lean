import DTBRCore
import Stage7ROBPReduction
import Stage7NechiporukAndRandROBP
import Stage7Nechiporuk2BlockWitness

/-!
# Stage7SuperCapstone

Unifies all **3 Stage 7 modules** into a single Lean 4.37.1 kernel audit:
  1. `Stage7ROBPReduction`           (ROBP communication-to-space reduction for `EQ_k`, `IP2_k`, `DISJ_k`)
  2. `Stage7NechiporukAndRandROBP`   (pure-`Nat` Nechiporuk product bound + randomized ROBP LBs)
  3. `Stage7Nechiporuk2BlockWitness` (concrete 2-block `IP2_k` collision witness for `k ∈ {2, 4}`)

Zero Mathlib, zero floats, zero rationals, zero `sorry`.
-/

namespace Stage7SuperCapstone

open Stage7ROBPReduction Stage7NechiporukAndRandROBP Stage7Nechiporuk2BlockWitness

theorem stage7_master_audit :
    -- 1. Pure-Nat Nechiporuk product sweep k ∈ {2, 4}
    ((prodNat [4, 4] = 16 ∧ prodNat [4, 4] ≤ 2 ^ sumNat [2, 2] ∧ 2 ^ 3 < prodNat [4, 4]) ∧
     (prodNat [16, 16] = 256 ∧ prodNat [16, 16] ≤ 2 ^ sumNat [4, 4] ∧ 2 ^ 7 < prodNat [16, 16])) ∧
    -- 2. Concrete ROBP exact k ≤ w space lower bound for IP2_k
    (∀ (k W w : Nat) (P : SplitROBP k W),
      W ≤ Stage5SharpSATDAGBounds.keyVol w →
      (∀ a ∈ Stage5SharpSATDAGBounds.allAssigns k,
       ∀ b ∈ Stage5SharpSATDAGBounds.allAssigns k, P.eval a b = Stage5IP2HalfCutLB.ip2 a b) →
      k ≤ w) ∧
    -- 3. Concrete 2-block IP2_k Nechiporuk collision on k = 4 (s1=4, s2=3, total 7 < 8)
    (let e1 := fun bs => Stage5ParityOBDDCollision.bitsToNat bs % Stage5SharpSATDAGBounds.keyVol 4
     let e2 := fun bs => Stage5ParityOBDDCollision.bitsToNat bs % Stage5SharpSATDAGBounds.keyVol 3
     (∃ a ∈ Stage5SharpSATDAGBounds.allAssigns 4, ∃ b ∈ Stage5SharpSATDAGBounds.allAssigns 4,
      ∃ e ∈ Stage5SharpSATDAGBounds.allAssigns 4, a ≠ b ∧ e1 a = e1 b ∧ Stage5IP2HalfCutLB.ip2 a e ≠ Stage5IP2HalfCutLB.ip2 b e) ∨
     (∃ a ∈ Stage5SharpSATDAGBounds.allAssigns 4, ∃ b ∈ Stage5SharpSATDAGBounds.allAssigns 4,
      ∃ e ∈ Stage5SharpSATDAGBounds.allAssigns 4, a ≠ b ∧ e2 a = e2 b ∧ Stage5IP2HalfCutLB.ip2 a e ≠ Stage5IP2HalfCutLB.ip2 b e)) :=
  ⟨ nechiporuk_sweep_2_4
  , robp_space_ge_k_ip2
  , two_block_ip2_witness_k4
  ⟩

end Stage7SuperCapstone
