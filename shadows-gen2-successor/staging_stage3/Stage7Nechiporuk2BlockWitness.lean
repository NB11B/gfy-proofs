import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5ParityOBDDCollision
import Stage5IP2HalfCutLB
import Stage7NechiporukAndRandROBP

/-!
# Stage7Nechiporuk2BlockWitness

Concrete **2-block `IP2_k` subfunction collision witness** wired directly into
`Stage7NechiporukAndRandROBP.nechiporuk_block_collision`:

For any two disjoint `k`-bit blocks with bit budgets `(s1, s2)` summing to
**strictly less than `2 * k`** (`s1 + s2 < 2 * k`), at least one block satisfies
`s_i < k` (`keyVol s_i < 2^k`), forcing two **distinct** `IP2_k` subfunctions
(separated by a standard $\mathbb{F}_2$ basis vector `e_j`) to collide under ANY encoder!

Zero Mathlib, zero floats, zero rationals, zero `sorry`.
-/

namespace Stage7Nechiporuk2BlockWitness

open Stage5SharpSATDAGBounds Stage5ParityOBDDCollision
open Stage5IP2HalfCutLB Stage7NechiporukAndRandROBP

/-- **2-Block Nechiporuk Collision Theorem for `IP2_k`:**
    If `s1 + s2 < 2 * k`, then for ANY encoders `enc1, enc2` mapping the `k`-bit
    subfunction indices into `< keyVol s1` and `< keyVol s2`, at least one block
    collides on two distinct rows `a ≠ b` that are semantically separated by a basis vector `e`. -/
theorem two_block_ip2_collision (k s1 s2 : Nat)
    (hsum : s1 + s2 < 2 * k)
    (enc1 enc2 : List Bool → Nat)
    (hb1 : ∀ a ∈ allAssigns k, enc1 a < keyVol s1)
    (hb2 : ∀ a ∈ allAssigns k, enc2 a < keyVol s2) :
    (∃ a ∈ allAssigns k, ∃ b ∈ allAssigns k, ∃ e ∈ allAssigns k,
        a ≠ b ∧ enc1 a = enc1 b ∧ ip2 a e ≠ ip2 b e) ∨
    (∃ a ∈ allAssigns k, ∃ b ∈ allAssigns k, ∃ e ∈ allAssigns k,
        a ≠ b ∧ enc2 a = enc2 b ∧ ip2 a e ≠ ip2 b e) := by
  have hor : s1 < k ∨ s2 < k := by omega
  rcases hor with h1 | h2
  · left
    have hgt : keyVol s1 < (allAssigns k).length := by
      rw [allAssigns_length]; unfold keyVol
      exact Nat.pow_lt_pow_right (by decide) h1
    rcases nechiporuk_block_collision (allAssigns k) (allAssigns_nodup k) enc1 s1 hb1 hgt
      with ⟨a, ha, b, hb, hne, hcol⟩
    rcases ip2_separates_distinct k a b
      (length_of_mem_allAssigns k a ha) (length_of_mem_allAssigns k b hb) hne
      with ⟨e, he, hsep⟩
    exact ⟨a, ha, b, hb, e, he, hne, hcol, hsep⟩
  · right
    have hgt : keyVol s2 < (allAssigns k).length := by
      rw [allAssigns_length]; unfold keyVol
      exact Nat.pow_lt_pow_right (by decide) h2
    rcases nechiporuk_block_collision (allAssigns k) (allAssigns_nodup k) enc2 s2 hb2 hgt
      with ⟨a, ha, b, hb, hne, hcol⟩
    rcases ip2_separates_distinct k a b
      (length_of_mem_allAssigns k a ha) (length_of_mem_allAssigns k b hb) hne
      with ⟨e, he, hsep⟩
    exact ⟨a, ha, b, hb, e, he, hne, hcol, hsep⟩

/-- Concrete **`k = 2` (`s1 = 1, s2 = 2`, total `3 < 4`)** witness with explicit modulo encoders. -/
theorem two_block_ip2_witness_k2 :
    let e1 := fun bs => bitsToNat bs % keyVol 1
    let e2 := fun bs => bitsToNat bs % keyVol 2
    (∃ a ∈ allAssigns 2, ∃ b ∈ allAssigns 2, ∃ e ∈ allAssigns 2,
        a ≠ b ∧ e1 a = e1 b ∧ ip2 a e ≠ ip2 b e) ∨
    (∃ a ∈ allAssigns 2, ∃ b ∈ allAssigns 2, ∃ e ∈ allAssigns 2,
        a ≠ b ∧ e2 a = e2 b ∧ ip2 a e ≠ ip2 b e) :=
  two_block_ip2_collision 2 1 2 (by decide)
    (fun bs => bitsToNat bs % keyVol 1) (fun bs => bitsToNat bs % keyVol 2)
    (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-- Concrete **`k = 4` (`s1 = 4, s2 = 3`, total `7 < 8`)** witness with explicit modulo encoders. -/
theorem two_block_ip2_witness_k4 :
    let e1 := fun bs => bitsToNat bs % keyVol 4
    let e2 := fun bs => bitsToNat bs % keyVol 3
    (∃ a ∈ allAssigns 4, ∃ b ∈ allAssigns 4, ∃ e ∈ allAssigns 4,
        a ≠ b ∧ e1 a = e1 b ∧ ip2 a e ≠ ip2 b e) ∨
    (∃ a ∈ allAssigns 4, ∃ b ∈ allAssigns 4, ∃ e ∈ allAssigns 4,
        a ≠ b ∧ e2 a = e2 b ∧ ip2 a e ≠ ip2 b e) :=
  two_block_ip2_collision 4 4 3 (by decide)
    (fun bs => bitsToNat bs % keyVol 4) (fun bs => bitsToNat bs % keyVol 3)
    (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))

end Stage7Nechiporuk2BlockWitness
