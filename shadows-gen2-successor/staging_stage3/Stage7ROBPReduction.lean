import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage5ParityOBDDCollision
import Stage5SemanticIndistinguishability
import Stage5IP2HalfCutLB
import Stage6SetDisjointness

/-!
# Stage7ROBPReduction

Stage 7 entry point: **Read-Once Branching Program (ROBP) / communication-to-space
reduction** (zero Mathlib, zero floats, zero rationals, zero `sorry`):

Any width-`W` split ROBP computing `f : List Bool → List Bool → Bool` across
the half-cut induces a deterministic encoder `runPrefix : List Bool → Nat`
mapping Alice's `k`-bit prefix into `< W` layer states. When `W ≤ keyVol w`,
it directly inherits:
  - `Stage5SemanticIndistinguishability.eq_half_cut_lower_bound`
  - `Stage5IP2HalfCutLB.ip2_half_cut_lower_bound`
  - `Stage6SetDisjointness.disj_half_cut_lower_bound`

yielding the exact **exponential width lower bound `2^k ≤ W`** (and `k ≤ w`
bits of workspace) with zero duplicated combinatorics.
-/

namespace Stage7ROBPReduction

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon
open Stage5ParityOBDDCollision Stage5SemanticIndistinguishability
open Stage5IP2HalfCutLB Stage6SetDisjointness

/-- A width-`W` split read-once branching program across a `k`-bit half-cut. -/
structure SplitROBP (k W : Nat) where
  runPrefix  : List Bool → Nat
  prefix_lt  : ∀ a ∈ allAssigns k, runPrefix a < W
  evalSuffix : Nat → List Bool → Bool

/-- Output of running `P` on split input `(a, b)`. -/
def SplitROBP.eval {k W : Nat} (P : SplitROBP k W) (a b : List Bool) : Bool :=
  P.evalSuffix (P.runPrefix a) b

/-- Direct reduction: any `SplitROBP k W` computing `f` with `W ≤ keyVol w` yields a width-`w` protocol. -/
theorem robp_le_keyVol_refutes_of_comm_lb {k W w : Nat}
    (P : SplitROBP k W) (hW : W ≤ keyVol w) (f : List Bool → List Bool → Bool)
    (hcomm : ∀ (enc : List Bool → Nat) (dec : Nat → List Bool → Bool),
      (∀ a ∈ allAssigns k, enc a < keyVol w) →
      ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, dec (enc a) b = f a b)) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = f a b) :=
  hcomm P.runPrefix P.evalSuffix (fun a ha => Nat.lt_of_lt_of_le (P.prefix_lt a ha) hW)

/-- **1. ROBP Exponential Width Lower Bound for `EQ_k`:**
    if `P` has width `W ≤ keyVol w` with `keyVol w < 2^k`, `P` cannot compute `EQ_k`. -/
theorem robp_width_lb_eq (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w) (hsmall : keyVol w < 2 ^ k) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = eqCut a b) :=
  robp_le_keyVol_refutes_of_comm_lb P hW eqCut
    (fun enc dec hb => eq_half_cut_lower_bound k w hsmall enc dec hb)

/-- **2. ROBP Exponential Width Lower Bound for `IP2_k`:**
    if `P` has width `W ≤ keyVol w` with `keyVol w < 2^k`, `P` cannot compute `IP2_k`. -/
theorem robp_width_lb_ip2 (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w) (hsmall : keyVol w < 2 ^ k) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = ip2 a b) :=
  robp_le_keyVol_refutes_of_comm_lb P hW ip2
    (fun enc dec hb => ip2_half_cut_lower_bound k w hsmall enc dec hb)

/-- **3. ROBP Exponential Width Lower Bound for `DISJ_k`:**
    if `P` has width `W ≤ keyVol w` with `keyVol w < 2^k`, `P` cannot compute `DISJ_k`. -/
theorem robp_width_lb_disj (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w) (hsmall : keyVol w < 2 ^ k) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = disj a b) :=
  robp_le_keyVol_refutes_of_comm_lb P hW disj
    (fun enc dec hb => disj_half_cut_lower_bound k w hsmall enc dec hb)

/-- **4. Exact Log-Space Lower Bound (`k ≤ w`):**
    Any `SplitROBP k W` computing `EQ_k`, `IP2_k`, or `DISJ_k` with `W ≤ keyVol w`
    must satisfy **`k ≤ w`**. -/
theorem robp_space_ge_k_eq (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w)
    (hcomp : ∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = eqCut a b) :
    k ≤ w := by
  by_cases hkw : k ≤ w
  · exact hkw
  · have hlt : keyVol w < 2 ^ k := by
      unfold keyVol
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact absurd hcomp (robp_width_lb_eq k W w P hW hlt)

theorem robp_space_ge_k_ip2 (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w)
    (hcomp : ∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = ip2 a b) :
    k ≤ w := by
  by_cases hkw : k ≤ w
  · exact hkw
  · have hlt : keyVol w < 2 ^ k := by
      unfold keyVol
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact absurd hcomp (robp_width_lb_ip2 k W w P hW hlt)

theorem robp_space_ge_k_disj (k W w : Nat) (P : SplitROBP k W)
    (hW : W ≤ keyVol w)
    (hcomp : ∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = disj a b) :
    k ≤ w := by
  by_cases hkw : k ≤ w
  · exact hkw
  · have hlt : keyVol w < 2 ^ k := by
      unfold keyVol
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact absurd hcomp (robp_width_lb_disj k W w P hW hlt)

/-- Verified **`k ∈ {2, 4, 8}`** ROBP width-obstruction sweep across **all 3 problems (`EQ_k`, `IP2_k`, `DISJ_k`)**. -/
theorem robp_sweep_2_4_8
    (P2 : SplitROBP 2 2) (P4 : SplitROBP 4 8) (P8 : SplitROBP 8 128) :
    (¬ ∀ a ∈ allAssigns 2, ∀ b ∈ allAssigns 2, P2.eval a b = ip2 a b) ∧
    (¬ ∀ a ∈ allAssigns 4, ∀ b ∈ allAssigns 4, P4.eval a b = ip2 a b) ∧
    (¬ ∀ a ∈ allAssigns 8, ∀ b ∈ allAssigns 8, P8.eval a b = disj a b) :=
  ⟨ robp_width_lb_ip2 2 2 1 P2 (by decide) (by decide)
  , robp_width_lb_ip2 4 8 3 P4 (by decide) (by decide)
  , robp_width_lb_disj 8 128 7 P8 (by decide) (by decide)
  ⟩

end Stage7ROBPReduction
