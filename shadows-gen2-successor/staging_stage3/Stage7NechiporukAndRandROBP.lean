import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage5IP2HalfCutLB
import Stage5BoundedErrorCoverLB
import Stage6YaoMinimax
import Stage7ROBPReduction

/-!
# Stage7NechiporukAndRandROBP

Two Stage 7 extensions on top of `Stage7ROBPReduction` and `Stage6YaoMinimax`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):
  1. **Nechiporuk-style subfunction-counting lower bound (pure-`Nat` product form):**
     if block `i` has `c_i ≤ 2 ^ s_i`, then `∏ c_i ≤ 2 ^ (∑ s_i)` — plus direct
     collision obstruction via `encoder_collision_of_gt_keyVol` whenever `2 ^ s_i < c_i`.
  2. **Randomized ROBP lower bounds (Yao's Minimax):**
     any positively-weighted distribution over `SplitROBP k W` programs inherits
     both the exact `IP2_k` width obstruction (`W ≤ keyVol w < 2^k`) and the
     pure-`Int` bounded-error cover bound `(q - 2e)² · 2^k ≤ q² · 2^c`.
-/

namespace Stage7NechiporukAndRandROBP

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon
open Stage5IP2HalfCutLB Stage5BoundedErrorCoverLB
open Stage6YaoMinimax Stage7ROBPReduction

-- =====================================================================
-- 1. Pure-`Nat` Nechiporuk Subfunction-Counting Lower Bound
-- =====================================================================

/-- Exact product `∏ c_i` over a list of block subfunction counts. -/
def prodNat : List Nat → Nat
  | [] => 1
  | c :: rest => c * prodNat rest

/-- Exact sum `∑ s_i` over a list of per-block bit/gate budgets. -/
def sumNat : List Nat → Nat
  | [] => 0
  | s :: rest => s + sumNat rest

/-- **Pure-`Nat` Nechiporuk Product Bound:**
    If each disjoint block `i` has `c_i ≤ 2 ^ s_i` distinct subfunctions, then
    `∏ c_i ≤ 2 ^ (∑ s_i)` (equivalently `∑ log₂ c_i ≤ ∑ s_i`, zero floats!). -/
theorem nechiporuk_block_prod_le_pow2 :
    ∀ (pairs : List (Nat × Nat)),
      (∀ p ∈ pairs, p.1 ≤ 2 ^ p.2) →
      prodNat (pairs.map Prod.fst) ≤ 2 ^ (sumNat (pairs.map Prod.snd))
  | [], _ => by simp [prodNat, sumNat]
  | (c, s) :: rest, h => by
    have hc : c ≤ 2 ^ s := h (c, s) List.mem_cons_self
    have hr := nechiporuk_block_prod_le_pow2 rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, prodNat, sumNat, Nat.pow_add]
    exact Nat.mul_le_mul hc hr

/-- **Nechiporuk Block Collision Obstruction:**
    Any block encoder of budget `s` bits (`< keyVol s`) on a distinct subfunction
    set `subfuncs` with `keyVol s < subfuncs.length` MUST collide on two distinct subfunctions. -/
theorem nechiporuk_block_collision {α : Type}
    (subfuncs : List α) (hnd : subfuncs.Nodup) (enc : α → Nat) (s : Nat)
    (hbound : ∀ f ∈ subfuncs, enc f < keyVol s)
    (hgt : keyVol s < subfuncs.length) :
    ∃ f ∈ subfuncs, ∃ g ∈ subfuncs, f ≠ g ∧ enc f = enc g :=
  encoder_collision_of_gt_keyVol subfuncs hnd enc s hbound hgt

/-- Concrete **`k ∈ {2, 4}`** Nechiporuk sweep over 2 disjoint blocks:
    - `k = 2`: `[(4, 2), (4, 2)]` has `∏ c_i = 16 ≤ 2^4 = 16` (tight), `size = 3` (`2^3 = 8 < 16`) fails!
    - `k = 4`: `[(16, 4), (16, 4)]` has `∏ c_i = 256 ≤ 2^8 = 256` (tight), `size = 7` (`2^7 = 128 < 256`) fails! -/
theorem nechiporuk_sweep_2_4 :
    (prodNat [4, 4] = 16 ∧ prodNat [4, 4] ≤ 2 ^ sumNat [2, 2] ∧ 2 ^ 3 < prodNat [4, 4]) ∧
    (prodNat [16, 16] = 256 ∧ prodNat [16, 16] ≤ 2 ^ sumNat [4, 4] ∧ 2 ^ 7 < prodNat [16, 16]) := by
  decide

-- =====================================================================
-- 2. Randomized ROBP Width Lower Bounds (via `Stage6YaoMinimax`)
-- =====================================================================

/-- **Randomized ROBP Width Lower Bound (`IP2_k`):**
    Any non-empty positively-weighted distribution over `SplitROBP k W` programs
    with `W ≤ keyVol w < 2 ^ k` contains a deterministic program `P* ∈ ps` that
    fails to compute `IP2_k` across the half-cut. -/
theorem yao_robp_ip2_width_lb (k W w : Nat)
    (hW : W ≤ keyVol w) (hsmall : keyVol w < 2 ^ k)
    (weight : SplitROBP k W → Int) (ps : List (SplitROBP k W))
    (hne : ps ≠ []) (hpos : ∀ P ∈ ps, 0 < weight P) :
    ∃ P ∈ ps, ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, P.eval a b = ip2 a b) := by
  rcases exists_min_le_avg weight (fun _ => 0) ps hne hpos with ⟨P, hP, _⟩
  exact ⟨P, hP, robp_width_lb_ip2 k W w P hW hsmall⟩

/-- **Randomized ROBP Bounded-Error Cover Lower Bound (`IP2_k`):**
    Any non-empty positively-weighted distribution over protocols whose induced
    cut covers satisfy `isBiasedRect k e q` and `|rs| ≤ 2^c` forces
    `(q - 2e)² · 2^k ≤ q² · 2^c`. -/
theorem yao_robp_bounded_error_lb (k c : Nat) (e q : Int)
    (weight : List Rect → Int) (covers : List (List Rect))
    (hne : covers ≠ []) (hpos : ∀ rs ∈ covers, 0 < weight rs)
    (hvalid : ∀ rs ∈ covers, ∀ r ∈ rs, isBiasedRect k e q r)
    (hcover : ∀ rs ∈ covers, (2 : Int) ^ k * (2 : Int) ^ k ≤ sumArea rs)
    (hbits : ∀ rs ∈ covers, rs.length ≤ 2 ^ c) :
    ∃ rs ∈ covers, (q - 2 * e) * (q - 2 * e) * (2 : Int) ^ k ≤ q * q * (2 : Int) ^ c := by
  rcases exists_min_le_avg weight (fun rs => (rs.length : Int)) covers hne hpos with ⟨rs, hrs, _⟩
  exact ⟨rs, hrs, ip2_comm_bits_lb k c e q rs (hvalid rs hrs) (hcover rs hrs) (hbits rs hrs)⟩

end Stage7NechiporukAndRandROBP
