import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage5ParityOBDDCollision

/-!
# Stage5SemanticIndistinguishability

Turns the cardinality/pigeonhole collision into **full semantic impossibility
(fooling-set) lower bounds** with zero Mathlib, zero `sorry`, zero floats, zero RNG:
  1. **Parity semantic impossibility:** any collision `(a, b)` with `xorBits a ≠ xorBits b`
     admits NO decoder `dec : Nat → Bool` computing `evenParityF` from `enc`.
  2. **Half-cut (`k` vs `k`, `n = 2k`) Equality Fooling-Set Lower Bound:**
     for ANY `k`, ANY width `w < k`, ANY encoder `enc : List Bool → Nat` into `< keyVol w`,
     and ANY decoder `dec : Nat → List Bool → Bool`, it is impossible that
     `∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, dec (enc a) b = (a == b)`.
  3. Concrete sweep across half-cuts `k ∈ {1, 2, 4}` (`n ∈ {2, 4, 8}` variables).
-/

namespace Stage5SemanticIndistinguishability

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon Stage5ParityOBDDCollision

-- =====================================================================
-- 1. Parity-Cut Semantic Indistinguishability
-- =====================================================================

/-- Any collision on two assignments with opposite parity refutes every decoder `dec`. -/
theorem parity_no_decoder_of_collision
    (enc : List Bool → Nat) (a b : List Bool)
    (hcol : enc a = enc b)
    (hxor : xorBits a ≠ xorBits b) :
    ∀ dec : Nat → Bool, dec (enc a) = evenParityF a → dec (enc b) ≠ evenParityF b := by
  intro dec ha hb
  have h1 : evenParityF a = evenParityF b := by
    rw [← ha, hcol, hb]
  unfold evenParityF at h1
  apply hxor
  cases hx : xorBits a <;> cases hy : xorBits b <;> simp_all

/-- Concrete parity semantic impossibility witness: `dec` cannot separate `[false, false]` and `[true, false]` under any colliding encoder. -/
theorem parity_concrete_collision_witness :
    xorBits [false, false] ≠ xorBits [true, false] ∧
    evenParityF [false, false] = true ∧
    evenParityF [true, false] = false := by
  decide

-- =====================================================================
-- 2. Half-Cut (`k` vs `k`, `n = 2k`) Equality Fooling-Set Lower Bound
-- =====================================================================

/-- Half-cut equality predicate `EQ_k(x, y)`. -/
def eqCut (x y : List Bool) : Bool := x == y

/-- Fooling-set step: if `enc a = enc b` with `a ≠ b`, NO decoder computes `EQ_k` from `(enc a, y)`. -/
theorem eq_fooling_set_no_decoder
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool) (a b : List Bool)
    (hcol : enc a = enc b) (hne : a ≠ b) :
    ¬ (dec (enc a) a = eqCut a a ∧ dec (enc b) a = eqCut b a) := by
  intro ⟨ha, hb⟩
  have hsame : eqCut a a = eqCut b a := by
    rw [← ha, hcol, hb]
  unfold eqCut at hsame
  simp only [beq_self_eq_true] at hsame
  have hba : b = a := eq_of_beq hsame.symm
  exact hne hba.symm

/-- **General Half-Cut (`k` vs `k`, `n = 2k`) Communication / OBDD Lower Bound:**
    NO routing protocol with cut width `w` satisfying `2^w < 2^k` (i.e. `w < k`)
    can compute `EQ_k` on all pairs `(a, b) ∈ {0, 1}^k × {0, 1}^k`! -/
theorem eq_half_cut_lower_bound
    (k w : Nat) (hsmall : keyVol w < 2 ^ k)
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool)
    (hbound : ∀ a ∈ allAssigns k, enc a < keyVol w) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, dec (enc a) b = eqCut a b) := by
  intro hcorrect
  have hgt : keyVol w < (allAssigns k).length := by
    rw [allAssigns_length]; exact hsmall
  rcases encoder_collision_of_gt_keyVol (allAssigns k) (allAssigns_nodup k) enc w hbound hgt
    with ⟨a, ha, b, hb, hne, hcol⟩
  exact eq_fooling_set_no_decoder enc dec a b hcol hne
    ⟨hcorrect a ha a ha, hcorrect b hb a ha⟩

/-- Verified half-cut sweep across **`k ∈ {1, 2, 4}`** (`n = 2k ∈ {2, 4, 8}` total variables):
    every encoder with width `k - 1` fails semantically on `EQ_k` for every decoder `dec`. -/
theorem eq_half_cut_sweep_1_2_4
    (enc1 enc2 enc4 : List Bool → Nat)
    (dec1 dec2 dec4 : Nat → List Bool → Bool)
    (h1 : ∀ a ∈ allAssigns 1, enc1 a < keyVol 0)
    (h2 : ∀ a ∈ allAssigns 2, enc2 a < keyVol 1)
    (h4 : ∀ a ∈ allAssigns 4, enc4 a < keyVol 3) :
    (¬ ∀ a ∈ allAssigns 1, ∀ b ∈ allAssigns 1, dec1 (enc1 a) b = eqCut a b) ∧
    (¬ ∀ a ∈ allAssigns 2, ∀ b ∈ allAssigns 2, dec2 (enc2 a) b = eqCut a b) ∧
    (¬ ∀ a ∈ allAssigns 4, ∀ b ∈ allAssigns 4, dec4 (enc4 a) b = eqCut a b) :=
  ⟨ eq_half_cut_lower_bound 1 0 (by decide) enc1 dec1 h1
  , eq_half_cut_lower_bound 2 1 (by decide) enc2 dec2 h2
  , eq_half_cut_lower_bound 4 3 (by decide) enc4 dec4 h4
  ⟩

end Stage5SemanticIndistinguishability
