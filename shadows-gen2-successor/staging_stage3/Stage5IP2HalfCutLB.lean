import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage5ParityOBDDCollision

/-!
# Stage5IP2HalfCutLB

Deterministic **Inner Product mod 2 (`IP2_k`)** half-cut lower bound using
standard $\mathbb{F}_2$ basis vectors `e_i` as instant row-separators.
Zero Mathlib, zero `sorry`, zero floats, zero RNG.
-/

namespace Stage5IP2HalfCutLB

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon Stage5ParityOBDDCollision

/-- Inner product mod 2 (`⟨x, y⟩ mod 2`). -/
def ip2 : List Bool → List Bool → Bool
  | x :: xs, y :: ys => xor (x && y) (ip2 xs ys)
  | _, _ => false

/-- Standard basis vector `e_i` of length `k` (1 at position `i`, 0 elsewhere). -/
def basisVec : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, 0 => true :: basisVec k (k + 1)
  | k + 1, i + 1 => false :: basisVec k i

/-- Every length-`k` bitstring belongs to `allAssigns k`. -/
theorem mem_allAssigns_of_length : ∀ (k : Nat) (xs : List Bool), xs.length = k → xs ∈ allAssigns k
  | 0, [], _ => by simp [allAssigns]
  | k + 1, false :: rest, h => by
    unfold allAssigns
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨rest, mem_allAssigns_of_length k rest (by simp at h; exact h), rfl⟩
  | k + 1, true :: rest, h => by
    unfold allAssigns
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨rest, mem_allAssigns_of_length k rest (by simp at h; exact h), rfl⟩

/-- Every element of `allAssigns k` has exact length `k`. -/
theorem length_of_mem_allAssigns : ∀ (k : Nat) (xs : List Bool), xs ∈ allAssigns k → xs.length = k
  | 0, xs, h => by
    simp [allAssigns] at h; subst h; rfl
  | k + 1, xs, h => by
    unfold allAssigns at h
    rcases List.mem_append.mp h with hl | hr
    · rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
      simp [length_of_mem_allAssigns k r hr]
    · rcases List.mem_map.mp hr with ⟨r, hrm, rfl⟩
      simp [length_of_mem_allAssigns k r hrm]

/-- Key helper: `ip2` against the all-zero vector is always `false`. -/
theorem ip2_all_false : ∀ (a : List Bool) (k : Nat), ip2 a (List.replicate k false) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, k + 1 => by
    simp only [List.replicate_succ, ip2, Bool.and_false, Bool.false_xor]
    exact ip2_all_false xs k

/-- Full $\mathbb{F}_2$ rank separation: distinct bitstrings of equal length are separated by some basis vector `e_i ∈ allAssigns k`. -/
theorem ip2_separates_distinct :
    ∀ (k : Nat) (a b : List Bool),
      a.length = k → b.length = k → a ≠ b →
      ∃ e ∈ allAssigns k, ip2 a e ≠ ip2 b e
  | 0, [], [], _, _, hne => absurd rfl hne
  | k + 1, x :: xs, y :: ys, ha, hb, hne => by
    have hxa : xs.length = k := by simp at ha; exact ha
    have hyb : ys.length = k := by simp at hb; exact hb
    by_cases hxy : x = y
    · subst hxy
      have hrest : xs ≠ ys := fun h => hne (by rw [h])
      rcases ip2_separates_distinct k xs ys hxa hyb hrest with ⟨e, he_mem, he_sep⟩
      refine ⟨false :: e, ?_, ?_⟩
      · exact mem_allAssigns_of_length (k + 1) (false :: e) (by simp [length_of_mem_allAssigns k e he_mem])
      · simp only [ip2, Bool.and_false, Bool.false_xor]
        exact he_sep
    · refine ⟨true :: List.replicate k false, ?_, ?_⟩
      · exact mem_allAssigns_of_length (k + 1) _ (by simp [List.length_replicate])
      · simp only [ip2, Bool.and_true, ip2_all_false, Bool.xor_false]
        exact hxy

/-- **General Half-Cut `IP2_k` Lower Bound:**
    NO routing encoder `enc` with cut width `w` satisfying `keyVol w < 2 ^ k`
    admits ANY decoder `dec` computing `IP2_k` on `{0, 1}^k × {0, 1}^k`. -/
theorem ip2_half_cut_lower_bound
    (k w : Nat) (hsmall : keyVol w < 2 ^ k)
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool)
    (hbound : ∀ a ∈ allAssigns k, enc a < keyVol w) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, dec (enc a) b = ip2 a b) := by
  intro hcorrect
  have hgt : keyVol w < (allAssigns k).length := by
    rw [allAssigns_length]; exact hsmall
  rcases encoder_collision_of_gt_keyVol (allAssigns k) (allAssigns_nodup k) enc w hbound hgt
    with ⟨a, ha, b, hb, hne, hcol⟩
  have hlen_a := length_of_mem_allAssigns k a ha
  have hlen_b := length_of_mem_allAssigns k b hb
  rcases ip2_separates_distinct k a b hlen_a hlen_b hne with ⟨e, he, hsep⟩
  apply hsep
  rw [← hcorrect a ha e he, hcol, hcorrect b hb e he]

/-- Verified half-cut **`IP2_k`** sweep across **`k ∈ {2, 4}`** (`n = 2k ∈ {4, 8}` total variables). -/
theorem ip2_half_cut_sweep_2_4
    (enc2 enc4 : List Bool → Nat)
    (dec2 dec4 : Nat → List Bool → Bool)
    (h2 : ∀ a ∈ allAssigns 2, enc2 a < keyVol 1)
    (h4 : ∀ a ∈ allAssigns 4, enc4 a < keyVol 3) :
    (¬ ∀ a ∈ allAssigns 2, ∀ b ∈ allAssigns 2, dec2 (enc2 a) b = ip2 a b) ∧
    (¬ ∀ a ∈ allAssigns 4, ∀ b ∈ allAssigns 4, dec4 (enc4 a) b = ip2 a b) :=
  ⟨ ip2_half_cut_lower_bound 2 1 (by decide) enc2 dec2 h2
  , ip2_half_cut_lower_bound 4 3 (by decide) enc4 dec4 h4
  ⟩

end Stage5IP2HalfCutLB
