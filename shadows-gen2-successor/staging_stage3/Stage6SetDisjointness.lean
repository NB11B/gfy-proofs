import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon
import Stage5ParityOBDDCollision
import Stage5IP2HalfCutLB
import Stage6YaoMinimax

/-!
# Stage6SetDisjointness

Canonical **Set Disjointness (`DISJ_k`) fooling-set lower bound** reusing
the exact same Stage 5/6 harness (`encoder_collision_of_gt_keyVol` +
`Stage6YaoMinimax.exists_min_le_avg`) with **zero** reliance on `IP2_k`'s
`𝔽₂` orthogonality!

Fooling set: `{(S, Sᶜ) : S ∈ {0, 1}^k}` of cardinality `2^k`.
  - For every `S`, `disj S (compl S) = true`.
  - For any `a ≠ b` of equal length, `disj a (compl b) = false ∨ disj b (compl a) = false`.
  - Therefore NO width-`w < k` encoder/decoder pair computes `DISJ_k`.

Zero Mathlib, zero floats, zero rationals, zero `sorry`.
-/

namespace Stage6SetDisjointness

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon
open Stage5ParityOBDDCollision Stage5IP2HalfCutLB Stage6YaoMinimax

/-- Set disjointness on bitvector indicators: `true` iff no coordinate is `(true, true)`. -/
def disj : List Bool → List Bool → Bool
  | x :: xs, y :: ys => !(x && y) && disj xs ys
  | _, _ => true

/-- Bitwise complement `Sᶜ`. -/
def compl (xs : List Bool) : List Bool := xs.map (!·)

theorem compl_length (xs : List Bool) : (compl xs).length = xs.length := by
  unfold compl; exact List.length_map _

/-- Every pair `(S, Sᶜ)` in the fooling set is disjoint. -/
theorem disj_self_compl : ∀ (xs : List Bool), disj xs (compl xs) = true
  | [] => rfl
  | x :: rest => by
    unfold compl
    simp only [List.map_cons, disj]
    cases x <;> simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true]
    · exact disj_self_compl rest
    · exact disj_self_compl rest

/-- **Fooling-set cross-entry property:** for any `a ≠ b` of equal length,
    either `a ∩ bᶜ ≠ ∅` or `b ∩ aᶜ ≠ ∅`. -/
theorem disj_fooling_pair :
    ∀ (a b : List Bool), a.length = b.length → a ≠ b →
      disj a (compl b) = false ∨ disj b (compl a) = false
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hne => by
    have hxy_len : xs.length = ys.length := by simp at hlen; exact hlen
    by_cases hxy : x = y
    · subst hxy
      have hrest : xs ≠ ys := fun h => hne (by rw [h])
      rcases disj_fooling_pair xs ys hxy_len hrest with hl | hr
      · left; unfold compl; simp only [List.map_cons, disj]; rw [show compl ys = ys.map (!·) from rfl] at hl; rw [hl, Bool.and_false]
      · right; unfold compl; simp only [List.map_cons, disj]; rw [show compl xs = xs.map (!·) from rfl] at hr; rw [hr, Bool.and_false]
    · cases x <;> cases y
      · exact absurd rfl hxy
      · right; unfold compl; simp [disj]
      · left; unfold compl; simp [disj]
      · exact absurd rfl hxy

/-- **Semantic `DISJ_k` fooling-set refutation:**
    any collision `enc a = enc b` with `a ≠ b` refutes every decoder `dec`. -/
theorem disj_no_decoder_of_collision
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool) (a b : List Bool)
    (hlen : a.length = b.length) (hne : a ≠ b) (hcol : enc a = enc b) :
    ¬ (dec (enc a) (compl a) = disj a (compl a) ∧
       dec (enc b) (compl b) = disj b (compl b) ∧
       dec (enc a) (compl b) = disj a (compl b) ∧
       dec (enc b) (compl a) = disj b (compl a)) := by
  intro ⟨haa, hbb, hab, hba⟩
  rcases disj_fooling_pair a b hlen hne with h1 | h2
  · have hsame : disj a (compl b) = disj b (compl b) := by
      rw [← hab, hcol, hbb]
    rw [h1, disj_self_compl b] at hsame
    cases hsame
  · have hsame : disj b (compl a) = disj a (compl a) := by
      rw [← hba, ← hcol, haa]
    rw [h2, disj_self_compl a] at hsame
    cases hsame

/-- **General Half-Cut `DISJ_k` Lower Bound (reuses Stage 5 `encoder_collision_of_gt_keyVol`):**
    NO encoder with width `w < k` (`keyVol w < 2^k`) admits ANY decoder computing `DISJ_k`. -/
theorem disj_half_cut_lower_bound
    (k w : Nat) (hsmall : keyVol w < 2 ^ k)
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool)
    (hbound : ∀ a ∈ allAssigns k, enc a < keyVol w) :
    ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, dec (enc a) b = disj a b) := by
  intro hcorrect
  have hgt : keyVol w < (allAssigns k).length := by
    rw [allAssigns_length]; exact hsmall
  rcases encoder_collision_of_gt_keyVol (allAssigns k) (allAssigns_nodup k) enc w hbound hgt
    with ⟨a, ha, b, hb, hne, hcol⟩
  have hlena := length_of_mem_allAssigns k a ha
  have hlenb := length_of_mem_allAssigns k b hb
  have hca : compl a ∈ allAssigns k := mem_allAssigns_of_length k (compl a) (by rw [compl_length, hlena])
  have hcb : compl b ∈ allAssigns k := mem_allAssigns_of_length k (compl b) (by rw [compl_length, hlenb])
  exact disj_no_decoder_of_collision enc dec a b (hlena.trans hlenb.symm) hne hcol
    ⟨hcorrect a ha (compl a) hca, hcorrect b hb (compl b) hcb,
     hcorrect a ha (compl b) hcb, hcorrect b hb (compl a) hca⟩

/-- Verified **`DISJ_k`** sweep across **`k ∈ {2, 4, 8}`** (`n = 2k ∈ {4, 8, 16}` total variables). -/
theorem disj_fooling_set_sweep_2_4_8
    (enc2 enc4 enc8 : List Bool → Nat)
    (dec2 dec4 dec8 : Nat → List Bool → Bool)
    (h2 : ∀ a ∈ allAssigns 2, enc2 a < keyVol 1)
    (h4 : ∀ a ∈ allAssigns 4, enc4 a < keyVol 3)
    (h8 : ∀ a ∈ allAssigns 8, enc8 a < keyVol 7) :
    (¬ ∀ a ∈ allAssigns 2, ∀ b ∈ allAssigns 2, dec2 (enc2 a) b = disj a b) ∧
    (¬ ∀ a ∈ allAssigns 4, ∀ b ∈ allAssigns 4, dec4 (enc4 a) b = disj a b) ∧
    (¬ ∀ a ∈ allAssigns 8, ∀ b ∈ allAssigns 8, dec8 (enc8 a) b = disj a b) :=
  ⟨ disj_half_cut_lower_bound 2 1 (by decide) enc2 dec2 h2
  , disj_half_cut_lower_bound 4 3 (by decide) enc4 dec4 h4
  , disj_half_cut_lower_bound 8 7 (by decide) enc8 dec8 h8
  ⟩

/-- Direct reuse of **`Stage6YaoMinimax.exists_min_le_avg`** on a weighted family of `DISJ_k` protocols. -/
theorem yao_disj_harness_reuse {P : Type}
    (w : P → Int) (encOf : P → List Bool → Nat) (decOf : P → Nat → List Bool → Bool)
    (k width : Nat) (hsmall : keyVol width < 2 ^ k) (ps : List P)
    (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 0 < w p)
    (hbound : ∀ p ∈ ps, ∀ a ∈ allAssigns k, encOf p a < keyVol width) :
    ∃ p ∈ ps, ¬ (∀ a ∈ allAssigns k, ∀ b ∈ allAssigns k, decOf p (encOf p a) b = disj a b) := by
  rcases exists_min_le_avg w (fun _ => 0) ps hne hpos with ⟨p, hp, _⟩
  exact ⟨p, hp, disj_half_cut_lower_bound k width hsmall (encOf p) (decOf p) (hbound p hp)⟩

end Stage6SetDisjointness
