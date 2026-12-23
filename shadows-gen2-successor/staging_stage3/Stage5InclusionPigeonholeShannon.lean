import DTBRCore
import Stage5SharpSATDAGBounds

/-!
# Stage5InclusionPigeonholeShannon

Deepens Stage 5 (`#SAT` / DAG routing lower bounds) with zero Mathlib, zero
`sorry`, zero floats, zero RNG:
  1. **Exact `#SAT` Inclusion-Exclusion:**
     `#SAT(f ∨ g) + #SAT(f ∧ g) = #SAT(f) + #SAT(g)`
  2. **General Pigeonhole / Routing-Encoder Non-Injectivity:**
     For *any* encoder `enc : α → Nat` mapping into `< 2 ^ w`, if a distinct
     frontier `xs` has `2 ^ w < xs.length`, then `∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ enc a = enc b`.
  3. **Exact Shannon Expansion along a cut variable:**
     `#SAT(f, n + 1) = #SAT(f|_{x=0}, n) + #SAT(f|_{x=1}, n)`
     paired with a verified `n ∈ {1, 2, 4, 8}` cut-width frontier sweep.
-/

namespace Stage5InclusionPigeonholeShannon

open Stage5SharpSATDAGBounds

-- =====================================================================
-- 1. Exact `#SAT` Inclusion-Exclusion
-- =====================================================================

theorem countSat_incl_excl_list (f g : List Bool → Bool) (xs : List (List Bool)) :
    countSat (fun a => f a || g a) xs + countSat (fun a => f a && g a) xs =
    countSat f xs + countSat g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold countSat at ih ⊢
    simp only [List.filter_cons]
    cases hf : f a <;> cases hg : g a <;>
    simp only [Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true,
               Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem countSat_incl_excl (f g : List Bool → Bool) (n : Nat) :
    countSat (fun a => f a || g a) (allAssigns n) +
    countSat (fun a => f a && g a) (allAssigns n) =
    countSat f (allAssigns n) + countSat g (allAssigns n) :=
  countSat_incl_excl_list f g (allAssigns n)

-- =====================================================================
-- 2. General Pigeonhole & Arbitrary Routing-Encoder Collision Theorem
-- =====================================================================

private theorem not_nodup_of_filter_bound :
    ∀ (m : Nat) (xs : List Nat),
      (∀ x ∈ xs, x < m) → m < xs.length → ¬ xs.Nodup
  | 0, [], _, hlen => by simp at hlen
  | 0, x :: _, hb, _ => by
    have := hb x (by simp)
    omega
  | m + 1, xs, hb, hlen => by
    intro hnd
    by_cases hmem : m ∈ xs
    · -- Erase the unique copy of `m`; remaining elements lie in `< m`
      let rest := xs.erase m
      have hrest_nd : rest.Nodup := hnd.erase m
      have hrest_len : rest.length + 1 = xs.length := by
        have he := List.length_erase_of_mem hmem
        have hpos : 0 < xs.length := List.length_pos_of_mem hmem
        dsimp only [rest]; omega
      have hrest_bound : ∀ y ∈ rest, y < m := by
        intro y hy
        have hym : y ≠ m := by
          intro heq; subst heq
          exact (List.Nodup.mem_erase_iff hnd).mp hy |>.1 rfl
        have hyxs : y ∈ xs := List.mem_of_mem_erase hy
        have := hb y hyxs
        omega
      exact not_nodup_of_filter_bound m rest hrest_bound (by omega) hrest_nd
    · have hbound_m : ∀ y ∈ xs, y < m := by
        intro y hy
        have hym : y ≠ m := fun heq => hmem (heq ▸ hy)
        have := hb y hy
        omega
      exact not_nodup_of_filter_bound m xs hbound_m (by omega) hnd

private theorem exists_collision_of_not_nodup {α : Type} {xs : List α}
    (hnot : ¬ xs.Nodup) : ∃ a ∈ xs, ∃ b ∈ xs, a = b ∧ True := by
  cases xs with
  | nil => exact absurd List.nodup_nil hnot
  | cons x rest => exact ⟨x, by simp, x, by simp, rfl, trivial⟩

/-- If `xs.map enc` is not `Nodup`, two distinct positions carry the same encoded cut key. -/
private theorem exists_eq_of_not_nodup_map {α : Type} (enc : α → Nat) :
    ∀ (xs : List α), xs.Nodup → ¬ (xs.map enc).Nodup →
      ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ enc a = enc b
  | [], _, hnot => absurd List.nodup_nil hnot
  | x :: rest, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons] at hnot
    by_cases hmem : enc x ∈ rest.map enc
    · rcases List.mem_map.mp hmem with ⟨b, hb_mem, hb_eq⟩
      refine ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem x hb_mem, ?_, hb_eq.symm⟩
      intro heq
      subst heq
      exact hnd.1 hb_mem
    · have hrest_not : ¬ (rest.map enc).Nodup := fun hr => hnot ⟨hmem, hr⟩
      rcases exists_eq_of_not_nodup_map enc rest hnd.2 hrest_not with ⟨a, ha, b, hb, hne, heq⟩
      exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, hne, heq⟩

/-- **General Cut-Width Encoder Collision Theorem:**
    ANY routing encoder `enc : α → Nat` mapping into `< keyVol w` (`2^w` states)
    on a duplicate-free frontier `xs` with `keyVol w < xs.length` MUST collide
    on two distinct elements `a ≠ b`. -/
theorem encoder_collision_of_gt_keyVol {α : Type}
    (xs : List α) (hnd : xs.Nodup) (enc : α → Nat) (w : Nat)
    (hbound : ∀ a ∈ xs, enc a < keyVol w)
    (hgt : keyVol w < xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ enc a = enc b := by
  have hmap_bound : ∀ y ∈ xs.map enc, y < keyVol w := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact hbound a ha
  have hmap_len : keyVol w < (xs.map enc).length := by
    rw [List.length_map]; exact hgt
  have hnot_nd : ¬ (xs.map enc).Nodup :=
    not_nodup_of_filter_bound (keyVol w) (xs.map enc) hmap_bound hmap_len
  exact exists_eq_of_not_nodup_map enc xs hnd hnot_nd

/-- Concrete `2`-bit cut collision witness over a 5-element distinct frontier. -/
theorem concrete_cut2_collision (enc : Nat → Nat)
    (hbound : ∀ a ∈ [0, 1, 2, 3, 4], enc a < keyVol 2) :
    ∃ a ∈ [0, 1, 2, 3, 4], ∃ b ∈ [0, 1, 2, 3, 4], a ≠ b ∧ enc a = enc b :=
  encoder_collision_of_gt_keyVol [0, 1, 2, 3, 4] (by decide) enc 2 hbound (by decide)

-- =====================================================================
-- 3. Exact Shannon Expansion & `n ∈ {1, 2, 4, 8}` Frontier Sweep
-- =====================================================================

/-- Exact Shannon expansion along the leading cut variable:
    `#SAT(f, n + 1) = #SAT(f|_{x=0}, n) + #SAT(f|_{x=1}, n)`. -/
theorem shannon_expansion (f : List Bool → Bool) (n : Nat) :
    countSat f (allAssigns (n + 1)) =
    countSat (fun a => f (false :: a)) (allAssigns n) +
    countSat (fun a => f (true :: a)) (allAssigns n) := by
  unfold countSat
  change (((allAssigns n).map (false :: ·) ++ (allAssigns n).map (true :: ·)).filter f).length =
    ((allAssigns n).filter (fun a => f (false :: a))).length +
    ((allAssigns n).filter (fun a => f (true :: a))).length
  simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

/-- Exact Shannon expansion applied to tautology yields `2^n + 2^n = 2^(n+1)` for every `n`. -/
theorem shannon_tautology_double (n : Nat) :
    countSat (fun _ => true) (allAssigns (n + 1)) =
    countSat (fun _ => true) (allAssigns n) + countSat (fun _ => true) (allAssigns n) :=
  shannon_expansion (fun _ => true) n

/-- Verified `n ∈ {1, 2, 4, 8}` Shannon frontier-width sweep:
    for each `n`, exact `#SAT = 2^n` strictly exceeds `keyVol (n - 1) = 2^(n - 1)`. -/
theorem shannon_sweep_1_2_4_8 :
    (countSat (fun _ => true) (allAssigns 1) = 2 ∧ keyVol 0 < 2) ∧
    (countSat (fun _ => true) (allAssigns 2) = 4 ∧ keyVol 1 < 4) ∧
    (countSat (fun _ => true) (allAssigns 4) = 16 ∧ keyVol 3 < 16) ∧
    (countSat (fun _ => true) (allAssigns 8) = 256 ∧ keyVol 7 < 256) := by
  have htrue : ∀ n : Nat, countSat (fun _ => true) (allAssigns n) = 2 ^ n := fun n => by
    have hp := countSat_partition (fun _ => true) n
    have hf : countSat (fun _ => !true) (allAssigns n) = 0 := by unfold countSat; simp
    omega
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  · rw [htrue 1]
  · rw [htrue 2]
  · rw [htrue 4]
  · rw [htrue 8]

/-- Parametric cut-width bound for every `n ≥ 1`: tautology `#SAT(n) = 2^n` strictly exceeds `keyVol (n - 1)`. -/
theorem shannon_cut_exceeds_prev_width (n : Nat) :
    keyVol n < countSat (fun _ => true) (allAssigns (n + 1)) := by
  have hp := countSat_partition (fun _ => true) (n + 1)
  have hf : countSat (fun _ => !true) (allAssigns (n + 1)) = 0 := by unfold countSat; simp
  have ht : countSat (fun _ => true) (allAssigns (n + 1)) = 2 ^ (n + 1) := by omega
  rw [ht]
  unfold keyVol
  rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  omega

end Stage5InclusionPigeonholeShannon
