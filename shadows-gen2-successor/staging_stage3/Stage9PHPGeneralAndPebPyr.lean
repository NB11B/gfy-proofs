import DTBRCore
import Stage8PyramidTightness
import Stage9ResolutionEntry
import Stage9PebblingWidthLB
import Stage9AtseriasDalmauPeb2
import Stage9PigeonholeCNF

/-!
# Stage9PHPGeneralAndPebPyr

General Stage 9 width lower bounds for ALL `n` and ALL `h`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. **`php_general_unsat`:** `∀ n α, evalCNF α (phpCNF n) = false`
     (removes the `n = 2^k` restriction via a clean finite pigeonhole induction).
  2. **`php_no_width_pred_refutation`:** for ALL `n ≥ 3`,
     **`¬ WResProof (phpCNF n) (n - 1) []`** via `no_wres_of_sat_filtered (fun _ => false)`.
  3. **Parametric height-`h` pyramid CNF (`pebPyrCNF h`):**
     - `pebPyr_no_width2_refutation`: for ALL `h ≥ 1`, **`¬ WResProof (pebPyrCNF h) 2 []`**
       via `no_wres_of_sat_filtered (fun v => !(v == pyrEnc h 0))`.
  4. Verified concrete sweeps across **`n ∈ {3, 4, 8, 16}`** and **`h ∈ {1, 2, 4, 8, 16}`**.
-/

namespace Stage9PHPGeneralAndPebPyr

open Stage8PyramidTightness Stage9ResolutionEntry Stage9PebblingWidthLB
open Stage9AtseriasDalmauPeb2 Stage9PigeonholeCNF

-- =====================================================================
-- 1. General Finite Pigeonhole & `phpCNF n` Unsatisfiability (ALL `n`)
-- =====================================================================

private theorem not_nodup_of_lt_bound :
    ∀ (m : Nat) (xs : List Nat),
      (∀ x ∈ xs, x < m) → m < xs.length → ¬ xs.Nodup
  | 0, xs, hb, hlen => by
    cases xs with
    | nil => simp at hlen
    | cons x _ => exact absurd (hb x List.mem_cons_self) (by omega)
  | m + 1, xs, hb, hlen => by
    intro hnd
    have hno_m : ∀ (ls : List Nat), ls.Nodup → m ∉ ls.erase m := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        by_cases ha : a = m
        · subst ha
          rw [List.erase_cons_head]
          exact hl.1
        · rw [List.erase_cons_tail (by simp [ha])]
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with hma | hrest'
          · exact ha hma.symm
          · exact ih hl.2 hrest'
    have hrest : ∀ y ∈ xs.erase m, y < m := by
      intro y hy
      have hne : y ≠ m := fun heq => hno_m xs hnd (heq ▸ hy)
      have hym : y ∈ xs := List.mem_of_mem_erase hy
      have hlt := hb y hym
      omega
    by_cases hm : m ∈ xs
    · have hlen_er := List.length_erase_of_mem hm
      have hnd_er := hnd.erase m
      have hlt_er : m < (xs.erase m).length := by omega
      exact not_nodup_of_lt_bound m (xs.erase m) hrest hlt_er hnd_er
    · have hb' : ∀ x ∈ xs, x < m := by
        intro x hx
        have hne : x ≠ m := fun heq => hm (heq ▸ hx)
        have hlt := hb x hx
        omega
      exact not_nodup_of_lt_bound m xs hb' (by omega) hnd

private theorem exists_eq_of_not_nodup_map {α : Type} (enc : α → Nat) :
    ∀ (xs : List α), xs.Nodup → ¬ (xs.map enc).Nodup →
      ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ enc a = enc b
  | [], _, hnot => absurd List.nodup_nil hnot
  | x :: rest, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons] at hnot
    by_cases hmem : enc x ∈ rest.map enc
    · rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
      exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem x hy, hne, heq.symm⟩
    · have hnot' : ¬ (rest.map enc).Nodup := fun hr => hnot ⟨hmem, hr⟩
      obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_eq_of_not_nodup_map enc rest hnd.2 hnot'
      exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, hne, heq⟩

private theorem exists_hole_sat (α : Assignment) (n i : Nat)
    (hsat : evalClause α (pigeonClause n i) = true) :
    ∃ j < n, α (phpVar n i j) = true := by
  unfold evalClause pigeonClause at hsat
  rw [List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_ev⟩ := hsat
  rw [List.mem_map] at hl_mem
  obtain ⟨j, hj_mem, rfl⟩ := hl_mem
  refine ⟨j, List.mem_range.mp hj_mem, ?_⟩
  unfold evalLit at hl_ev
  simpa using hl_ev

private theorem not_both_hole_sat (α : Assignment) (n i1 i2 j : Nat)
    (hi1 : i1 < n + 1) (hi2 : i2 < n + 1) (hlt : i1 < i2) (hj : j < n)
    (hsat : evalCNF α (holePairClauses n) = true) :
    ¬ (α (phpVar n i1 j) = true ∧ α (phpVar n i2 j) = true) := by
  intro ⟨h1, h2⟩
  have hmem : [(phpVar n i1 j, false), (phpVar n i2 j, false)] ∈ holePairClauses n := by
    unfold holePairClauses
    rw [List.mem_flatMap]
    refine ⟨i1, List.mem_range.mpr hi1, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨i2, List.mem_range.mpr hi2, ?_⟩
    rw [ite_eq_left hlt, List.mem_map]
    exact ⟨j, List.mem_range.mpr hj, rfl⟩
  unfold evalCNF at hsat
  have hcl := (List.all_eq_true.mp hsat) _ hmem
  unfold evalClause at hcl
  simp [evalLit, h1, h2] at hcl

/-- **General `PHP_{n+1}^n` Unsatisfiability for ALL `n : Nat`.** -/
theorem php_general_unsat (n : Nat) (α : Assignment) :
    evalCNF α (phpCNF n) = false := by
  classical
  cases hF : evalCNF α (phpCNF n) with
  | false => rfl
  | true =>
    cases n with
    | zero =>
      have hmem : pigeonClause 0 0 ∈ pigeonClauses 0 :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
      unfold evalCNF phpCNF at hF
      rw [List.all_append, Bool.and_eq_true] at hF
      have hcl := (List.all_eq_true.mp hF.1) _ hmem
      simp [pigeonClause, evalClause] at hcl
    | succ m =>
      let n' := m + 1
      have hsplit : evalCNF α (pigeonClauses n') = true ∧ evalCNF α (holePairClauses n') = true := by
        unfold evalCNF phpCNF at hF
        rw [List.all_append, Bool.and_eq_true] at hF
        exact hF
      let enc : Nat → Nat := fun i =>
        if h : ∃ j < n', α (phpVar n' i j) = true then Classical.choose h else 0
      have hbound : ∀ x ∈ (List.range (n' + 1)).map enc, x < n' := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        dsimp only [enc]
        by_cases h : ∃ j < n', α (phpVar n' i j) = true
        · rw [dite_eq_left h]; exact (Classical.choose_spec h).1
        · rw [dite_eq_right h]; omega
      have hlen : n' < ((List.range (n' + 1)).map enc).length := by
        rw [List.length_map, List.length_range]; omega
      have hnot_nd := not_nodup_of_lt_bound n' ((List.range (n' + 1)).map enc) hbound hlen
      obtain ⟨i1, hi1_mem, i2, hi2_mem, hne, heq⟩ :=
        exists_eq_of_not_nodup_map enc (List.range (n' + 1)) List.nodup_range hnot_nd
      have hi1 : i1 < n' + 1 := List.mem_range.mp hi1_mem
      have hi2 : i2 < n' + 1 := List.mem_range.mp hi2_mem
      have hsat_p : ∀ i < n' + 1, ∃ j < n', α (phpVar n' i j) = true := by
        intro i hi
        have hmem : pigeonClause n' i ∈ pigeonClauses n' :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        exact exists_hole_sat α n' i ((List.all_eq_true.mp hsplit.1) _ hmem)
      have hp1 := hsat_p i1 hi1
      have hp2 := hsat_p i2 hi2
      have henc1 : enc i1 < n' ∧ α (phpVar n' i1 (enc i1)) = true := by
        dsimp only [enc]; rw [dite_eq_left hp1]; exact Classical.choose_spec hp1
      have henc2 : enc i2 < n' ∧ α (phpVar n' i2 (enc i2)) = true := by
        dsimp only [enc]; rw [dite_eq_left hp2]; exact Classical.choose_spec hp2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd ⟨henc1.2, heq ▸ henc2.2⟩ (not_both_hole_sat α n' i1 i2 (enc i1) hi1 hi2 hlt henc1.1 hsplit.2)
      · exact absurd ⟨henc2.2, heq.symm ▸ henc1.2⟩ (not_both_hole_sat α n' i2 i1 (enc i2) hi2 hi1 hgt henc2.1 hsplit.2)

-- =====================================================================
-- 2. General Width-`(n - 1)` Impossibility for `phpCNF n` (`n ≥ 3`)
-- =====================================================================

/-- **General PHP Width Lower Bound:**
    For EVERY `n ≥ 3`, `phpCNF n` has NO Resolution refutation of width `≤ n - 1`
    (setting all variables `false` satisfies every hole-exclusivity clause of width `2`,
     while every pigeon-must-fly clause has width `n > n - 1`). -/
theorem php_no_width_pred_refutation (n : Nat) (hn : 3 ≤ n) :
    ¬ WResProof (phpCNF n) (n - 1) [] := by
  apply no_wres_of_sat_filtered (fun _ => false)
  unfold evalCNF
  rw [List.all_eq_true]
  intro c hc
  rw [List.mem_filter] at hc
  obtain ⟨hc_mem, hc_w⟩ := hc
  have hw : clauseWidth c ≤ n - 1 := of_decide_eq_true hc_w
  unfold phpCNF at hc_mem
  rw [List.mem_append] at hc_mem
  rcases hc_mem with hpig | hhole
  · rw [pigeonClauses, List.mem_map] at hpig
    obtain ⟨i, _, rfl⟩ := hpig
    rw [pigeonClause_width] at hw
    omega
  · unfold holePairClauses at hhole
    rw [List.mem_flatMap] at hhole
    obtain ⟨i1, _, h1⟩ := hhole
    rw [List.mem_flatMap] at h1
    obtain ⟨i2, _, h2⟩ := h1
    by_cases hlt : i1 < i2
    · rw [ite_eq_left hlt, List.mem_map] at h2
      obtain ⟨j, _, rfl⟩ := h2
      simp [evalClause, evalLit]
    · rw [ite_eq_right hlt] at h2
      simp at h2

theorem php_width_lb_sweep_3_4_8_16 :
    ¬ WResProof (phpCNF 3) 2 [] ∧
    ¬ WResProof (phpCNF 4) 3 [] ∧
    ¬ WResProof (phpCNF 8) 7 [] ∧
    ¬ WResProof (phpCNF 16) 15 [] :=
  ⟨php_no_width_pred_refutation 3 (by decide),
   php_no_width_pred_refutation 4 (by decide),
   php_no_width_pred_refutation 8 (by decide),
   php_no_width_pred_refutation 16 (by decide)⟩

-- =====================================================================
-- 3. Parametric Height-`h` Pyramid CNF & Width-2 Impossibility (ALL `h ≥ 1`)
-- =====================================================================

def pebPyrLeaves (h : Nat) : List Clause :=
  (List.range (h + 1)).map (fun c => [(pyrEnc 0 c, true)])

def pebPyrInternals (h : Nat) : List Clause :=
  (List.range h).flatMap fun r0 =>
    (List.range (h - r0)).map fun c =>
      pebAxiom pyrPreds (pyrEnc (r0 + 1) c)

/-- Full parametric height-`h` pyramid pebbling contradiction CNF. -/
def pebPyrCNF (h : Nat) : List Clause :=
  pebPyrLeaves h ++ pebPyrInternals h ++ [[(pyrEnc h 0, false)]]

/-- **Parametric Pyramid Width-2 Impossibility:**
    For EVERY height `h ≥ 1`, `pebPyrCNF h` has NO width-`2` Resolution refutation. -/
theorem pebPyr_no_width2_refutation (h : Nat) (hh : 1 ≤ h) :
    ¬ WResProof (pebPyrCNF h) 2 [] := by
  let α : Assignment := fun v => !(v == pyrEnc h 0)
  apply no_wres_of_sat_filtered α
  unfold evalCNF
  rw [List.all_eq_true]
  intro c hc
  rw [List.mem_filter] at hc
  obtain ⟨hc_mem, hc_w⟩ := hc
  have hw : clauseWidth c ≤ 2 := of_decide_eq_true hc_w
  unfold pebPyrCNF at hc_mem
  simp only [List.mem_append, List.mem_singleton] at hc_mem
  rcases hc_mem with (hleaf | hint) | hapex
  · rw [pebPyrLeaves, List.mem_map] at hleaf
    obtain ⟨col, _, rfl⟩ := hleaf
    have hne : pyrEnc 0 col ≠ pyrEnc h 0 := by
      intro heq
      have := (pyrEnc_inj heq).1
      omega
    simp [evalClause, evalLit, α, hne]
  · rw [pebPyrInternals, List.mem_flatMap] at hint
    obtain ⟨r0, _, hr⟩ := hint
    rw [List.mem_map] at hr
    obtain ⟨col, _, rfl⟩ := hr
    rw [pebAxiom_width, pyrPreds_step] at hw
    simp at hw
  · subst hapex
    simp [evalClause, evalLit, α]

theorem pebPyr_width2_sweep_1_2_4_8_16 :
    ¬ WResProof (pebPyrCNF 1) 2 [] ∧
    ¬ WResProof (pebPyrCNF 2) 2 [] ∧
    ¬ WResProof (pebPyrCNF 4) 2 [] ∧
    ¬ WResProof (pebPyrCNF 8) 2 [] ∧
    ¬ WResProof (pebPyrCNF 16) 2 [] :=
  ⟨pebPyr_no_width2_refutation 1 (by decide),
   pebPyr_no_width2_refutation 2 (by decide),
   pebPyr_no_width2_refutation 4 (by decide),
   pebPyr_no_width2_refutation 8 (by decide),
   pebPyr_no_width2_refutation 16 (by decide)⟩

end Stage9PHPGeneralAndPebPyr
