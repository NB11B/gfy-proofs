import DTBRCore
import Stage8PyramidTightness
import Stage9ResolutionEntry
import Stage9PebblingWidthLB
import Stage9AtseriasDalmauPeb2
import Stage9PigeonholeCNF
import Stage9PHPGeneralAndPebPyr

/-!
# Stage9ExactWidthClosure

Decisive closure of **Stage 9** exact resolution width characterizations
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. **Exact resolution width of `phpCNF 2` ($\mathrm{PHP}_2^3$) = `2`:**
     - `php2_has_width2_refutation : WResProof (phpCNF 2) 2 []`
     - `php2_no_width1_refutation : ¬ WResProof (phpCNF 2) 1 []`
     - `php2_exact_width_2`: upper = lower = `2`, contrasting sharply with
       `php_no_width_pred_refutation 3` (`¬ WResProof (phpCNF 3) 2 []`).
  2. **Exact resolution width of `pebPyrCNF h` = `3` for ALL `h ≥ 1`:**
     - `pebPyr_derive_unit_w3`: derives `[(pyrEnc r c, true)]` at width `≤ 3`
       for every pyramid node `(r, c)` with `r ≤ h`, `c ≤ h - r`.
     - `pebPyr_has_width3_refutation`: `∀ h, WResProof (pebPyrCNF h) 3 []`.
     - **`pebPyr_exact_width_3`:** `∀ h, 1 ≤ h → WResProof (pebPyrCNF h) 3 [] ∧ ¬ WResProof (pebPyrCNF h) 2 []`.
  3. Verified concrete scale sweep across **`h ∈ {1, 2, 4, 8, 16}`**.
-/

namespace Stage9ExactWidthClosure

open Stage8PyramidTightness Stage9ResolutionEntry Stage9PebblingWidthLB
open Stage9AtseriasDalmauPeb2 Stage9PigeonholeCNF Stage9PHPGeneralAndPebPyr

-- =====================================================================
-- 1. Exact Resolution Width of `phpCNF 2` (PHP_2^3) = 2
-- =====================================================================

/-- Concrete **width-2** Resolution refutation of `phpCNF 2` (3 pigeons, 2 holes).
    Every intermediate clause has width `≤ 2`. -/
theorem php2_has_width2_refutation : WResProof (phpCNF 2) 2 [] := by
  have hp0 : WResProof (phpCNF 2) 2 [(0, true), (1, true)] :=
    WResProof.ax _ (by decide) (by decide)
  have hp1 : WResProof (phpCNF 2) 2 [(2, true), (3, true)] :=
    WResProof.ax _ (by decide) (by decide)
  have hp2 : WResProof (phpCNF 2) 2 [(4, true), (5, true)] :=
    WResProof.ax _ (by decide) (by decide)
  have h02 : WResProof (phpCNF 2) 2 [(0, false), (2, false)] :=
    WResProof.ax _ (by decide) (by decide)
  have h04 : WResProof (phpCNF 2) 2 [(0, false), (4, false)] :=
    WResProof.ax _ (by decide) (by decide)
  have h24 : WResProof (phpCNF 2) 2 [(2, false), (4, false)] :=
    WResProof.ax _ (by decide) (by decide)
  have h13 : WResProof (phpCNF 2) 2 [(1, false), (3, false)] :=
    WResProof.ax _ (by decide) (by decide)
  have h15 : WResProof (phpCNF 2) 2 [(1, false), (5, false)] :=
    WResProof.ax _ (by decide) (by decide)
  have h35 : WResProof (phpCNF 2) 2 [(3, false), (5, false)] :=
    WResProof.ax _ (by decide) (by decide)
  -- Derive ¬5 at width ≤ 2
  have c1 : WResProof (phpCNF 2) 2 [(1, true), (2, false)] := by
    have r := WResProof.res 0 [(0, true), (1, true)] [(0, false), (2, false)] (by decide) hp0 h02
    simpa [resolveOn] using r
  have c2 : WResProof (phpCNF 2) 2 [(3, true), (1, true)] := by
    have r := WResProof.res 2 [(2, true), (3, true)] [(1, true), (2, false)] (by decide) hp1 c1
    simpa [resolveOn] using r
  have c3 : WResProof (phpCNF 2) 2 [(3, true), (5, false)] := by
    have r := WResProof.res 1 [(3, true), (1, true)] [(1, false), (5, false)] (by decide) c2 h15
    simpa [resolveOn] using r
  have c4 : WResProof (phpCNF 2) 2 [(5, false), (5, false)] := by
    have r := WResProof.res 3 [(3, true), (5, false)] [(3, false), (5, false)] (by decide) c3 h35
    simpa [resolveOn] using r
  have hn5 : WResProof (phpCNF 2) 2 [(5, false)] :=
    WResProof.weak [(5, false), (5, false)] [(5, false)] (by intro l hl; simp at hl; simp [hl]) (by decide) c4
  -- Derive ¬4 at width ≤ 2
  have d1 : WResProof (phpCNF 2) 2 [(0, true), (3, false)] := by
    have r := WResProof.res 1 [(0, true), (1, true)] [(1, false), (3, false)] (by decide) hp0 h13
    simpa [resolveOn] using r
  have d2 : WResProof (phpCNF 2) 2 [(2, true), (0, true)] := by
    have r := WResProof.res 3 [(2, true), (3, true)] [(0, true), (3, false)] (by decide) hp1 d1
    simpa [resolveOn] using r
  have d3 : WResProof (phpCNF 2) 2 [(2, true), (4, false)] := by
    have r := WResProof.res 0 [(2, true), (0, true)] [(0, false), (4, false)] (by decide) d2 h04
    simpa [resolveOn] using r
  have d4 : WResProof (phpCNF 2) 2 [(4, false), (4, false)] := by
    have r := WResProof.res 2 [(2, true), (4, false)] [(2, false), (4, false)] (by decide) d3 h24
    simpa [resolveOn] using r
  have hn4 : WResProof (phpCNF 2) 2 [(4, false)] :=
    WResProof.weak [(4, false), (4, false)] [(4, false)] (by intro l hl; simp at hl; simp [hl]) (by decide) d4
  -- Resolve p2 = [4, 5] with ¬4 and ¬5 to derive □
  have h5 : WResProof (phpCNF 2) 2 [(5, true)] := by
    have r := WResProof.res 4 [(4, true), (5, true)] [(4, false)] (by decide) hp2 hn4
    simpa [resolveOn] using r
  have hempty : WResProof (phpCNF 2) 2 [] := by
    have r := WResProof.res 5 [(5, true)] [(5, false)] (by decide) h5 hn5
    simpa [resolveOn] using r
  exact hempty

/-- No width-`1` refutation of `phpCNF 2` exists (every clause has width `2`). -/
theorem php2_no_width1_refutation : ¬ WResProof (phpCNF 2) 1 [] := by
  apply no_wres_of_sat_filtered (fun _ => false)
  decide

/-- **Exact Width Transition Boundary:**
    `PHP_2^3` has exact resolution width `2`, while `PHP_3^4` has NO width-`2` refutation. -/
theorem php2_exact_width_2_and_php3_gt_2 :
    WResProof (phpCNF 2) 2 [] ∧
    ¬ WResProof (phpCNF 2) 1 [] ∧
    ¬ WResProof (phpCNF 3) 2 [] :=
  ⟨php2_has_width2_refutation, php2_no_width1_refutation, php_no_width_pred_refutation 3 (by decide)⟩

-- =====================================================================
-- 2. Parametric Width-3 Refutation of `pebPyrCNF h` (`∀ h ≥ 1`)
-- =====================================================================

private theorem resolveOn_pebPyr_step1 (r c : Nat) :
    resolveOn (pyrEnc r c)
      [(pyrEnc r c, true)]
      [(pyrEnc r c, false), (pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] =
    [(pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] := by
  have hne1 : pyrEnc r (c + 1) ≠ pyrEnc r c := fun h => by have := (pyrEnc_inj h).2; omega
  simp [resolveOn, hne1]

private theorem resolveOn_pebPyr_step2 (r c : Nat) :
    resolveOn (pyrEnc r (c + 1))
      [(pyrEnc r (c + 1), true)]
      [(pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] =
    [(pyrEnc (r + 1) c, true)] := by
  simp [resolveOn]

/-- Every node `(r, c)` of `pebPyrCNF h` is derivable as a unit clause in width **`≤ 3`**. -/
theorem pebPyr_derive_unit_w3 (h : Nat) :
    ∀ r c, r ≤ h → c ≤ h - r →
      WResProof (pebPyrCNF h) 3 [(pyrEnc r c, true)]
  | 0, c, _, hc => by
    have hmem : [(pyrEnc 0 c, true)] ∈ pebPyrCNF h := by
      unfold pebPyrCNF pebPyrLeaves
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨c, by omega, rfl⟩)
    exact WResProof.ax _ hmem (by simp [clauseWidth])
  | r + 1, c, hr, hc => by
    have hL := pebPyr_derive_unit_w3 h r c (by omega) (by omega)
    have hR := pebPyr_derive_unit_w3 h r (c + 1) (by omega) (by omega)
    have hax_mem : pebAxiom pyrPreds (pyrEnc (r + 1) c) ∈ pebPyrCNF h := by
      unfold pebPyrCNF pebPyrInternals
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨r, by omega, c, by omega, rfl⟩)
    have hax_eq : pebAxiom pyrPreds (pyrEnc (r + 1) c) =
        [(pyrEnc r c, false), (pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] := by
      unfold pebAxiom
      rw [pyrPreds_step]
      rfl
    have hax : WResProof (pebPyrCNF h) 3
        [(pyrEnc r c, false), (pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] := by
      rw [← hax_eq]
      exact WResProof.ax _ hax_mem (by rw [hax_eq]; simp [clauseWidth])
    have hstep1 : WResProof (pebPyrCNF h) 3
        [(pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)] := by
      have eq1 := resolveOn_pebPyr_step1 r c
      have hw1 : clauseWidth (resolveOn (pyrEnc r c) [(pyrEnc r c, true)]
          [(pyrEnc r c, false), (pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)]) ≤ 3 := by
        rw [eq1]; simp [clauseWidth]
      rw [← eq1]
      exact WResProof.res (pyrEnc r c) _ _ hw1 hL hax
    have hstep2 : WResProof (pebPyrCNF h) 3 [(pyrEnc (r + 1) c, true)] := by
      have eq2 := resolveOn_pebPyr_step2 r c
      have hw2 : clauseWidth (resolveOn (pyrEnc r (c + 1)) [(pyrEnc r (c + 1), true)]
          [(pyrEnc r (c + 1), false), (pyrEnc (r + 1) c, true)]) ≤ 3 := by
        rw [eq2]; simp [clauseWidth]
      rw [← eq2]
      exact WResProof.res (pyrEnc r (c + 1)) _ _ hw2 hR hstep1
    exact hstep2

/-- **Parametric Width-3 Refutation of `pebPyrCNF h` for ALL `h : Nat`.** -/
theorem pebPyr_has_width3_refutation (h : Nat) : WResProof (pebPyrCNF h) 3 [] := by
  have hapex := pebPyr_derive_unit_w3 h h 0 (Nat.le_refl h) (by omega)
  have hneg_mem : [(pyrEnc h 0, false)] ∈ pebPyrCNF h := by
    unfold pebPyrCNF
    simp
  have hneg : WResProof (pebPyrCNF h) 3 [(pyrEnc h 0, false)] :=
    WResProof.ax _ hneg_mem (by simp [clauseWidth])
  have eq_nil : resolveOn (pyrEnc h 0) [(pyrEnc h 0, true)] [(pyrEnc h 0, false)] = [] := by
    simp [resolveOn]
  have hw : clauseWidth (resolveOn (pyrEnc h 0) [(pyrEnc h 0, true)] [(pyrEnc h 0, false)]) ≤ 3 := by
    rw [eq_nil]; decide
  rw [← eq_nil]
  exact WResProof.res (pyrEnc h 0) _ _ hw hapex hneg

/-- **Exact Resolution Width = 3 for the Entire Infinite Pyramid Family (`∀ h ≥ 1`).** -/
theorem pebPyr_exact_width_3 (h : Nat) (hh : 1 ≤ h) :
    WResProof (pebPyrCNF h) 3 [] ∧ ¬ WResProof (pebPyrCNF h) 2 [] :=
  ⟨pebPyr_has_width3_refutation h, pebPyr_no_width2_refutation h hh⟩

theorem pebPyr_exact_width3_sweep_1_2_4_8_16 :
    (WResProof (pebPyrCNF 1) 3 [] ∧ ¬ WResProof (pebPyrCNF 1) 2 []) ∧
    (WResProof (pebPyrCNF 2) 3 [] ∧ ¬ WResProof (pebPyrCNF 2) 2 []) ∧
    (WResProof (pebPyrCNF 4) 3 [] ∧ ¬ WResProof (pebPyrCNF 4) 2 []) ∧
    (WResProof (pebPyrCNF 8) 3 [] ∧ ¬ WResProof (pebPyrCNF 8) 2 []) ∧
    (WResProof (pebPyrCNF 16) 3 [] ∧ ¬ WResProof (pebPyrCNF 16) 2 []) :=
  ⟨pebPyr_exact_width_3 1 (by decide),
   pebPyr_exact_width_3 2 (by decide),
   pebPyr_exact_width_3 4 (by decide),
   pebPyr_exact_width_3 8 (by decide),
   pebPyr_exact_width_3 16 (by decide)⟩

end Stage9ExactWidthClosure
