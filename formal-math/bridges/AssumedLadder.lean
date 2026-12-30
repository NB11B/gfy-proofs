import ForMathlib.Combinatorics.CreationAnnihilationOperators
import FanForestKnowsAt

/-!
# Occurrence identity and gln's fermion ladder operators

Paper: §01, §06, §10, §A.1, §A.5.
gln, imported: Fermion.ladderOperator, create, ladderOperator_anticomm in
ForMathlib/Combinatorics/CreationAnnihilationOperators.lean.

Modeling choices: a fixed window of N addresses is read as N fermion modes, occupied when
the address is terminal. The unsigned transition matrix of a move is ours.
-/

namespace AssumedLadder

open Function
open FanForestKnowsAt
open Fermion (ladderOperator sign ladderOperator_anticomm)

set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## 1. Shared: one occupant per slot -/

theorem sign_ne_zero (h : I → Bool) (μ : I) : sign h μ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => by split_ifs <;> simp

theorem sign_abs (h : I → Bool) (μ : I) : |sign h μ| = 1 := by
  unfold sign
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun _ _ => by split_ifs <;> simp

/-- A ladder step is allowed exactly when the slot is not already in the target state. -/
theorem ladder_support (μ : I) (b : Bool) (g h : I → Bool) :
    ladderOperator μ b g h ≠ 0 ↔ h μ ≠ b ∧ g = update h μ b := by
  simp [ladderOperator, sign_ne_zero]

theorem ladder_abs (μ : I) (b : Bool) (g h : I → Bool) :
    |ladderOperator μ b g h| = if h μ ≠ b ∧ g = update h μ b then 1 else 0 := by
  simp only [ladderOperator, Matrix.of_apply]
  split_ifs <;> simp [sign_abs]

/-- Occupancy of the first N addresses. -/
def occ (N : ℕ) (f : Forest) : Fin N → Bool := fun i => mem i.1 f.live

theorem occ_count {N : ℕ} {f : Forest} (h : WF f) (hN : f.next ≤ N) :
    (Finset.univ.filter fun i => occ N f i = true).card = count f := by
  rw [count, ← List.toFinset_card_of_nodup h.live_nodup]
  refine Finset.card_bij (fun i _ => (i.1 : Addr)) ?_ ?_ ?_
  · intro i hi; simpa [occ, mem] using hi
  · intro i _ j _ e; exact Fin.ext e
  · intro c hc
    have hc' := List.mem_toFinset.1 hc
    exact ⟨⟨c, lt_of_lt_of_le (h.live_lt c hc') hN⟩, by simpa [occ, mem] using hc', rfl⟩

/-- The occupancy change of D(v): empty v, fill the two fresh addresses. -/
def hop (v c d : I) (h : I → Bool) : I → Bool := update (update (update h v false) c true) d true

theorem occ_D {N : ℕ} {f : Forest} (h : WF f) {v c d : Fin N} (hc : c.1 = f.next) (hd : d.1 = f.next + 1) :
    occ N (splitAt f .D v.1) = hop v c d (occ N f) := by
  funext i
  have key : occ N (splitAt f .D v.1) i = true ↔ (i ≠ v ∧ i.1 ∈ f.live) ∨ i = c ∨ i = d := by
    simp only [occ, mem, decide_eq_true_eq, splitAt, List.mem_append, mem_fresh, arity,
      h.live_nodup.mem_erase_iff, ne_eq, Fin.ext_iff]
    rw [hc, hd]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro (h1 | h1) <;> omega
  rw [Bool.eq_iff_iff, key]
  unfold hop
  by_cases h1 : i = d
  · subst h1; simp
  rw [update_of_ne h1]
  by_cases h2 : i = c
  · subst h2; simp
  rw [update_of_ne h2]
  by_cases h3 : i = v
  · subst h3; simp [h1, h2]
  rw [update_of_ne h3]
  simp [occ, mem, h1, h2, h3]

/-- That change is carried by a product of three ladder operators. -/
theorem hop_ladder {v c d : I} (hvc : v ≠ c) (hvd : v ≠ d) (hcd : c ≠ d) {h : I → Bool}
    (hv : h v = true) (hc : h c = false) (hd : h d = false) :
    (ladderOperator d true * ladderOperator c true * ladderOperator v false) (hop v c d h) h ≠ 0 := by
  rw [Fermion.mul_ladderOperator_apply, Fermion.mul_ladderOperator_apply]
  have h1 : update h v false c = false := by rw [update_of_ne hvc.symm, hc]
  have h2 : update (update h v false) c true d = false := by
    rw [update_of_ne hcd.symm, update_of_ne hvd.symm, hd]
  simp [hv, h1, h2, ladderOperator, hop, sign_ne_zero]

/-- Both refuse to act twice on the same slot. -/
theorem refuse_twice (μ : I) (b : Bool) : ladderOperator μ b * ladderOperator μ b = 0 := by
  ext g h; simp [Fermion.ladderOperator_mul_same_apply]

theorem split_twice_refused {f : Forest} (h : WF f) (s t : ShortestRouteBridge.Split) {v : Addr}
    (hv : v ∈ f.live) : step (splitAt f s v) (.split t v) = none := by
  have : v ∉ (splitAt f s v).live :=
    (wf_splitAt h s hv).src_closed (v, fresh f.next (arity s)) (by simp [splitAt])
  simp [step, mem, this]

/-! ## 2. Separation: retired identities are never reused -/

/-- A fermion slot emptied after filling can be filled again. -/
theorem refill (μ : I) (h : I → Bool) (hh : h μ = true) :
    (ladderOperator μ true * ladderOperator μ false) h h = 1 := by
  simp [Fermion.ladderOperator_mul_same_apply, hh]

/-- An allocated address that is absent stays absent after every move. -/
theorem retired_step {f g : Forest} {m : Move} {c : Addr} (hc : c < f.next)
    (habs : c ∉ f.live) (hnf : ∀ r ∈ f.fans, r.1 ≠ c) (hs : step f m = some g) :
    c < g.next ∧ c ∉ g.live ∧ ∀ r ∈ g.fans, r.1 ≠ c := by
  refine ⟨lt_of_lt_of_le hc (next_le_step hs), ?_⟩
  rcases step_cases hs with ⟨s, v, -, hv, rfl⟩ | ⟨b, -, h1, h2, -⟩ | ⟨v, C, D, -, -, hr, rfl⟩
  · refine ⟨fun hm => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact habs (List.mem_of_mem_erase hm)
      · exact absurd (mem_fresh.1 hm).1 (not_le.2 hc)
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact fun e => habs (by simp only at e; exact e ▸ hv)
      · exact hnf r hr
  · rw [h1, h2]; exact ⟨habs, hnf⟩
  · refine ⟨fun hm => ?_, fun r hr => hnf r (mem_closeAt_fans.1 hr).1⟩
    rcases mem_closeAt_live.1 hm with rfl | hm
    · exact hnf _ (lookup_eq_some_mem hr) rfl
    · exact habs hm.1

theorem retired_forever {c : Addr} : ∀ (ms : List Move) (f : Forest), c < f.next →
    c ∉ f.live → (∀ r ∈ f.fans, r.1 ≠ c) → c ∉ (exec f ms).live
  | [], _, _, habs, _ => habs
  | m :: ms, f, hc, habs, hnf => by
    cases hs : step f m with
    | none => simpa [exec, hs] using retired_forever ms f hc habs hnf
    | some g =>
      obtain ⟨a, b, d⟩ := retired_step hc habs hnf hs
      simpa [exec, hs] using retired_forever ms g a b d

/-- After a Return, no later history brings a retired child back. -/
theorem child_retired {f : Forest} (h : WF f) {v : Addr} {C D : List Addr}
    (he : enabled f v C = true) (hr : receipt f v = some D) {c : Addr} (hc : c ∈ D)
    (ms : List Move) : c ∉ (exec (closeAt f v D) ms).live := by
  obtain ⟨D', hr', -, ht, -⟩ := enabled_iff.1 he
  rw [hr] at hr'; cases hr'
  have hmem := lookup_eq_some_mem hr
  refine retired_forever ms _ (h.child_gt _ hmem c hc).2 ?_ ?_
  · exact (closeAt_spec v D).2.1 c hc (ne_of_gt (h.child_gt _ hmem c hc).1)
  · intro r hr2 e
    exact h.src_closed r (mem_closeAt_fans.1 hr2).1 (e ▸ ht c hc)

/-! ## 3. Separation: signs -/

/-- Two creations in distinct slots anticommute. -/
theorem create_swap {μ ν : I} (hne : μ ≠ ν) :
    ladderOperator μ true * ladderOperator ν true = -(ladderOperator ν true * ladderOperator μ true) := by
  have := ladderOperator_anticomm μ ν true true
  simp only [hne, false_and, ite_false] at this
  exact eq_neg_of_add_eq_zero_left this

/-- The unsigned transition matrix of a partial map. -/
def trans {X : Type} [DecidableEq X] (F : X → Option X) : Matrix X X ℤ :=
  Matrix.of fun g h => if F h = some g then 1 else 0

theorem trans_nonneg {X : Type} [DecidableEq X] (F : X → Option X) (g h : X) : 0 ≤ trans F g h := by
  simp only [trans, Matrix.of_apply]; split_ifs <;> simp

/-- No unsigned transition matrix equals a ladder operator that has a negative entry. -/
theorem ladder_negative : ∃ g h : Fin 2 → Bool, ladderOperator (0 : Fin 2) true g h < 0 ∨
    ladderOperator (1 : Fin 2) true g h < 0 := by
  have key : ∀ μ ν : Fin 2, Fintype.equivFin (Fin 2) ν < Fintype.equivFin (Fin 2) μ →
      ladderOperator μ true (update (fun i => decide (i = ν)) μ true) (fun i => decide (i = ν)) < 0 := by
    intro μ ν hlt
    have hne : μ ≠ ν := fun e => by subst e; exact lt_irrefl _ hlt
    have hs : sign (fun i : Fin 2 => decide (i = ν)) μ = -1 := by
      unfold sign
      rw [Finset.prod_eq_single ν]
      · simp
      · intro i _ hi; simp [hi]
      · intro hn; exact absurd (by simpa using hlt) hn
    simp [ladderOperator, hne, hs]
  rcases lt_or_gt_of_ne ((Fintype.equivFin (Fin 2)).injective.ne (show (0 : Fin 2) ≠ 1 by decide)) with h | h
  · exact ⟨_, _, Or.inr (key 1 0 h)⟩
  · exact ⟨_, _, Or.inl (key 0 1 h)⟩

theorem not_trans (F : (Fin 2 → Bool) → Option (Fin 2 → Bool)) :
    trans F ≠ ladderOperator 0 true ∨ trans F ≠ ladderOperator 1 true := by
  obtain ⟨g, h, hlt⟩ := ladder_negative
  rcases hlt with hlt | hlt
  · exact Or.inl fun e => by have := trans_nonneg F g h; rw [e] at this; omega
  · exact Or.inr fun e => by have := trans_nonneg F g h; rw [e] at this; omega

/-- Independent returns commute (§10), with no sign attached. -/
theorem returns_no_order :
    legal prod23 [R_ 1 [3, 4, 5], R_ 2 [6, 7, 8]] = true ∧
    SameState (exec prod23 [R_ 1 [3, 4, 5], R_ 2 [6, 7, 8]]) (exec prod23 [R_ 2 [6, 7, 8], R_ 1 [3, 4, 5]]) :=
  have := returns_commute (f := prod23) (v := 1) (u := 2) (C := [3, 4, 5]) (C' := [6, 7, 8])
    (wf_exec (wf_seeds 1) _) (by decide) (by decide) (by decide)
  ⟨this.1, this.2.2⟩

/-! ## 4. Separation: occupancy forgets receipts and bonds -/

def sameOccA : Forest := exec (seeds 2) [D_ 0, D_ 1]
def sameOccB : Forest := exec (seeds 2) [D_ 1, D_ 0]

/-- Same occupied slots, different parents. -/
theorem occ_forgets_receipts :
    occ 6 sameOccA = occ 6 sameOccB ∧ receipt sameOccA 0 ≠ receipt sameOccB 0 := by decide

theorem occ_forgets_bonds :
    occ 9 held1 = occ 9 released ∧ enabled held1 0 [3, 4] ≠ enabled released 0 [3, 4] := by decide

/-- A fixed set of modes is exhausted by repeated D/R cycles, which the model allows forever. -/
def cycles : ℕ → Forest → Forest
  | 0, f => f
  | k + 1, f => cycles k (closeAt (splitAt f .D 0) 0 (fresh f.next 2))

theorem cycles_next : ∀ (k : ℕ) (f : Forest), (cycles k f).next = f.next + 2 * k
  | 0, f => rfl
  | k + 1, f => by
    rw [cycles, cycles_next k]
    simp only [closeAt, splitAt, arity]; ring

theorem window_exhausted (N : ℕ) : N < (cycles N (seeds 1)).next := by
  rw [cycles_next]; simp only [seeds]; dsimp only [Addr]; omega

end AssumedLadder

#print axioms AssumedLadder.sign_ne_zero
#print axioms AssumedLadder.sign_abs
#print axioms AssumedLadder.ladder_support
#print axioms AssumedLadder.ladder_abs
#print axioms AssumedLadder.occ_count
#print axioms AssumedLadder.occ_D
#print axioms AssumedLadder.hop_ladder
#print axioms AssumedLadder.refuse_twice
#print axioms AssumedLadder.split_twice_refused
#print axioms AssumedLadder.refill
#print axioms AssumedLadder.retired_step
#print axioms AssumedLadder.retired_forever
#print axioms AssumedLadder.child_retired
#print axioms AssumedLadder.create_swap
#print axioms AssumedLadder.trans_nonneg
#print axioms AssumedLadder.ladder_negative
#print axioms AssumedLadder.not_trans
#print axioms AssumedLadder.returns_no_order
#print axioms AssumedLadder.occ_forgets_receipts
#print axioms AssumedLadder.occ_forgets_bonds
#print axioms AssumedLadder.cycles_next
#print axioms AssumedLadder.window_exhausted
