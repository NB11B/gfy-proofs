import ComparatorModel
import FanForestKnowsAt

/-!
# Reverse-engineering the two-rail comparator

Which layout details of the comparator in N. J. Bocker, "An Ontology of Math from First
Principles" (rev. 04, §10) are forced by the paper's own claims? The ledger [5] that
specifies the layout is not available.

The file reuses the cell networks (Net) of ComparatorModel.lean, whose runs go through the
live graph's Return step of FanForestKnowsAt.lean.

1. Every valid network has one final set of closed cells, whatever the order.
2. A rail with an arbitrary pairing, and the exact condition under which it is correct.
3. A concrete parametric family of two-rail layouts.
4. Whether the exits belong to the run.
5. Token shape and hold endpoints.
6. Refuted alternatives.
7. Raw and reduced fractions, the starting degree, the 49 pairs, and §A.3.
-/

namespace ComparatorReverse

open FanForestKnowsAt ComparatorModel ComparatorModel.Net

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-! ## 1. The closure of any network -/

/-- Cell j can eventually be closed: it is in the run and every hold on it is owned by a
cell that can itself be closed. -/
inductive Closes (N : Net) : ℕ → Prop
  | intro {j : ℕ} (hK : j < N.K) (hx : j ∉ N.exits)
      (hs : ∀ h ∈ N.holds, h.2 = j → h.1.isSome)
      (hh : ∀ h ∈ N.holds, h.2 = j → Closes N (h.1.getD 0)) : Closes N j

/-- No hold on j survives once the cells in done are closed. -/
def Free (N : Net) (done : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ h ∈ N.holds, h.2 = j → ∃ o, h.1 = some o ∧ done o

theorem free_iff_survives {N : Net} {done : ℕ → Prop} {j : ℕ} :
    Free N done j ↔ ∀ h ∈ N.holds, h.2 = j → ¬ Survives done h := by
  constructor
  · intro hf h hh ht hs
    obtain ⟨o, ho, hd⟩ := hf h hh ht
    exact hs o ho hd
  · intro hf h hh ht
    have := hf h hh ht
    rcases h with ⟨_ | o, t⟩
    · exact absurd (fun o ho => by cases ho) this
    · exact ⟨o, rfl, by by_contra hn; exact this fun o' ho' => by cases ho'; exact hn⟩

theorem closes_iff {N : Net} {j : ℕ} :
    Closes N j ↔ j < N.K ∧ j ∉ N.exits ∧ Free N (Closes N) j :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, fun h hm ht => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (c h hm ht)
      exact ⟨o, ho, by simpa [ho] using d h hm ht⟩⟩,
   fun ⟨a, b, c⟩ => ⟨a, b, fun h hm ht => by obtain ⟨o, ho, -⟩ := c h hm ht; simp [ho],
      fun h hm ht => by obtain ⟨o, ho, hc⟩ := c h hm ht; simpa [ho] using hc⟩⟩

/-- Every cell closed along any run belongs to the closure. -/
theorem reach_sub_closes {N : Net} (hv : N.Valid) {g : Forest} (hs : N.Reach N.load g) :
    ∃ d, N.Rep d g ∧ ∀ i, d i → Closes N i := by
  induction hs with
  | refl => exact ⟨_, (load_spec hv).1, fun _ h => h.elim⟩
  | tail _ hst ih =>
    obtain ⟨d, hr, hsub⟩ := ih
    obtain ⟨j, hj, hx, hstep⟩ := hst
    rcases step_cases hstep with ⟨_, _, e, -⟩ | ⟨_, e, -⟩ | ⟨v, C, D, e, he, hD, rfl⟩
    · cases e
    · cases e
    · cases e
      obtain ⟨-, hd, hb⟩ := (hr.isOpen_iff hv j).1 he
      rw [hr.receipt_eq hj hd] at hD
      cases hD
      have hc : Closes N j := closes_iff.2 ⟨hj, hx, fun h hh ht => by
        obtain ⟨o, ho, hdo⟩ := free_iff_survives.2 hb h hh ht
        exact ⟨o, ho, hsub o hdo⟩⟩
      exact ⟨_, hr.close hj hd, fun i h => h.elim (fun e => e ▸ hc) (hsub i)⟩

/-- A maximal run of any valid network closes exactly the closure. -/
theorem final_rep {N : Net} (hv : N.Valid) {g : Forest} (hs : N.Reach N.load g)
    (hq : N.Quiescent g) : N.Rep (Closes N) g := by
  obtain ⟨d, hr, hsub⟩ := reach_sub_closes hv hs
  refine hr.congr fun i => ⟨hsub i, fun hc => ?_⟩
  induction hc with
  | @intro j hj hx hsm hh ih =>
    by_contra hd
    have ho : N.isOpen g j = true := (hr.isOpen_iff hv j).2 ⟨hj, hd, free_iff_survives.1
      fun h hm ht => by
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hsm h hm ht)
        exact ⟨o, ho, by simpa [ho] using ih h hm ht⟩⟩
    rw [hq j hj hx] at ho; cases ho

/-- Any two maximal runs of any valid network end in the same state. -/
theorem final_confluent {N : Net} (hv : N.Valid) {g g' : Forest}
    (hs : N.Reach N.load g) (hq : N.Quiescent g) (hs' : N.Reach N.load g') (hq' : N.Quiescent g') :
    SameState g g' := by
  have r1 := final_rep hv hs hq; have r2 := final_rep hv hs' hq'
  have F : ∀ {x y : Forest}, N.Rep (Closes N) x → N.Rep (Closes N) y →
      ∀ v D, receipt x v = some D → ∃ E, receipt y v = some E ∧ ∀ c, c ∈ D ↔ c ∈ E :=
    fun rx ry v D hD => ⟨D, (receipt_iff_mem ry.one).2 ((ry.fans _).2 ((rx.fans _).1
      (lookup_eq_some_mem hD))), fun _ => Iff.rfl⟩
  exact ⟨fun c => (r1.live c).trans (r2.live c).symm, F r1 r2,
    fun v E hE => (F r2 r1 v E hE).imp fun _ ⟨x, y⟩ => ⟨x, fun c => (y c).symm⟩,
    fun b hb => ⟨b, (r2.bonds b).2 ((r1.bonds b).1 hb), rfl, fun _ => Iff.rfl⟩,
    fun b hb => ⟨b, (r1.bonds b).2 ((r2.bonds b).1 hb), rfl, fun _ => Iff.rfl⟩⟩

/-- After any maximal run, a cell kept out of the run is enabled iff it is free. -/
theorem final_open {N : Net} (hv : N.Valid) {g : Forest} (hs : N.Reach N.load g)
    (hq : N.Quiescent g) {j : ℕ} (hj : j < N.K) (hx : j ∈ N.exits) :
    N.isOpen g j = true ↔ Free N (Closes N) j := by
  rw [(final_rep hv hs hq).isOpen_iff hv, free_iff_survives]
  exact ⟨fun h => h.2.2, fun h => ⟨hj, fun hc => (closes_iff.1 hc).2.1 hx, h⟩⟩

/-- An unowned hold keeps its cell from ever closing. -/
theorem not_closes_of_unowned {N : Net} {j : ℕ} (h : (none, j) ∈ N.holds) : ¬ Closes N j := by
  intro hc
  obtain ⟨o, ho, -⟩ := (closes_iff.1 hc).2.2 _ h rfl
  cases ho

theorem closes_of_unheld {N : Net} {j : ℕ} (hj : j < N.K) (hx : j ∉ N.exits)
    (h : ∀ h ∈ N.holds, h.2 ≠ j) : Closes N j :=
  closes_iff.2 ⟨hj, hx, fun h' hm ht => absurd ht (h h' hm)⟩

theorem closes_mono {N M : Net} (hK : N.K ≤ M.K) (hx : ∀ j, j ∈ M.exits → j ∈ N.exits)
    (hh : ∀ h ∈ M.holds, h ∈ N.holds) {j : ℕ} (hc : Closes N j) : Closes M j := by
  induction hc with
  | intro hj hxj hsm _ ih => exact ⟨by omega, fun h => hxj (hx _ h), fun h hm => hsm h (hh h hm), fun h hm => ih h (hh h hm)⟩

/-! ## 2. Rails with an arbitrary pairing -/

/-- A rail: an exit cell, L left cells, R right cells, and a pairing that gives each left
index the index of its right mate, if any. -/
structure Wiring where
  exit : ℕ
  L : ℕ
  R : ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  mate : ℕ → Option ℕ

namespace Wiring
variable (w : Wiring)

/-- The owner of the hold on left token i. -/
def holder (i : ℕ) : Option ℕ := (w.mate i).map w.right

/-- Some left token has no mate. -/
def Surplus : Prop := ∃ i < w.L, w.mate i = none

end Wiring

/-- The wiring w is realized in N. The exit is held by every left token. It may carry
further holds only if those either always release (extra holds owned by free right tokens)
or are unowned while some left token is unmatched. -/
structure Wired (N : Net) (w : Wiring) : Prop where
  exit_lt : w.exit < N.K
  mate_lt : ∀ i < w.L, ∀ k, w.mate i = some k → k < w.R
  left_cell : ∀ i < w.L, w.left i < N.K ∧ w.left i ∉ N.exits
  right_cell : ∀ i < w.L, ∀ k, w.mate i = some k → w.right k < N.K ∧ w.right k ∉ N.exits
  right_free : ∀ i < w.L, ∀ k, w.mate i = some k → ∀ h ∈ N.holds, h.2 ≠ w.right k
  left_hold : ∀ i < w.L, (w.holder i, w.left i) ∈ N.holds
  left_only : ∀ i < w.L, ∀ h ∈ N.holds, h.2 = w.left i → h.1 = w.holder i
  exit_hold : ∀ i < w.L, (some (w.left i), w.exit) ∈ N.holds
  exit_only : ∀ h ∈ N.holds, h.2 = w.exit →
    (∃ i < w.L, h.1 = some (w.left i)) ∨ (h.1 = none ∧ w.Surplus) ∨
      ∃ o, h.1 = some o ∧ o < N.K ∧ o ∉ N.exits ∧ ∀ h' ∈ N.holds, h'.2 ≠ o

namespace Wired
variable {N : Net} {w : Wiring}

theorem mate_closes (hw : Wired N w) {i k : ℕ} (hi : i < w.L) (hk : w.mate i = some k) :
    Closes N (w.right k) :=
  closes_of_unheld (hw.right_cell i hi k hk).1 (hw.right_cell i hi k hk).2 (hw.right_free i hi k hk)

/-- A left token closes iff it has a mate. -/
theorem left_closes (hw : Wired N w) {i : ℕ} (hi : i < w.L) :
    Closes N (w.left i) ↔ (w.mate i).isSome := by
  constructor
  · intro hc
    obtain ⟨o, ho, -⟩ := (closes_iff.1 hc).2.2 _ (hw.left_hold i hi) rfl
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 (show (w.mate i).map w.right = some o from ho)
    simp [hk]
  · intro hm
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hm
    refine closes_iff.2 ⟨(hw.left_cell i hi).1, (hw.left_cell i hi).2, fun h hh ht => ⟨w.right k, ?_, hw.mate_closes hi hk⟩⟩
    rw [hw.left_only i hi h hh ht]; simp [Wiring.holder, hk]

/-- The exit is released iff every left token has a mate. -/
theorem exit_free (hw : Wired N w) :
    Free N (Closes N) w.exit ↔ ∀ i < w.L, (w.mate i).isSome := by
  constructor
  · intro hf i hi
    obtain ⟨o, ho, hc⟩ := hf _ (hw.exit_hold i hi) rfl
    cases ho
    exact (hw.left_closes hi).1 hc
  · intro hall h hh ht
    rcases hw.exit_only h hh ht with ⟨i, hi, e⟩ | ⟨-, i, hi, hn⟩ | ⟨o, e, a, b, c⟩
    · exact ⟨_, e, (hw.left_closes hi).2 (hall i hi)⟩
    · have := hall i hi; simp [hn] at this
    · exact ⟨o, e, closes_of_unheld a b c⟩

/-- "Each matched right return releases a left return": from the loaded network, closing
the mate alone frees its left token. -/
theorem release (hw : Wired N w) (hv : N.Valid) {i k : ℕ} (hi : i < w.L) (hk : w.mate i = some k)
    (hne : w.left i ≠ w.right k) :
    N.isOpen N.load (w.left i) = false ∧
    N.isOpen (closeAt N.load (w.right k) (N.coh (w.right k))) (w.left i) = true := by
  have hr := (load_spec hv).1
  refine ⟨Bool.eq_false_iff.2 fun ho => ?_, ?_⟩
  · obtain ⟨o, -, hd⟩ := free_iff_survives.2 ((hr.isOpen_iff hv _).1 ho).2.2 _ (hw.left_hold i hi) rfl
    exact hd
  · refine ((hr.close (hw.right_cell i hi k hk).1 id).isOpen_iff hv _).2
      ⟨(hw.left_cell i hi).1, fun h => h.elim hne id, free_iff_survives.1 fun h hh ht => ?_⟩
    exact ⟨w.right k, by rw [hw.left_only i hi h hh ht]; simp [Wiring.holder, hk], Or.inl rfl⟩

end Wired

/-! ### Which pairings are correct -/

/-- A pairing of L left and R right tokens. -/
abbrev Pairing := ℕ → Option ℕ

def InRange (R L : ℕ) (m : Pairing) : Prop := ∀ i < L, ∀ k, m i = some k → k < R
def OneToOne (L : ℕ) (m : Pairing) : Prop := ∀ i < L, ∀ i' < L, ∀ k, m i = some k → m i' = some k → i = i'
def Covers (L : ℕ) (m : Pairing) : Prop := ∀ i < L, (m i).isSome

/-- A one-to-one pairing cannot cover more left tokens than there are right tokens. -/
theorem le_of_covers {L R : ℕ} {m : Pairing} (hr : InRange R L m) (h1 : OneToOne L m)
    (hc : Covers L m) : L ≤ R := by
  have := Finset.card_le_card_of_injOn (s := Finset.range L) (t := Finset.range R)
    (fun i => (m i).getD 0)
    (fun i hi => by
      have hi := Finset.mem_range.1 hi
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hc i hi)
      simpa [hk] using hr i hi k hk)
    (fun i hi i' hi' e => by
      have hi := Finset.mem_range.1 hi; have hi' := Finset.mem_range.1 hi'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hc i hi)
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hc i' hi')
      simp [hk, hk'] at e; subst e
      exact h1 i hi i' hi' k hk hk')
  simpa using this

/-- Exact condition: a one-to-one pairing gives the right answer iff it covers every left
token whenever there are enough right tokens. -/
theorem pairing_correct_iff {L R : ℕ} {m : Pairing} (hr : InRange R L m) (h1 : OneToOne L m) :
    (Covers L m ↔ L ≤ R) ↔ (L ≤ R → Covers L m) :=
  ⟨fun h => h.2, fun h => ⟨le_of_covers hr h1, h⟩⟩

/-- A maximal one-to-one matching: every token on the shorter side is paired. -/
def MaximalMatch (L R : ℕ) (m : Pairing) : Prop :=
  InRange R L m ∧ OneToOne L m ∧ (Covers L m ∨ ∀ k < R, ∃ i < L, m i = some k)

theorem maximalMatch_correct {L R : ℕ} {m : Pairing} (hm : MaximalMatch L R m) :
    Covers L m ↔ L ≤ R := by
  obtain ⟨hr, h1, hmax⟩ := hm
  refine (pairing_correct_iff hr h1).2 fun hle => ?_
  rcases hmax with hc | hall
  · exact hc
  · -- every right token is used, so at least R ≥ L left tokens are paired
    classical
    let S := (Finset.range L).filter fun i => (m i).isSome
    have hcard : R ≤ S.card := by
      have : Finset.range R ⊆ S.image fun i => (m i).getD 0 := by
        intro k hk
        obtain ⟨i, hi, e⟩ := hall k (Finset.mem_range.1 hk)
        exact Finset.mem_image.2 ⟨i, by simp [S, hi, e], by simp [e]⟩
      simpa using (Finset.card_le_card this).trans Finset.card_image_le
    have hS : S = Finset.range L :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp; omega)
    intro i hi
    have : i ∈ S := by rw [hS]; simpa using hi
    simpa [S] using (Finset.mem_filter.1 this).2

/-- Maximality is not needed: when left tokens outnumber right ones, pairing none of them
still gives the right answer. -/
theorem nonmaximal_can_be_correct :
    ¬ MaximalMatch 2 1 (fun _ => none) ∧ (Covers 2 (fun _ => none) ↔ 2 ≤ 1) := by
  refine ⟨?_, ⟨fun h => by simpa using h 0 (by omega), fun h => by omega⟩⟩
  rintro ⟨-, -, h | h⟩
  · simpa using h 0 (by omega)
  · obtain ⟨i, -, e⟩ := h 0 (by omega); cases e

/-- The zipper of ComparatorModel. -/
def zipper (R : ℕ) : Pairing := fun i => if i < R then some i else none
/-- Reversed: left i meets right R-1-i. -/
def reversed (R : ℕ) : Pairing := fun i => if i < R then some (R - 1 - i) else none
/-- Aligned at the far end on both sides. -/
def fromEnd (L R : ℕ) : Pairing := fun i => if L - 1 - i < R then some (R - 1 - (L - 1 - i)) else none

theorem zipper_maximal (L R : ℕ) : MaximalMatch L R (zipper R) := by
  refine ⟨fun i _ k e => ?_, fun i _ i' _ k e e' => ?_, ?_⟩
  · unfold zipper at e; split_ifs at e; cases e; omega
  · unfold zipper at e e'; split_ifs at e e'; cases e; cases e'; rfl
  · by_cases h : L ≤ R
    · exact Or.inl fun i hi => by simp [zipper, show i < R by omega]
    · exact Or.inr fun k hk => ⟨k, by omega, by simp [zipper, hk]⟩

theorem reversed_maximal (L R : ℕ) : MaximalMatch L R (reversed R) := by
  refine ⟨fun i _ k e => ?_, fun i _ i' _ k e e' => ?_, ?_⟩
  · unfold reversed at e; split_ifs at e; cases e; omega
  · unfold reversed at e e'; split_ifs at e e'; simp only [Option.some.injEq] at e e'; omega
  · by_cases h : L ≤ R
    · exact Or.inl fun i hi => by simp [reversed, show i < R by omega]
    · exact Or.inr fun k hk => ⟨R - 1 - k, by omega, by simp [reversed, show R - 1 - k < R by omega]; omega⟩

theorem fromEnd_maximal (L R : ℕ) : MaximalMatch L R (fromEnd L R) := by
  refine ⟨fun i _ k e => ?_, fun i _ i' _ k e e' => ?_, ?_⟩
  · unfold fromEnd at e; split_ifs at e; cases e; omega
  · unfold fromEnd at e e'; split_ifs at e e'; simp only [Option.some.injEq] at e e'; omega
  · by_cases h : L ≤ R
    · exact Or.inl fun i hi => by simp [fromEnd, show L - 1 - i < R by omega]
    · exact Or.inr fun k hk => ⟨L - 1 - (R - 1 - k), by omega, by
        simp [fromEnd, show L - 1 - (L - 1 - (R - 1 - k)) < R by omega]; omega⟩

/-- Any relabelling of either side of a maximal matching is again maximal. -/
theorem relabel_maximal {L R : ℕ} {m : Pairing} (hm : MaximalMatch L R m) (σ τ ρ : ℕ → ℕ)
    (hσ : ∀ i < L, σ i < L) (hσ' : ∀ i < L, ∃ i' < L, σ i' = i)
    (hτ : ∀ k < R, τ k < R) (hρ : ∀ k < R, ρ k < R ∧ τ (ρ k) = k)
    (hτi : ∀ k < R, ∀ k' < R, τ k = τ k' → k = k') :
    MaximalMatch L R (fun i => (m (σ i)).map τ) := by
  obtain ⟨hr, h1, hmax⟩ := hm
  refine ⟨fun i hi k e => ?_, fun i hi i' hi' k e e' => ?_, ?_⟩
  · obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact hτ _ (hr _ (hσ i hi) _ hk0)
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 e'
    have := hτi b (hr _ (hσ i' hi') _ hb) a (hr _ (hσ i hi) _ ha) eb
    subst this
    have es := h1 _ (hσ i hi) _ (hσ i' hi') _ ha hb
    -- surjectivity of σ on a finite set gives injectivity
    have hinj : Set.InjOn σ (Finset.range L) := by
      apply Finset.injOn_of_surjOn_of_card_le σ (t := Finset.range L)
      · intro x hx; simpa using hσ x (by simpa using hx)
      · intro x hx; obtain ⟨y, hy, e⟩ := hσ' x (by simpa using hx); exact ⟨y, by simpa using hy, e⟩
      · exact le_rfl
    exact hinj (by simpa using hi) (by simpa using hi') es
  · rcases hmax with hc | hall
    · exact Or.inl fun i hi => by simpa using hc _ (hσ i hi)
    · refine Or.inr fun k hk => ?_
      obtain ⟨i, hi, e⟩ := hall _ (hρ k hk).1
      obtain ⟨i', hi', rfl⟩ := hσ' i hi
      exact ⟨i', hi', by simp [e, (hρ k hk).2]⟩

/-! ## 3. A concrete parametric family -/

/-- The open choices that the cell networks can express directly. -/
structure Choice where
  /-- The pairing rule, given the numbers of left and right tokens. -/
  rule : ℕ → ℕ → Pairing
  /-- Also attach an unowned hold to the exit for each unmatched left token. -/
  both : Bool
  /-- Pin unmatched right tokens with an unowned hold instead of leaving them free. -/
  pinSpare : Bool
  /-- Let the maximal run close the exits as well. -/
  inline : Bool

/-- A pairing rule is admissible when it is one-to-one, in range, and covers every left
token whenever there are enough right tokens. -/
def Admissible (rule : ℕ → ℕ → Pairing) : Prop :=
  ∀ L R, InRange R L (rule L R) ∧ OneToOne L (rule L R) ∧ (L ≤ R → Covers L (rule L R))

theorem admissible_of_maximal {rule : ℕ → ℕ → Pairing} (h : ∀ L R, MaximalMatch L R (rule L R)) :
    Admissible rule := fun L R => ⟨(h L R).1, (h L R).2.1, (maximalMatch_correct (h L R)).2⟩

/-- Place a wiring at the addresses of a rail of ComparatorModel. -/
def wire (rule : ℕ → ℕ → Pairing) (r : Rail) : Wiring := ⟨r.exit, r.L, r.R, r.left, r.right, rule r.L r.R⟩

/-- Right token k has a mate. -/
def used (w : Wiring) (k : ℕ) : Bool := (List.range w.L).any fun i => w.mate i == some k

theorem used_iff (w : Wiring) (k : ℕ) : used w k = true ↔ ∃ i < w.L, w.mate i = some k := by
  simp [used]

/-- The holds of one rail under a choice. -/
def genHolds (c : Choice) (w : Wiring) : List (Option ℕ × ℕ) :=
  (List.range w.L).flatMap (fun i =>
    [(some (w.left i), w.exit), (w.holder i, w.left i)] ++
      if c.both && (w.mate i).isNone then [(none, w.exit)] else []) ++
  (List.range w.R).flatMap fun k => if c.pinSpare && !used w k then [(none, w.right k)] else []

theorem mem_genHolds {c : Choice} {w : Wiring} {h : Option ℕ × ℕ} : h ∈ genHolds c w ↔
    (∃ i < w.L, h = (some (w.left i), w.exit) ∨ h = (w.holder i, w.left i) ∨
      (c.both = true ∧ w.mate i = none ∧ h = (none, w.exit))) ∨
    ∃ k < w.R, c.pinSpare = true ∧ used w k = false ∧ h = (none, w.right k) := by
  simp only [genHolds, List.mem_append, List.mem_flatMap, List.mem_range]
  apply or_congr
  · apply exists_congr; intro i; apply and_congr_right; intro _
    split_ifs with hb
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb; simp [hb, or_assoc]
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, not_and] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h | ⟨h1, h2, -⟩)
        · simp [h]
        · simp [h]
        · exact absurd h2 (hb h1)
  · apply exists_congr; intro k; apply and_congr_right; intro _
    split_ifs with hb <;> simp_all

def genA (c : Choice) (P Q : ℕ) : Wiring := wire c.rule (railA P Q)
def genB (c : Choice) (P Q : ℕ) : Wiring := wire c.rule (railB P Q)

/-- The two-rail comparator generated by a choice. -/
def gen (c : Choice) (P Q : ℕ) : Net :=
  ⟨(circuit P Q).K, genHolds c (genA c P Q) ++ genHolds c (genB c P Q),
    if c.inline then [] else [0, 1 + P + Q]⟩

/-- The current model is one member of the family. -/
def current : Choice := ⟨fun _ R => zipper R, false, false, false⟩

theorem genHolds_current (r : Rail) : genHolds current (wire current.rule r) = r.holds := by
  have : (wire current.rule r).holder = r.holder := by
    funext i; simp only [Wiring.holder, wire, current, zipper, Rail.holder]; split_ifs <;> rfl
  unfold genHolds Rail.holds
  rw [this]
  simp [wire, current]

theorem gen_current (P Q : ℕ) : gen current P Q = circuit P Q := by
  simp only [gen, genA, genB, genHolds_current]; rfl

/-- Range facts for the holds of a rail placed as in ComparatorModel. -/
theorem genHolds_range {c : Choice} (hc : Admissible c.rule) {r : Rail}
    (hord : r.base + 1 + r.L ≤ r.rb) {h : Option ℕ × ℕ} (hh : h ∈ genHolds c (wire c.rule r)) :
    r.base ≤ h.2 ∧ h.2 < r.rb + r.R ∧
      ∀ o, h.1 = some o → r.base < o ∧ o < r.rb + r.R ∧ o ≠ h.2 := by
  rcases mem_genHolds.1 hh with ⟨i, hi, rfl | rfl | ⟨-, -, rfl⟩⟩ | ⟨k, hk, -, -, rfl⟩
  · simp only [wire, Rail.exit, Rail.left, Option.some.injEq] at *
    exact ⟨by omega, by omega, fun o ho => by omega⟩
  · cases hm : c.rule r.L r.R i with
    | none =>
      simp only [Wiring.holder, wire, hm, Rail.left, Option.map_none] at *
      exact ⟨by omega, by omega, fun o ho => by cases ho⟩
    | some k =>
      have := (hc r.L r.R).1 i hi k hm
      simp only [Wiring.holder, wire, hm, Rail.left, Rail.right, Option.map_some, Option.some.injEq] at *
      exact ⟨by omega, by omega, fun o ho => by omega⟩
  · simp only [wire, Rail.exit]; exact ⟨by omega, by omega, fun o ho => by cases ho⟩
  · simp only [wire, Rail.right] at *; exact ⟨by omega, by omega, fun o ho => by cases ho⟩

theorem gen_valid {c : Choice} (hc : Admissible c.rule) (P Q : ℕ) : (gen c P Q).Valid := by
  intro h hh
  rcases List.mem_append.1 hh with hh | hh <;>
  · obtain ⟨a, b, d⟩ := genHolds_range hc (by simp only [railA, railB]; omega) hh
    simp only [railA, railB, gen, circuit] at *
    exact ⟨by omega, fun o ho => ⟨by have := d o ho; omega, (d o ho).2.2⟩⟩

/-- A rail of the generated network realizes its wiring. -/
theorem wired_of_placed {c : Choice} (hc : Admissible c.rule) {r : Rail} {N : Net}
    (hord : r.base + 1 + r.L ≤ r.rb) (hfit : r.rb + r.R ≤ N.K)
    (hsub : ∀ h ∈ genHolds c (wire c.rule r), h ∈ N.holds)
    (hown : ∀ h ∈ N.holds, r.base ≤ h.2 → h.2 < r.rb + r.R → h ∈ genHolds c (wire c.rule r))
    (htok : ∀ j, r.base < j → j < r.rb + r.R → j ∉ N.exits) : Wired N (wire c.rule r) := by
  have hR := (hc r.L r.R).1
  refine ⟨?_, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [wire, Rail.exit]; omega
  · intro i hi; simp only [wire, Rail.left] at *; exact ⟨by omega, htok _ (by omega) (by omega)⟩
  · intro i hi k hk
    have := hR i hi k hk
    simp only [wire, Rail.right]; exact ⟨by omega, htok _ (by omega) (by omega)⟩
  · intro i hi k hk h hh ht
    have hkR := hR i hi k hk
    have hk' : c.rule r.L r.R i = some k := hk
    have ht' : h.2 = r.rb + k := ht
    rcases mem_genHolds.1 (hown h hh (by omega) (by omega)) with ⟨i', hi', rfl | rfl | ⟨-, -, rfl⟩⟩ | ⟨k', -, -, hu, rfl⟩
    · simp only [wire, Rail.exit] at ht'; omega
    · simp only [wire, Rail.left] at ht' hi'; omega
    · simp only [wire, Rail.exit] at ht'; omega
    · simp only [wire, Rail.right, Nat.add_left_cancel_iff] at ht'
      rw [ht'] at hu
      have : used (wire c.rule r) k = true := (used_iff _ _).2 ⟨i, hi, hk'⟩
      rw [this] at hu; cases hu
  · exact fun i hi => hsub _ (mem_genHolds.2 (Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩))
  · intro i hi h hh ht
    have hi' : i < r.L := hi
    have ht' : h.2 = r.base + 1 + i := ht
    rcases mem_genHolds.1 (hown h hh (by omega) (by omega)) with ⟨i', hi', rfl | rfl | ⟨-, -, rfl⟩⟩ | ⟨k', -, -, -, rfl⟩
    · simp only [wire, Rail.exit] at ht'; omega
    · simp only [wire, Rail.left, Nat.add_left_cancel_iff] at ht'
      rw [ht']
    · simp only [wire, Rail.exit] at ht'; omega
    · simp only [wire, Rail.right] at ht'; omega
  · exact fun i hi => hsub _ (mem_genHolds.2 (Or.inl ⟨i, hi, Or.inl rfl⟩))
  · intro h hh ht
    have ht' : h.2 = r.base := ht
    rcases mem_genHolds.1 (hown h hh (by omega) (by omega)) with ⟨i', hi', rfl | rfl | ⟨-, hn, rfl⟩⟩ | ⟨k', -, -, -, rfl⟩
    · exact Or.inl ⟨i', hi', rfl⟩
    · simp only [wire, Rail.left] at ht'; omega
    · exact Or.inr (Or.inl ⟨rfl, i', hi', hn⟩)
    · simp only [wire, Rail.right] at ht'; omega

theorem gen_wiredA {c : Choice} (hc : Admissible c.rule) (P Q : ℕ) : Wired (gen c P Q) (genA c P Q) := by
  refine wired_of_placed hc (by simp only [railA]; omega) (by simp only [gen, circuit, railA]; omega)
    (fun h hh => List.mem_append_left _ hh) (fun h hh _ h2 => ?_) (fun j h1 h2 => ?_)
  · rcases List.mem_append.1 hh with hh | hh
    · exact hh
    · have := (genHolds_range hc (by simp only [railB]; omega) hh).1
      simp only [railA, railB] at *; omega
  · simp only [gen, railA] at *; split_ifs <;> simp <;> omega

theorem gen_wiredB {c : Choice} (hc : Admissible c.rule) (P Q : ℕ) : Wired (gen c P Q) (genB c P Q) := by
  refine wired_of_placed hc (by simp only [railB]; omega) (by simp only [gen, circuit, railB]; omega)
    (fun h hh => List.mem_append_right _ hh) (fun h hh h1 _ => ?_) (fun j h1 h2 => ?_)
  · rcases List.mem_append.1 hh with hh | hh
    · have := (genHolds_range hc (by simp only [railA]; omega) hh).2.1
      simp only [railA, railB] at *; omega
    · exact hh
  · simp only [gen, railB] at *; split_ifs <;> simp <;> omega

/-- The verdict of an exit after a maximal run: whether it was closed, if exits are in the
run, and otherwise whether it is enabled. -/
def Verdict (N : Net) (g : Forest) (e : ℕ) : Prop :=
  if e ∈ N.exits then N.isOpen g e = true else e ∈ g.live

theorem verdict_iff_free {N : Net} (hv : N.Valid) {g : Forest} (hs : N.Reach N.load g)
    (hq : N.Quiescent g) {e : ℕ} (he : e < N.K) : Verdict N g e ↔ Free N (Closes N) e := by
  unfold Verdict
  split_ifs with hx
  · exact final_open hv hs hq he hx
  · rw [(final_rep hv hs hq).live, closes_iff]
    constructor
    · rintro (⟨-, -, hf⟩ | ⟨i, -, -, hc⟩)
      · exact hf
      · have := le_of_mem_coh hc; omega
    · exact fun hf => Or.inl ⟨he, hx, hf⟩

theorem wired_correct {c : Choice} (hc : Admissible c.rule) {r : Rail} {N : Net}
    (hw : Wired N (wire c.rule r)) : Free N (Closes N) r.exit ↔ r.L ≤ r.R :=
  hw.exit_free.trans ((pairing_correct_iff (hc _ _).1 (hc _ _).2.1).2 (hc _ _).2.2)

/-- Every member of the family, under every maximal run, gives the paper's verdicts. -/
theorem gen_correct {c : Choice} (hc : Admissible c.rule) {P Q : ℕ} {g : Forest}
    (hs : (gen c P Q).Reach (gen c P Q).load g) (hq : (gen c P Q).Quiescent g) :
    (Verdict (gen c P Q) g 0 ↔ P ≤ Q) ∧ (Verdict (gen c P Q) g (1 + P + Q) ↔ Q + 1 ≤ P) := by
  have hv := gen_valid hc P Q
  have a := gen_wiredA hc P Q; have b := gen_wiredB hc P Q
  exact ⟨(verdict_iff_free hv hs hq a.exit_lt).trans (wired_correct hc a),
    (verdict_iff_free hv hs hq b.exit_lt).trans (wired_correct hc b)⟩

/-- Every member of the family can be loaded by legal moves and has a maximal run. -/
theorem gen_runs {c : Choice} (hc : Admissible c.rule) (P Q : ℕ) :
    legal (seeds (gen c P Q).K) (gen c P Q).buildMoves = true ∧
    ∃ g, (gen c P Q).Reach (gen c P Q).load g ∧ (gen c P Q).Quiescent g :=
  ⟨(load_spec (gen_valid hc P Q)).2.2.1, _,
    settle_spec (gen_valid hc P Q) (order := List.range (gen c P Q).K) fun _ h => List.mem_range.2 h⟩

/-- Deleting all bonds of any valid network frees every cell that has not been closed. -/
theorem delete_all_opens {N : Net} {d : ℕ → Prop} {g : Forest} (hr : N.Rep d g) {j : ℕ}
    (hj : j < N.K) (hd : ¬ d j) : N.isOpen { g with bonds := [] } j = true :=
  enabled_iff.2 ⟨_, hr.receipt_eq hj hd, fun _ => Iff.rfl,
    fun c hc => (hr.live c).2 (Or.inr ⟨j, hj, hd, hc⟩), by simp⟩

theorem gen_delete_opens_both {c : Choice} (hc : Admissible c.rule) (P Q : ℕ) :
    (gen c P Q).isOpen { (gen c P Q).load with bonds := [] } 0 = true ∧
    (gen c P Q).isOpen { (gen c P Q).load with bonds := [] } (1 + P + Q) = true :=
  have hr := (load_spec (gen_valid hc P Q)).1
  ⟨delete_all_opens hr (gen_wiredA hc P Q).exit_lt id, delete_all_opens hr (gen_wiredB hc P Q).exit_lt id⟩

/-! ## 4. Exits inside or outside the run; cells that nothing depends on -/

/-- If no cell of S owns a hold, changing which cells of S may run, or adding holds on
cells of S, leaves the fate of every other cell unchanged. -/
theorem closes_congr_outside {N M : Net} (S : ℕ → Prop) (hK : N.K = M.K)
    (hown : ∀ h, h ∈ N.holds ∨ h ∈ M.holds → ∀ o, h.1 = some o → ¬ S o)
    (hx : ∀ j, ¬ S j → (j ∈ N.exits ↔ j ∈ M.exits))
    (hh : ∀ h, ¬ S h.2 → (h ∈ N.holds ↔ h ∈ M.holds)) {j : ℕ} (hj : ¬ S j) :
    Closes N j ↔ Closes M j := by
  have dir : ∀ {A B : Net}, A.K = B.K → (∀ h ∈ A.holds, ∀ o, h.1 = some o → ¬ S o) →
      (∀ j, ¬ S j → j ∈ B.exits → j ∈ A.exits) → (∀ h, ¬ S h.2 → h ∈ B.holds → h ∈ A.holds) →
      ∀ {j}, Closes A j → ¬ S j → Closes B j := by
    intro A B hK hown hx hh j hc
    induction hc with
    | intro hK' hx' hs' _ ih =>
      intro hj
      exact ⟨hK ▸ hK', fun e => hx' (hx _ hj e), fun h hm ht => hs' h (hh h (ht ▸ hj) hm) ht,
        fun h hm ht => by
          have hm' := hh h (ht ▸ hj) hm
          obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hs' h hm' ht)
          exact ih h hm' ht (by simpa [ho] using hown h hm' o ho)⟩
  exact ⟨fun h => dir hK (fun h hm => hown h (Or.inl hm)) (fun j hj => (hx j hj).2) (fun h hj => (hh h hj).2) h hj,
    fun h => dir hK.symm (fun h hm => hown h (Or.inr hm)) (fun j hj => (hx j hj).1) (fun h hj => (hh h hj).1) h hj⟩

/-- The same network with every cell admitted to the run. -/
def inlineNet (N : Net) : Net := ⟨N.K, N.holds, []⟩

/-- When exits own no holds, putting them in the run closes exactly the exits that the
token-only run leaves enabled. -/
theorem inline_agrees {N : Net} (hown : ∀ h ∈ N.holds, ∀ o, h.1 = some o → o ∉ N.exits)
    {e : ℕ} (he : e < N.K) : Closes (inlineNet N) e ↔ Free N (Closes N) e := by
  have key : ∀ o, o ∉ N.exits → (Closes N o ↔ Closes (inlineNet N) o) := fun o ho =>
    closes_congr_outside (N := N) (M := inlineNet N) (· ∈ N.exits) rfl (fun h hm => hown h (hm.elim id id))
      (fun j hj => by simp [inlineNet, hj]) (fun _ _ => Iff.rfl) ho
  rw [closes_iff]
  constructor
  · rintro ⟨-, -, hf⟩ h hm ht
    obtain ⟨o, ho, hc⟩ := hf h hm ht
    exact ⟨o, ho, (key o (hown h hm o ho)).2 hc⟩
  · intro hf
    refine ⟨he, by simp [inlineNet], fun h hm ht => ?_⟩
    obtain ⟨o, ho, hc⟩ := hf h hm ht
    exact ⟨o, ho, (key o (hown h hm o ho)).1 hc⟩

theorem circuit_exits_own_nothing (P Q : ℕ) :
    ∀ h ∈ (circuit P Q).holds, ∀ o, h.1 = some o → o ∉ (circuit P Q).exits := by
  intro h hh o ho
  rcases List.mem_append.1 hh with hh | hh <;>
  · have := (Rail.holds_range (by simp only [railA, railB]; omega) hh).2.2 o ho
    simp only [railA, railB, Rail.size, circuit, List.mem_cons, List.not_mem_nil, or_false] at *
    omega

/-- On the current model, a maximal run that includes the exits closes exactly the exit
that dispatch would close. -/
theorem inline_current {P Q : ℕ} {g : Forest}
    (hs : (inlineNet (circuit P Q)).Reach (inlineNet (circuit P Q)).load g)
    (hq : (inlineNet (circuit P Q)).Quiescent g) :
    (0 ∈ g.live ↔ P ≤ Q) ∧ (1 + P + Q ∈ g.live ↔ Q + 1 ≤ P) := by
  have hv : (inlineNet (circuit P Q)).Valid := circuit_valid P Q
  have k0 : 0 < (circuit P Q).K := by simp only [circuit]; omega
  have k1 : 1 + P + Q < (circuit P Q).K := by simp only [circuit]; omega
  obtain ⟨ca, cb⟩ := maximal_correct (runCmp_maximal P Q)
  obtain ⟨s0, q0⟩ := runCmp_maximal P Q
  have v0 := verdict_iff_free hv hs hq k0
  have v1 := verdict_iff_free hv hs hq k1
  simp only [Verdict, inlineNet, List.not_mem_nil, ite_false] at v0 v1
  have a := inline_agrees (circuit_exits_own_nothing P Q) k0
  have b := inline_agrees (circuit_exits_own_nothing P Q) k1
  rw [closes_iff] at a b
  refine ⟨v0.trans ((Iff.trans ?_ a).trans ((final_open (circuit_valid P Q) s0 q0 k0 (by simp [circuit])).symm.trans ca)),
    v1.trans ((Iff.trans ?_ b).trans ((final_open (circuit_valid P Q) s0 q0 k1 (by simp [circuit])).symm.trans cb))⟩
  · exact ⟨fun h => ⟨k0, by simp [inlineNet], h⟩, fun h => h.2.2⟩
  · exact ⟨fun h => ⟨k1, by simp [inlineNet], h⟩, fun h => h.2.2⟩

/-- After an inline run the chosen exit is no longer "enabled": its receipt is spent.
So "the exit becomes enabled" and "the returned exit" describe two moments. -/
theorem closed_not_enabled {N : Net} (hv : N.Valid) {d : ℕ → Prop} {g : Forest} (hr : N.Rep d g)
    {j : ℕ} (hd : d j) : N.isOpen g j = false :=
  Bool.eq_false_iff.2 fun h => ((hr.isOpen_iff hv j).1 h).2.1 hd

/-- Cells that own no holds (such as unmatched right tokens left without bonds) can be
pinned or kept out of the run without affecting any other cell. -/
theorem spare_irrelevant (N : Net) (S : List ℕ) (hown : ∀ h ∈ N.holds, ∀ o, h.1 = some o → o ∉ S)
    {j : ℕ} (hj : j ∉ S) :
    (Closes N j ↔ Closes ⟨N.K, N.holds ++ S.map fun s => (none, s), N.exits⟩ j) ∧
    (Closes N j ↔ Closes ⟨N.K, N.holds, N.exits ++ S⟩ j) := by
  constructor
  · refine closes_congr_outside (N := N) (M := ⟨N.K, N.holds ++ S.map fun s => (none, s), N.exits⟩) (· ∈ S) rfl ?_ (fun _ _ => Iff.rfl) (fun h hh => ?_) hj
    · rintro h (hm | hm)
      · exact hown h hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact hown h hm
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hm; intro o ho; cases ho
    · refine ⟨List.mem_append_left _, fun hm => (List.mem_append.1 hm).resolve_right fun hm => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm; exact hh hs
  · exact closes_congr_outside (N := N) (M := ⟨N.K, N.holds, N.exits ++ S⟩) (· ∈ S) rfl (fun h hm => hown h (hm.elim id id))
      (fun j hj => by simp [hj]) (fun _ _ => Iff.rfl) hj

/-- Dropping every unowned hold frees every cell of an acyclic rail: the weaker reading of
"deleting only the comparison bonds" also opens the exit after a run. -/
theorem drop_unowned_frees {N : Net} {w : Wiring} (hw : Wired N w) :
    Free ⟨N.K, N.holds.filter fun h => h.1.isSome, N.exits⟩
      (Closes ⟨N.K, N.holds.filter fun h => h.1.isSome, N.exits⟩) w.exit := by
  have sub : ∀ h ∈ N.holds.filter (fun h => h.1.isSome), h ∈ N.holds ∧ h.1.isSome :=
    fun h hm => List.mem_filter.1 hm
  intro h hm ht
  obtain ⟨hm0, hsome⟩ := sub h hm
  rcases hw.exit_only h hm0 ht with ⟨i, hi, e⟩ | ⟨e, -⟩ | ⟨o, e, a, b, c⟩
  · refine ⟨_, e, closes_iff.2 ⟨(hw.left_cell i hi).1, (hw.left_cell i hi).2, fun h' hm' ht' => ?_⟩⟩
    obtain ⟨hm1, hs1⟩ := sub h' hm'
    have e1 := hw.left_only i hi h' hm1 ht'
    rw [e1] at hs1
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (show (w.mate i).isSome by simpa [Wiring.holder] using hs1)
    refine ⟨w.right k, by simp [e1, Wiring.holder, hk], closes_of_unheld (hw.right_cell i hi k hk).1
      (hw.right_cell i hi k hk).2 fun h'' hm'' => hw.right_free i hi k hk h'' (sub h'' hm'').1⟩
  · simp [e] at hsome
  · exact ⟨o, e, closes_of_unheld a b fun h' hm' => c h' (sub h' hm').1⟩

/-! ## 5. Token shape and hold endpoints -/

/-- A bond blocks the return of v iff it is foreign and touches some child of v. -/
def Blocks (v : Addr) (D : List Addr) (b : Bond) : Prop := b.owner ≠ some v ∧ ∃ c ∈ D, c ∈ b.ends

theorem guard_iff_no_block {f : Forest} {v : Addr} {D : List Addr} (hr : receipt f v = some D)
    (ht : ∀ c ∈ D, c ∈ f.live) : enabled f v D = true ↔ ∀ b ∈ f.bonds, ¬ Blocks v D b := by
  rw [enabled_iff_bonds hr (sameSet_iff.2 fun _ => Iff.rfl) ht]
  simp only [Blocks, not_and, not_exists]
  exact forall₂_congr fun b _ => by tauto

/-- Shape independence: two fans of any arities, with holds on any of their children, have
the same guard whenever each blocking bond of one has a counterpart in the other. -/
theorem shape_independent {f f' : Forest} {v v' : Addr} {D D' : List Addr}
    (hr : receipt f v = some D) (ht : ∀ c ∈ D, c ∈ f.live)
    (hr' : receipt f' v' = some D') (ht' : ∀ c ∈ D', c ∈ f'.live)
    (h : (∃ b ∈ f.bonds, Blocks v D b) ↔ ∃ b ∈ f'.bonds, Blocks v' D' b) :
    enabled f v D = enabled f' v' D' := by
  rw [Bool.eq_iff_iff, guard_iff_no_block hr ht, guard_iff_no_block hr' ht']
  simpa using not_congr h

/-- A bond on a nonempty subset of the children blocks exactly when a bond on any other
nonempty subset does. -/
theorem endpoints_irrelevant {v : Addr} {D E E' : List Addr} {w : Option Addr}
    (hE : ∃ c ∈ D, c ∈ E) (hE' : ∃ c ∈ D, c ∈ E') : Blocks v D ⟨w, E⟩ ↔ Blocks v D ⟨w, E'⟩ := by
  simp [Blocks, hE, hE']

/-- A token without a fan can never return. -/
theorem no_fan_no_return {f : Forest} {v : Addr} (C : List Addr) (h : receipt f v = none) :
    enabled f v C = false := by simp [enabled, h]

/-- A return removes exactly the bonds its source owns. -/
theorem return_removes_owned {f : Forest} {v : Addr} {D : List Addr} {b : Bond}
    (hb : b ∈ f.bonds) : b ∉ (closeAt f v D).bonds ↔ b.owner = some v := by
  simp [mem_closeAt_bonds, hb]

/-- A hold on the source address of a fan, rather than on a child, blocks nothing. -/
theorem source_hold_inert {v : Addr} {D : List Addr} (w : Option Addr) (h : v ∉ D) :
    ¬ Blocks v D ⟨w, [v]⟩ := by
  rintro ⟨-, c, hc, hc'⟩; simp at hc'; exact h (hc' ▸ hc)

/-- A hold owned by the token itself blocks nothing. -/
theorem self_hold_inert (v : Addr) (D E : List Addr) : ¬ Blocks v D ⟨some v, E⟩ := fun h => h.1 rfl

/-- An unowned hold survives every return. -/
theorem unowned_persists {f : Forest} {v : Addr} {D E : List Addr} (h : (⟨none, E⟩ : Bond) ∈ f.bonds) :
    (⟨none, E⟩ : Bond) ∈ (closeAt f v D).bonds := mem_closeAt_bonds.2 ⟨h, by simp⟩

/-! ### The same comparator built from ternary fans, evaluated on the live graph -/

/-- Close every enabled fan among the listed sources until none is left. -/
def settleAll (order : List Addr) : ℕ → Forest → Forest
  | 0, f => f
  | n + 1, f => match order.find? fun v => enabled f v ((receipt f v).getD []) with
    | none => f
    | some v => settleAll order n (closeAt f v ((receipt f v).getD []))

/-- Comparator (1, 1) with ternary cells and holds on the last child or the whole cohort.
Seeds: 0 exit A, 1 left A, 2 right A, 3 exit B, 4 5 left B, 6 right B. -/
def ternary11 : Forest :=
  exec (seeds 7) [T_ 0, T_ 1, T_ 2, T_ 3, T_ 4, T_ 5, T_ 6,
    B_ 1 [9], B_ 2 [10, 11, 12], B_ 4 [16], B_ 5 [17], B_ 6 [22], .bond ⟨none, [21]⟩]

theorem ternary_fixture :
    let g := settleAll (List.range 7) 7 ternary11
    mem 0 g.live = true ∧ mem 3 g.live = false ∧ mem 4 g.live = false ∧ mem 5 g.live = true ∧ mem 6 g.live = true := by
  decide

/-! ## 6. Refuted alternatives, on small networks -/

def runNet (N : Net) : Forest := N.settle (List.range N.K) N.load
def out (N : Net) : Bool := N.isOpen (runNet N) 0

/-- One rail with exit 0, left 1 and no right token, under each placement. -/
theorem site_fixtures :
    out ⟨2, [(some 1, 0), (none, 1)], [0]⟩ = false ∧   -- on the left token
    out ⟨2, [(some 1, 0), (none, 0)], [0]⟩ = false ∧   -- on the exit
    out ⟨2, [(some 1, 0)], [0]⟩ = true := by decide    -- absent

/-- With the hold only on the exit, the unmatched left token's own guard sees no hold. -/
theorem exit_site_not_local :
    (⟨2, [(some 1, 0), (none, 0)], [0]⟩ : Net).isOpen (⟨2, [(some 1, 0), (none, 0)], [0]⟩ : Net).load 1 = true := by
  decide

/-- In general, moving the unmatched holds to the exit keeps the verdict but frees the
unmatched left tokens. -/
theorem exit_site_same_verdict {N : Net} {e : ℕ} {L : ℕ} {left : ℕ → ℕ} {m : Pairing}
    (hfree : ∀ i < L, Closes N (left i))
    (hpin : ∀ i < L, m i = none → (none, e) ∈ N.holds)
    (honly : ∀ h ∈ N.holds, h.2 = e → (∃ i < L, h.1 = some (left i)) ∨ ∃ i < L, m i = none) :
    Free N (Closes N) e ↔ Covers L m := by
  constructor
  · intro hf i hi
    cases hm : m i with
    | some k => rfl
    | none => obtain ⟨o, ho, -⟩ := hf _ (hpin i hi hm) rfl; cases ho
  · intro hc h hh ht
    rcases honly h hh ht with ⟨i, hi, e'⟩ | ⟨i, hi, hn⟩
    · exact ⟨_, e', hfree i hi⟩
    · have := hc i hi; simp [hn] at this

/-- Two left tokens held by one right token (a shared mate, or an unmatched token held by
another's mate): the exit opens although L = 2 > R = 1. -/
theorem shared_mate_wrong : out ⟨4, [(some 1, 0), (some 2, 0), (some 3, 1), (some 3, 2)], [0]⟩ = true := by
  decide

/-- A pairing that leaves a left token unmatched although a right token is available. -/
theorem short_pairing_wrong : out ⟨3, [(some 1, 0), (none, 1)], [0]⟩ = false := by decide

/-- With two independent holders on one left token, returning one does not release it. -/
theorem second_holder_blocks_release {N : Net} {l a b : ℕ} (hb : (some b, l) ∈ N.holds) (hab : b ≠ a) :
    ¬ Free N (· = a) l := by
  intro hf; obtain ⟨o, ho, e⟩ := hf _ hb rfl; cases ho; exact hab e

/-- A hold owned by the exit itself behaves like an unowned one, since the exit cannot
close first. It is excluded only by the word "unowned". -/
theorem exit_owned_behaves_same {N : Net} {e l : ℕ} (h1 : (some l, e) ∈ N.holds) (h2 : (some e, l) ∈ N.holds) :
    ¬ Closes N l ∧ ¬ Free N (Closes N) e := by
  have aux : ∀ {j}, Closes N j → j ≠ l ∧ j ≠ e := by
    intro j hc
    induction hc with
    | intro _ _ _ _ ih =>
      refine ⟨?_, ?_⟩
      · rintro rfl; exact (ih _ h2 rfl).2 rfl
      · rintro rfl; exact (ih _ h1 rfl).1 rfl
  refine ⟨fun hc => (aux hc).1 rfl, fun hf => ?_⟩
  obtain ⟨o, ho, hc⟩ := hf _ h1 rfl; cases ho; exact (aux hc).1 rfl

/-- A hold owned by a cell outside the run also behaves like an unowned one. -/
theorem outside_owner_behaves_same {N : Net} {l o : ℕ} (h : (some o, l) ∈ N.holds) (ho : o ∈ N.exits) :
    ¬ Closes N l := by
  intro hc; obtain ⟨o', e, hc'⟩ := (closes_iff.1 hc).2.2 _ h rfl; cases e
  exact (closes_iff.1 hc').2.1 ho

/-- On a tie, a second rail without the extra token would open too. -/
theorem extra_token_needed (n : ℕ) : verdict n n = true ∧ verdict (n + 1) n = false :=
  ⟨(verdict_iff n n).2 le_rfl, Bool.eq_false_iff.2 fun h => by have := (verdict_iff _ _).1 h; omega⟩

/-- The offset on the second rail must be exactly one for the tests to be complementary. -/
theorem offset_forced (k : ℕ) : (∀ P Q : ℕ, (P ≤ Q ↔ ¬ (Q + k ≤ P))) ↔ k = 1 := by
  constructor
  · intro h
    have h0 := h 0 0; have h1 := h 1 0
    simp at h0 h1; omega
  · rintro rfl P Q; omega

/-! ### Event counts -/

/-- Returns in a maximal run of the current model: every right token and every matched
left token. The paper states no such count. -/
def tokenReturns (P Q : ℕ) : ℕ := P + Q + min P Q + min (Q + 1) P

theorem tokenReturns_fixture :
    (load 2 1).fans.length - (runCmp 2 1).fans.length = tokenReturns 2 1 ∧
    (load 1 2).fans.length - (runCmp 1 2).fans.length = tokenReturns 1 2 := by decide

theorem build_counts (P Q : ℕ) :
    (circuit P Q).K = 2 * (P + Q) + 3 ∧ (circuit P Q).holds.length = 2 * (P + Q + 1) := by
  constructor
  · simp only [circuit]; omega
  · simp [circuit, Rail.holds, railA, railB]; omega

/-- Blocking an exit by nesting a fan under it, instead of by a bond, fails the control:
deleting the bonds does not open it. -/
theorem nested_block_fails_control :
    enabled { exec (seeds 1) [D_ 0, D_ 1] with bonds := [] } 0 [1, 2] = false := by decide

theorem rules_admissible : Admissible (fun _ R => zipper R) ∧ Admissible (fun _ R => reversed R) ∧
    Admissible fromEnd :=
  ⟨admissible_of_maximal fun L R => zipper_maximal L R,
   admissible_of_maximal fun L R => reversed_maximal L R, admissible_of_maximal fromEnd_maximal⟩

/-- One alternative member, evaluated directly: reversed pairing, holds on both sites,
pinned spares, exits in the run. -/
def alternative : Choice := ⟨fun _ R => reversed R, true, true, true⟩

theorem alternative_fixture :
    mem 0 (runNet (gen alternative 1 2)).live = true ∧ mem 4 (runNet (gen alternative 1 2)).live = false ∧
    mem 0 (runNet (gen alternative 2 1)).live = false ∧ mem 4 (runNet (gen alternative 2 1)).live = true := by
  decide

/-! ## 7. Fractions, the starting degree, the 49 pairs and §A.3 -/

/-- The unreduced form of W_n for u = 1: t_{n+1} = 1/(n+1)! divided by (n+1)/(n+2). -/
def rawWidth (n : ℕ) : ℕ × ℕ := (n + 2, (n + 1).factorial * (n + 1))

def reduce (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)

theorem rawWidth_two : rawWidth 2 = (4, 18) := by decide

theorem rawWidth_eq (n : ℕ) : ((rawWidth n).1 : ℚ) / (rawWidth n).2 = width 1 n := by
  rw [width_one]; simp [rawWidth]

/-- Scaling either fraction leaves the verdict unchanged. -/
theorem scale_invariant (a b c d : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    crossVerdict (s * a) (s * b) (t * c) (t * d) = crossVerdict a b c d := by
  rw [Bool.eq_iff_iff, crossVerdict, crossVerdict, verdict_iff, verdict_iff,
    show s * a * (t * d) = s * t * (a * d) by ring, show s * b * (t * c) = s * t * (b * c) by ring]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos hs ht)

def rawLoad (n c d : ℕ) : ℕ × ℕ := ((rawWidth n).1 * d, (rawWidth n).2 * c)
def redLoad (n c d : ℕ) : ℕ × ℕ := ((reduce (rawWidth n)).1 * d, (reduce (rawWidth n)).2 * c)

/-- The printed exit checks. -/
def printed : List (ℕ × ℕ) := [(8, 9), (18, 18), (80, 96)]
def rowsWith (f : ℕ → ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) := [f 2 1 4, f 2 2 9, f 3 1 16]

/-- Reducing the fractions before cross-multiplying reproduces the printed checks. Loading
raw fractions, reducing the cross-products, or a capped encoding does not. -/
theorem printed_checks_select_reduced :
    rowsWith redLoad = printed ∧ rowsWith rawLoad ≠ printed ∧
    rowsWith (fun n c d => reduce (rawLoad n c d)) ≠ printed ∧
    rowsWith (fun n c d => (min 2 (((rawLoad n c d).1 + (rawLoad n c d).2 - 1) / (rawLoad n c d).2), 1)) ≠ printed := by
  decide

/-- The raw loads give the same verdicts. -/
theorem raw_same_verdicts : verdict 16 18 = true ∧ verdict 36 36 = true ∧
    rowsWith rawLoad = [(16, 18), (36, 36), (80, 96)] :=
  ⟨(verdict_iff _ _).2 (by norm_num), (verdict_iff _ _).2 le_rfl, by decide⟩

/-- Exactly the representations of W_2 that reproduce both degree-two checks, for the
printed tolerances, are the reduced one. -/
theorem width_two_form_forced (a b : ℕ) :
    ((a * 4, b * 1) = (8, 9) ∧ (a * 9, b * 2) = (18, 18)) ↔ (a, b) = (2, 9) := by
  simp only [Prod.mk.injEq]; omega

/-- Starting the loop at degree s reaches the same stopping degree iff s is not past it. -/
theorem start_degree_iff {tol : ℚ} (ht : 0 < tol) (s : ℕ) :
    (∀ n, (s ≤ n ∧ width 1 n ≤ tol ∧ ∀ m, s ≤ m → m < n → tol < width 1 m) ↔ n = stopDegree ht) ↔
      s ≤ stopDegree ht := by
  have hst : width 1 (stopDegree ht) ≤ tol := (stop_iff ht _).1 (Nat.find_spec (exists_stop ht))
  have hpre : ∀ m < stopDegree ht, tol < width 1 m := fun m hm =>
    not_le.1 fun h => Nat.find_min (exists_stop ht) hm ((stop_iff ht m).2 h)
  constructor
  · intro h; exact ((h _).2 rfl).1
  · intro hs n
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_trichotomy n (stopDegree ht) with h | h | h
      · exact absurd h2 (not_le.2 (hpre n h))
      · exact h
      · exact absurd hst (not_le.2 (h3 _ hs h))
    · rintro rfl; exact ⟨hs, hst, fun m _ hm => hpre m hm⟩

theorem table_starts (s : ℕ) :
    (s ≤ stopDegree (tol := 1/4) (by norm_num) ∧ s ≤ stopDegree (tol := 2/9) (by norm_num) ∧
      s ≤ stopDegree (tol := 1/16) (by norm_num)) ↔ s ≤ 2 := by
  rw [fixture_stop_quarter.1, fixture_stop_tie.1, fixture_stop_sixteenth.1]; omega

/-! ### The 127 words and the 49 pairs -/

/-- Number of D/T words of length at most k. -/
def wordsUpTo (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), 2 ^ i

theorem wordsUpTo_eq (k : ℕ) : wordsUpTo k + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordsUpTo, Finset.sum_range_succ, ← wordsUpTo, pow_succ 2 (k + 1)]; omega

theorem words_127_iff (k : ℕ) : wordsUpTo k = 127 ↔ k = 6 := by
  have := wordsUpTo_eq k
  constructor
  · intro h
    have : 2 ^ (k + 1) = 2 ^ 7 := by omega
    have := Nat.pow_right_injective le_rfl this; omega
  · rintro rfl; rfl

/-- A square grid has 49 cells iff its side is 7. -/
theorem grid_49_iff (n : ℕ) : (Finset.range n ×ˢ Finset.range n).card = 49 ↔ n = 7 := by
  rw [Finset.card_product, Finset.card_range]
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with h' | h'
    · nlinarith
    · nlinarith
  · rintro rfl; rfl

/-- No triangular family (p ≤ q, p < q, or p + q ≤ s) has 49 members. -/
theorem no_triangle_49 (n : ℕ) : n * (n + 1) / 2 ≠ 49 ∧ n * (n + 1) ≠ 49 := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> decide
  · have : 132 ≤ n * (n + 1) := by nlinarith
    omega

/-- The count alone does not fix the pairs: two different 49-element sets. -/
theorem pairs_not_unique :
    (Finset.Icc 0 6 ×ˢ Finset.Icc 0 6).card = 49 ∧ (Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).card = 49 ∧
    (0, 0) ∉ (Finset.Icc 1 7 ×ˢ Finset.Icc 1 7) := by decide

/-- Any choice of pairs behaves correctly under two sweep orders. -/
theorem any_pairs_agree (S : Finset (ℕ × ℕ)) : ∀ p ∈ S,
    (verdict p.1 p.2 = true ↔ p.1 ≤ p.2) ∧
    exitA p.1 p.2 ((circuit p.1 p.2).settle (List.range (circuit p.1 p.2).K).reverse (load p.1 p.2)) =
      verdict p.1 p.2 := fun p _ => ⟨verdict_iff _ _, sweep_orders_agree _ _⟩

/-! ### §A.3 -/

/-- For the test min(cap, ⌈w/ε⌉) ≤ 1, every cap of at least 2 works and no smaller one does. -/
theorem cap_iff (cap : ℕ) :
    (∀ w ε : ℚ, 0 ≤ w → 0 < ε → (min cap ⌈w / ε⌉₊ ≤ 1 ↔ w ≤ ε)) ↔ 2 ≤ cap := by
  constructor
  · intro h
    by_contra hc
    have := (h 2 1 (by norm_num) (by norm_num)).1 (by rw [min_le_iff]; left; omega)
    norm_num at this
  · intro hc w ε _ hε
    rw [min_le_iff, Nat.ceil_le, Nat.cast_one, div_le_one hε]
    simp [show ¬ cap ≤ 1 by omega]

/-- More generally, any encoding of k = ⌈w/ε⌉ as a comparator input works iff it separates
k ≤ 1 from k ≥ 2. -/
theorem encoding_iff (enc : ℕ → ℕ × ℕ) :
    (∀ w ε : ℚ, 0 ≤ w → 0 < ε → ((enc ⌈w / ε⌉₊).1 ≤ (enc ⌈w / ε⌉₊).2 ↔ w ≤ ε)) ↔
      ∀ k, ((enc k).1 ≤ (enc k).2 ↔ k ≤ 1) := by
  constructor
  · intro h k
    simpa using h k 1 (by positivity) one_pos
  · intro h w ε _ hε
    rw [h, Nat.ceil_le, Nat.cast_one, div_le_one hε]

end ComparatorReverse

#print axioms ComparatorReverse.free_iff_survives
#print axioms ComparatorReverse.closes_iff
#print axioms ComparatorReverse.reach_sub_closes
#print axioms ComparatorReverse.final_rep
#print axioms ComparatorReverse.final_confluent
#print axioms ComparatorReverse.final_open
#print axioms ComparatorReverse.not_closes_of_unowned
#print axioms ComparatorReverse.closes_of_unheld
#print axioms ComparatorReverse.closes_mono
#print axioms ComparatorReverse.Wired.mate_closes
#print axioms ComparatorReverse.Wired.left_closes
#print axioms ComparatorReverse.Wired.exit_free
#print axioms ComparatorReverse.Wired.release
#print axioms ComparatorReverse.le_of_covers
#print axioms ComparatorReverse.pairing_correct_iff
#print axioms ComparatorReverse.maximalMatch_correct
#print axioms ComparatorReverse.nonmaximal_can_be_correct
#print axioms ComparatorReverse.zipper_maximal
#print axioms ComparatorReverse.reversed_maximal
#print axioms ComparatorReverse.fromEnd_maximal
#print axioms ComparatorReverse.relabel_maximal
#print axioms ComparatorReverse.admissible_of_maximal
#print axioms ComparatorReverse.used_iff
#print axioms ComparatorReverse.mem_genHolds
#print axioms ComparatorReverse.genHolds_current
#print axioms ComparatorReverse.gen_current
#print axioms ComparatorReverse.genHolds_range
#print axioms ComparatorReverse.gen_valid
#print axioms ComparatorReverse.wired_of_placed
#print axioms ComparatorReverse.gen_wiredA
#print axioms ComparatorReverse.gen_wiredB
#print axioms ComparatorReverse.verdict_iff_free
#print axioms ComparatorReverse.wired_correct
#print axioms ComparatorReverse.gen_correct
#print axioms ComparatorReverse.gen_runs
#print axioms ComparatorReverse.delete_all_opens
#print axioms ComparatorReverse.gen_delete_opens_both
#print axioms ComparatorReverse.closes_congr_outside
#print axioms ComparatorReverse.inline_agrees
#print axioms ComparatorReverse.circuit_exits_own_nothing
#print axioms ComparatorReverse.inline_current
#print axioms ComparatorReverse.closed_not_enabled
#print axioms ComparatorReverse.spare_irrelevant
#print axioms ComparatorReverse.drop_unowned_frees
#print axioms ComparatorReverse.guard_iff_no_block
#print axioms ComparatorReverse.shape_independent
#print axioms ComparatorReverse.endpoints_irrelevant
#print axioms ComparatorReverse.no_fan_no_return
#print axioms ComparatorReverse.return_removes_owned
#print axioms ComparatorReverse.source_hold_inert
#print axioms ComparatorReverse.self_hold_inert
#print axioms ComparatorReverse.unowned_persists
#print axioms ComparatorReverse.ternary_fixture
#print axioms ComparatorReverse.site_fixtures
#print axioms ComparatorReverse.exit_site_not_local
#print axioms ComparatorReverse.exit_site_same_verdict
#print axioms ComparatorReverse.shared_mate_wrong
#print axioms ComparatorReverse.short_pairing_wrong
#print axioms ComparatorReverse.second_holder_blocks_release
#print axioms ComparatorReverse.exit_owned_behaves_same
#print axioms ComparatorReverse.outside_owner_behaves_same
#print axioms ComparatorReverse.extra_token_needed
#print axioms ComparatorReverse.offset_forced
#print axioms ComparatorReverse.tokenReturns_fixture
#print axioms ComparatorReverse.build_counts
#print axioms ComparatorReverse.nested_block_fails_control
#print axioms ComparatorReverse.rules_admissible
#print axioms ComparatorReverse.alternative_fixture
#print axioms ComparatorReverse.rawWidth_two
#print axioms ComparatorReverse.rawWidth_eq
#print axioms ComparatorReverse.scale_invariant
#print axioms ComparatorReverse.printed_checks_select_reduced
#print axioms ComparatorReverse.raw_same_verdicts
#print axioms ComparatorReverse.width_two_form_forced
#print axioms ComparatorReverse.start_degree_iff
#print axioms ComparatorReverse.table_starts
#print axioms ComparatorReverse.wordsUpTo_eq
#print axioms ComparatorReverse.words_127_iff
#print axioms ComparatorReverse.grid_49_iff
#print axioms ComparatorReverse.no_triangle_49
#print axioms ComparatorReverse.pairs_not_unique
#print axioms ComparatorReverse.any_pairs_agree
#print axioms ComparatorReverse.cap_iff
#print axioms ComparatorReverse.encoding_iff
