import GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice
import FanForestKnowsAt

/-!
# Shadow operators and gln's shadow flag

Paper: §01, §02, §A.1.
gln, imported: GaussianFoundations.Nullstellensatz.IsShadow, shadowOf, Supermodular in
GaussianModel/Foundations/Nullstellensatz/Shadow/Lattice.lean (the page calls it
Shadow.IsShadow; the structure sits outside the Shadow namespace).

IsShadow P d E says that the flag E has its steps in P, that E.meanOn dominates d on P and
agrees with d on E's own steps, and that E.mean = d ⊤. Such an E is unique.

Modeling choices: a fixed window of N addresses forms a lattice ranked by cardinality, and
the function d counts the live addresses inside a set. The coarse observers are ours.
-/

noncomputable section
namespace AssumedShadow

open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz
open FanForestKnowsAt (Forest Addr WF count)

/-! ## 1. Generic facts about gln's shadow -/

section Generic
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P : α → Prop} {d d' : α → ℝ}
  {E E' : GaussianFoundations.Flag α}

/-- Every flag is its own shadow. -/
theorem isShadow_self (h : E.In P) : IsShadow P E.meanOn E :=
  ⟨h, fun _ => le_rfl, fun _ => rfl, (meanOn_top E).symm⟩

/-- Taking the shadow is idempotent. -/
theorem shadowOf_idem (h : IsShadow P d E) : shadowOf P (shadowOf P d).meanOn = shadowOf P d := by
  rw [h.shadowOf_eq]; exact (isShadow_self h.mem).shadowOf_eq

/-- The shadow depends on d only through its values on P and at ⊤. -/
theorem isShadow_congr (h : IsShadow P d E) (hP : ∀ Z, P Z → d Z = d' Z) (ht : d ⊤ = d' ⊤) :
    IsShadow P d' E :=
  ⟨h.mem, fun z => hP _ z ▸ h.le z, fun t => hP _ (h.mem t) ▸ h.eq t, h.mean.trans ht⟩

/-- The coarsest observer, which sees only ⊥ and ⊤. -/
def Coarse (Z : α) : Prop := Z = ⊥ ∨ Z = ⊤

omit [RankLattice α] in
theorem coarse_isLat : IsLat (Coarse (α := α)) where
  bot := Or.inl rfl
  top := Or.inr rfl
  inf := by
    rintro a b (rfl | rfl) hb
    · left; simp
    · simpa using hb
  sup := by
    rintro a b (rfl | rfl) hb
    · simpa using hb
    · right; simp

/-- Seen through the coarsest observer, the shadow is the constant flag carrying the average. -/
theorem coarse_shadow (h0 : d ⊥ = 0) (hpos : rk (⊤ : α) ≠ 0) :
    IsShadow Coarse d (const (d ⊤ / rk (⊤ : α))) := by
  have e : ∀ Z : α, Coarse Z → d Z = (const (d ⊤ / rk (⊤ : α)) : GaussianFoundations.Flag α).meanOn Z := by
    rintro Z (rfl | rfl)
    · simp [h0]
    · simp only [meanOn_top, mean_const]; field_simp
  have hmem : (const (d ⊤ / rk (⊤ : α)) : GaussianFoundations.Flag α).In Coarse := fun t => by
    rw [const_apply]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨hmem, fun z => (e _ z).le, fun t => e _ (hmem t), ((e ⊤ (Or.inr rfl)).trans (meanOn_top _)).symm⟩

theorem coarse_shadowOf_eq_iff (h0 : d ⊥ = 0) (h0' : d' ⊥ = 0) (hpos : rk (⊤ : α) ≠ 0) :
    shadowOf Coarse d = shadowOf Coarse d' ↔ d ⊤ = d' ⊤ := by
  have a := coarse_shadow h0 hpos
  have b := coarse_shadow h0' hpos
  rw [a.shadowOf_eq, b.shadowOf_eq]
  refine ⟨fun e => by rw [← a.mean, ← b.mean, e], fun e => by rw [e]⟩

/-- The shadow never changes the total. -/
theorem shadow_preserves_total (h : IsShadow P d E) : E.mean = d ⊤ := h.mean

end Generic

/-! ## 2. A lattice of address sets -/

/-- Sets of addresses inside a window of size N. -/
def Slots (N : ℕ) : Type := Finset (Fin N)

instance (N : ℕ) : BooleanAlgebra (Slots N) := inferInstanceAs (BooleanAlgebra (Finset (Fin N)))

def Slots.set {N : ℕ} (X : Slots N) : Finset (Fin N) := X
def Slots.mk {N : ℕ} (X : Finset (Fin N)) : Slots N := X

instance (N : ℕ) : RankLattice (Slots N) where
  rk X := (Slots.set X).card
  rk_bot := by simp [show Slots.set (⊥ : Slots N) = ∅ from rfl]
  rk_sup_add_inf a b := by
    exact_mod_cast Finset.card_union_add_card_inter (Slots.set a) (Slots.set b)
  rk_strictMono a b h := by
    show ((Slots.set a).card : ℝ) < (Slots.set b).card
    exact_mod_cast Finset.card_lt_card (show Slots.set a ⊂ Slots.set b from h)

variable {N : ℕ}

theorem rk_slots (X : Slots N) : rk X = X.set.card := rfl
theorem rk_top_slots : rk (⊤ : Slots N) = N := by
  rw [rk_slots, show (⊤ : Slots N).set = Finset.univ from rfl]; simp

/-- The live addresses of a forest inside the window. -/
def liveSlots (N : ℕ) (f : Forest) : Slots N := Slots.mk (Finset.univ.filter fun i => i.1 ∈ f.live)

/-- Number of live addresses inside Z. -/
def liveIn (f : Forest) (Z : Slots N) : ℝ := rk (liveSlots N f ⊓ Z)

theorem rk_liveSlots {f : Forest} (h : WF f) (hN : f.next ≤ N) : rk (liveSlots N f) = count f := by
  rw [rk_slots, count, ← List.toFinset_card_of_nodup h.live_nodup]
  congr 1
  refine Finset.card_bij (fun i _ => (i.1 : Addr)) ?_ (fun i _ j _ e => Fin.ext e) ?_
  · intro i hi
    exact List.mem_toFinset.2 (Finset.mem_filter.1 (show i ∈ Finset.univ.filter _ from hi)).2
  · intro c hc
    have hc' := List.mem_toFinset.1 hc
    exact ⟨⟨c, lt_of_lt_of_le (h.live_lt c hc') hN⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'⟩, rfl⟩

theorem liveIn_top (f : Forest) : liveIn (N := N) f ⊤ = rk (liveSlots N f) := by simp [liveIn]
theorem liveIn_bot (f : Forest) : liveIn (N := N) f ⊥ = 0 := by simp [liveIn]

/-- With every set visible, the shadow is the indicator flag of the live set. -/
theorem full_shadow (f : Forest) : IsShadow (fun _ => True) (liveIn (N := N) f) (ind (liveSlots N f)) :=
  isShadow_congr (isShadow_self fun _ => trivial) (fun Z _ => meanOn_ind _ Z)
    (by rw [meanOn_top, mean_ind, liveIn_top])

theorem full_shadow_recovers (f : Forest) :
    shadowOf (fun _ => True) (liveIn (N := N) f) 1 = liveSlots N f := by
  rw [(full_shadow f).shadowOf_eq, ind_apply]; simp

/-- Its total is the leaf count. -/
theorem full_shadow_mean {f : Forest} (h : WF f) (hN : f.next ≤ N) :
    (shadowOf (fun _ => True) (liveIn (N := N) f)).mean = count f := by
  rw [(full_shadow f).shadowOf_eq, mean_ind, rk_liveSlots h hN]

/-- Through the coarse observer the shadow is exactly the count readout. -/
theorem coarse_shadow_iff_count {f g : Forest} (hf : WF f) (hg : WF g) (hpos : 0 < N)
    (hfN : f.next ≤ N) (hgN : g.next ≤ N) :
    shadowOf Coarse (liveIn (N := N) f) = shadowOf Coarse (liveIn (N := N) g) ↔ count f = count g := by
  rw [coarse_shadowOf_eq_iff (liveIn_bot f) (liveIn_bot g) (by rw [rk_top_slots]; positivity),
    liveIn_top, liveIn_top, rk_liveSlots hf hfN, rk_liveSlots hg hgN, Nat.cast_inj]

open FanForestKnowsAt in
/-- §03: the two six-leaf products have the same coarse shadow and different full shadows. -/
theorem fixture_shadows :
    shadowOf Coarse (liveIn (N := 10) prod23) = shadowOf Coarse (liveIn (N := 10) prod32) ∧
    shadowOf (fun _ => True) (liveIn (N := 10) prod23) ≠
      shadowOf (fun _ => True) (liveIn (N := 10) prod32) := by
  refine ⟨(coarse_shadow_iff_count (wf_exec (wf_seeds 1) _) (wf_exec (wf_seeds 1) _)
    (by norm_num) (by decide) (by decide)).2 (by decide), fun e => ?_⟩
  have := congrArg (fun E : GaussianFoundations.Flag (Slots 10) => E 1) e
  simp only [full_shadow_recovers] at this
  have hne : (liveSlots 10 prod23).set ≠ (liveSlots 10 prod32).set := by decide
  exact hne this

/-! ## 3. Separation from the operators -/

open FanForestKnowsAt in
/-- An accepted split raises the total that a shadow would have to preserve. -/
theorem split_raises_total {f : Forest} (h : WF f) (s : ShortestRouteBridge.Split) {v : Addr}
    (hv : v ∈ f.live) (hN : f.next + arity s ≤ N) {P : Slots N → Prop} {E : GaussianFoundations.Flag (Slots N)}
    (hE : IsShadow P (liveIn f) E) : ¬ IsShadow P (liveIn (splitAt f s v)) E := by
  intro hE'
  have e := hE.mean.symm.trans hE'.mean
  rw [liveIn_top, liveIn_top, rk_liveSlots h (le_trans (Nat.le_add_right _ _) hN),
    rk_liveSlots (wf_splitAt h s hv) hN, count_splitAt s hv] at e
  have e' := Nat.cast_injective e
  cases s <;> simp [ShortestRouteBridge.Split.gain] at e'

open FanForestKnowsAt in
/-- B changes the state but leaves every shadow of the liveness function unchanged. -/
theorem bond_invisible {f g : Forest} {b : Bond} (hs : step f (.bond b) = some g)
    (P : Slots N → Prop) : shadowOf P (liveIn g) = shadowOf P (liveIn f) := by
  have : g.live = f.live := by
    rcases step_cases hs with ⟨_, _, e, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, e, _⟩
    · cases e
    · exact h
    · cases e
  have : (liveIn (N := N) g) = liveIn f := by funext Z; simp [liveIn, liveSlots, this]
  rw [this]

/-- gln's shadow is a total, single-valued function of d; the paper's moves are partial. -/
theorem total_vs_partial :
    (∀ d : Slots N → ℝ, ∃! E, shadowOf Coarse d = E) ∧
    FanForestKnowsAt.step (FanForestKnowsAt.seeds 1) (.ret 0 [1, 2]) = none :=
  ⟨fun _ => ⟨_, rfl, fun _ e => e.symm⟩, rfl⟩

end AssumedShadow

#print axioms AssumedShadow.isShadow_self
#print axioms AssumedShadow.shadowOf_idem
#print axioms AssumedShadow.isShadow_congr
#print axioms AssumedShadow.coarse_isLat
#print axioms AssumedShadow.coarse_shadow
#print axioms AssumedShadow.coarse_shadowOf_eq_iff
#print axioms AssumedShadow.shadow_preserves_total
#print axioms AssumedShadow.rk_slots
#print axioms AssumedShadow.rk_top_slots
#print axioms AssumedShadow.rk_liveSlots
#print axioms AssumedShadow.liveIn_top
#print axioms AssumedShadow.liveIn_bot
#print axioms AssumedShadow.full_shadow
#print axioms AssumedShadow.full_shadow_recovers
#print axioms AssumedShadow.full_shadow_mean
#print axioms AssumedShadow.coarse_shadow_iff_count
#print axioms AssumedShadow.fixture_shadows
#print axioms AssumedShadow.split_raises_total
#print axioms AssumedShadow.bond_invisible
#print axioms AssumedShadow.total_vs_partial
