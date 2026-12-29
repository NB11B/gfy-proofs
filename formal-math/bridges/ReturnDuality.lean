import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.FieldAndLocalHypotheses
import FanForestKnowsAt

/-!
# Return and gln's functional-equation duality

Compares the guarded Return R of N. J. Bocker, "An Ontology of Math from First Principles"
(rev. 04), as modelled in FanForestKnowsAt.lean, with duality in constantterm/gln
(commit 9924a35). Lean 4.34.1, Mathlib d13f23b.

## Imported from gln
SymmetricPowerDeduction.Loc.dualP, Loc.Laws, RI.dual, AutomorphicData.dualFamily₂,
AutomorphicData.Nice (whose clause is f s = e s * g (1 - s)), LocalFacts, AutFacts and
DirichletSeriesPositivity.gam.

## Copied, not imported
Results/Clauses/LFunctions/DualFunctionalEquation/Statement.lean has an import closure of
1357 gln modules. Its inverseTranspose and dual are copied verbatim, and the shapes of the
equation and epsilon clauses of IsFunctionalEquation are restated. Nothing here is proved
about the constant IsFunctionalEquation itself.
validStep and validRevStep are copied verbatim from NB11B/gfy-proofs (e6ff02a).

## Modeling choices of this bridge
1. The abstract structure GuardedPair is ours.
2. Its Return instance admits a split only from a reachable-shaped forest in which the
   source owns no bond. This restriction is ours; the paper's split guard has no such test.
3. The pebbling reading (a pebble per address without an active receipt, children as
   predecessors) is ours.
4. The encoding of a signed lane into a gln parameter is ours.
5. The toy local data toyLoc and badLoc, the factor invFactor and dualWeil are ours.
6. Return instances inherit the modeling choices of FanForestKnowsAt.lean.
-/

set_option autoImplicit false

namespace ReturnDuality

open FanForestKnowsAt ShortestRouteBridge
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc

/-! ## 1. A shared abstract shape: a guarded reversible pair -/

/-- A partial forward step whose result can always be stepped back to an equivalent start. -/
structure GuardedPair (X Y : Type) where
  eqX : X → X → Prop
  fwd : X → Option Y
  bwd : Y → Option X
  undo : ∀ {x : X} {y : Y}, fwd x = some y → ∃ x', bwd y = some x' ∧ eqX x' x

namespace GuardedPair
variable {X Y : Type}

/-- Both directions are defined everywhere. -/
def Total (p : GuardedPair X Y) : Prop := (∀ x, (p.fwd x).isSome) ∧ ∀ y, (p.bwd y).isSome

/-- The round trip also holds starting from the other side. -/
def TwoSided (p : GuardedPair X Y) (eqY : Y → Y → Prop) : Prop :=
  ∀ {y : Y} {x : X}, p.bwd y = some x → ∃ y', p.fwd x = some y' ∧ eqY y' y

/-- The same operation runs in both directions. -/
def SelfInverse (p : GuardedPair X X) : Prop := p.fwd = p.bwd

/-- Every involution is a guarded pair with a trivial guard. -/
def ofInvolution (d : X → X) (h : Function.Involutive d) : GuardedPair X X where
  eqX := Eq
  fwd x := some (d x)
  bwd x := some (d x)
  undo {x y} e := by
    cases e
    exact ⟨x, congrArg some (h x), rfl⟩

theorem ofInvolution_props (d : X → X) (h : Function.Involutive d) :
    (ofInvolution d h).Total ∧ (ofInvolution d h).TwoSided Eq ∧ (ofInvolution d h).SelfInverse :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, (ofInvolution d h).undo, rfl⟩

/-- Where the forward step is defined, it is injective up to the equivalence. -/
theorem fwd_inj (p : GuardedPair X Y) (hsymm : ∀ {a b}, p.eqX a b → p.eqX b a)
    (htrans : ∀ {a b c}, p.eqX a b → p.eqX b c → p.eqX a c) {x x' : X} {y : Y}
    (h : p.fwd x = some y) (h' : p.fwd x' = some y) : p.eqX x x' := by
  obtain ⟨a, ha, ea⟩ := p.undo h
  obtain ⟨b, hb, eb⟩ := p.undo h'
  rw [ha] at hb
  cases hb
  exact htrans (hsymm ea) eb

end GuardedPair

/-! ## 2. gln's duality -/

section Dual
variable {l : Loc}

theorem dualP_involutive (h : ∀ a, l.dual (l.dual a) = a) :
    Function.Involutive (dualP (l := l)) := by
  intro φ
  simp [dualP, Multiset.map_map, h]

theorem dualP_involutive_of_laws (L : l.Laws) : Function.Involutive (dualP (l := l)) :=
  dualP_involutive L.dual_dual

/-- The shift half of dualP is always undone; only the law on irreducibles is needed. -/
theorem dualP_involutive_iff :
    Function.Involutive (dualP (l := l)) ↔ ∀ a, l.dual (l.dual a) = a := by
  refine ⟨fun h a => ?_, dualP_involutive⟩
  have := h {(a, 0)}
  simpa [dualP] using this

theorem parameterDim_dualP (L : l.Laws) (φ : l.Par) : parameterDim (dualP φ) = parameterDim φ := by
  simp [parameterDim, dualP, Multiset.map_map, L.dim_dual]

theorem dualP_shift (x : ℝ) (φ : l.Par) : dualP (shift x φ) = shift (-x) (dualP φ) := by
  simp only [dualP, shift, Multiset.map_map, Function.comp_def]
  congr 1
  funext a
  congr 1
  ring

theorem dualP_add (φ ψ : l.Par) : dualP (φ + ψ) = dualP φ + dualP ψ := Multiset.map_add _ _ _

/-- dualP has a nonempty fixed point. -/
theorem dualP_fixed (L : l.Laws) : dualP (l := l) {(l.one, 0)} = {(l.one, 0)} := by
  simp [dualP, L.dual_one]

theorem RI_dual_involutive : Function.Involutive RI.dual := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> simp [RI.dual]

end Dual

/-! ### The functional equation -/

/-- The reflection s ↦ 1 − s. -/
def reflect (s : ℂ) : ℂ := 1 - s

theorem reflect_involutive : Function.Involutive reflect := fun s => by simp [reflect]

theorem reflect_fixed_iff (s : ℂ) : reflect s = s ↔ s = 1 / 2 := by
  unfold reflect
  constructor
  · intro h; linear_combination (-1 / 2 : ℂ) * h
  · rintro rfl; norm_num

/-- The clause shared by IsFunctionalEquation.equation and AutomorphicData.Nice. -/
def FunEq (e f g : ℂ → ℂ) : Prop := ∀ s, f s = e s * g (1 - s)

/-- The factor of the reversed equation. -/
noncomputable def invFactor (e : ℂ → ℂ) : ℂ → ℂ := fun t => (e (1 - t))⁻¹

/-- Reversing the equation is guarded by nonvanishing of the factor. -/
theorem funEq_reverse {e f g : ℂ → ℂ} (he : ∀ s, e s ≠ 0) (h : FunEq e f g) :
    FunEq (invFactor e) g f := by
  intro t
  rw [h (1 - t), sub_sub_cancel, invFactor, inv_mul_cancel_left₀ (he _)]

theorem invFactor_involutive : Function.Involutive invFactor := by
  intro e; funext s; simp [invFactor]

theorem funEq_factor_sq {e f : ℂ → ℂ} (h : FunEq e f f) {s : ℂ} (hs : f s ≠ 0) :
    e s * e (1 - s) = 1 := by
  have h1 := h s
  rw [h (1 - s), sub_sub_cancel, ← mul_assoc] at h1
  exact mul_right_cancel₀ hs (by rw [one_mul]; exact h1.symm)

/-- Without the nonvanishing guard, the equation does not determine g. -/
theorem funEq_zero_factor : FunEq 0 0 0 ∧ FunEq 0 0 1 := ⟨fun s => by simp, fun s => by simp⟩

/-- The form of ε required by IsFunctionalEquation.epsilon. -/
noncomputable def epsForm (η : ℂ) (C : ℝ) (w : ℤ) (s : ℂ) : ℂ :=
  η * (C : ℂ) ^ ((w + 1 : ℂ) / 2 - s)

theorem epsForm_ne_zero {η : ℂ} {C : ℝ} (hη : ‖η‖ = 1) (hC : 0 < C) (w : ℤ) (s : ℂ) :
    epsForm η C w s ≠ 0 := by
  have h1 : η ≠ 0 := by rintro rfl; simp at hη
  have h2 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  exact mul_ne_zero h1 (Complex.cpow_ne_zero_iff.2 (Or.inl h2))

/-- Reversing this factor gives the same form at weight −w, the weight of the dual. -/
theorem invFactor_epsForm (η : ℂ) (C : ℝ) (w : ℤ) :
    invFactor (epsForm η C w) = epsForm η⁻¹ C (-w) := by
  funext t
  simp only [invFactor, epsForm, mul_inv, ← Complex.cpow_neg]
  congr 2
  push_cast
  ring

section Copied
open Matrix

/-- Copied verbatim from gln (MainClauses.ArithmeticGeometry.inverseTranspose). -/
def inverseTranspose (E : Type) [Field E] (n : ℕ) : GL (Fin n) E →* GL (Fin n) E where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (show ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ by rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

/-- Copied verbatim from gln (MainClauses.ArithmeticGeometry.dual). -/
def dual {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) : G →* GL (Fin n) E := (inverseTranspose E n).comp τ

theorem dual_involutive {G E : Type} [Group G] [Field E] {n : ℕ} :
    Function.Involutive (dual (G := G) (E := E) (n := n)) := fun _ => rfl

end Copied

/-! ### gln's real functional equation, AutomorphicData.Nice -/

section Nice
open AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

theorem dualFamily_involutive (H : LocalFacts W) :
    Function.Involutive (dualFamily₂ (W := W) (K := K)) := fun φ =>
  funext fun v => dualP_involutive_of_laws (H.laws K v) (φ v)

theorem par_dual_dual (H : LocalFacts W) (A : AutFacts W) (ρ : W.Cusp K) :
    W.par (W.dual (W.dual ρ)) = W.par ρ := by
  rw [A.par_dual, A.par_dual, dualFamily_involutive H]

theorem isEps_ne_zero (H : LocalFacts W) {φ : W.Fam K} {e : ℂ → ℂ} (h : IsEps φ e) (s : ℂ) :
    e s ≠ 0 := by
  obtain ⟨S, hS⟩ := h.exists
  rw [hS s]
  refine Finset.prod_ne_zero_iff.2 fun v _ => Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h0
  exact ((H.laws K v).eps_diff a.1).2 _ ha

/-- gln's Nice yields an equation that can be run backwards, and the backward equation
lands on a completed L-function of the double dual. -/
theorem nice_roundTrip (H : LocalFacts W) {φ : W.Fam K} (h : Nice φ) :
    ∃ f g e : ℂ → ℂ, IsEps φ e ∧ FunEq e f g ∧ FunEq (invFactor e) g f ∧
      IsLam (dualFamily₂ φ) 1 g ∧ IsLam (dualFamily₂ (dualFamily₂ φ)) 1 f := by
  obtain ⟨f, g, e, -, -, hf, hg, he, hq, -⟩ := h
  refine ⟨f, g, e, he, hq, funEq_reverse (isEps_ne_zero H he) hq, hg, ?_⟩
  rwa [dualFamily_involutive H]

/-- The dual family is itself Nice provided its own ε is the reversed factor and g is
bounded in strips. gln's LocalFacts does not supply the first hypothesis. -/
theorem nice_dual (H : LocalFacts W) {φ : W.Fam K} {f g e : ℂ → ℂ}
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (hf : IsLam φ 1 f)
    (hg : IsLam (dualFamily₂ φ) 1 g) (he : IsEps φ e) (hq : FunEq e f g)
    (he' : IsEps (dualFamily₂ φ) (invFactor e))
    (hb : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖g s‖ ≤ C) :
    Nice (dualFamily₂ φ) := by
  refine ⟨g, f, invFactor e, dg, df, hg, ?_, he', funEq_reverse (isEps_ne_zero H he) hq, hb⟩
  rwa [dualFamily_involutive H]

end Nice

/-- Negating the exponents of a real Weil representation (our reading of its dual). -/
def dualWeil (φ : DirichletSeriesPositivity.RealWeilSemisimpleRep) :
    DirichletSeriesPositivity.RealWeilSemisimpleRep :=
  (φ.1.map fun c => (c.1, -c.2), φ.2.map fun c => (c.1, -c.2))

/-- gln's local gamma factor times the dual factor at 1 − s is 1, away from its zeros. -/
theorem gam_mul_dual (φ : DirichletSeriesPositivity.RealWeilSemisimpleRep) (j : Bool) (s : ℂ)
    (h : DirichletSeriesPositivity.gam φ j s ≠ 0) :
    DirichletSeriesPositivity.gam φ j s * DirichletSeriesPositivity.gam (dualWeil φ) j (1 - s) = 1 := by
  have : DirichletSeriesPositivity.gam (dualWeil φ) j (1 - s) =
      (DirichletSeriesPositivity.gam φ j s)⁻¹ := by
    simp only [DirichletSeriesPositivity.gam, dualWeil, Multiset.map_map, Function.comp_def,
      mul_inv, ← Multiset.prod_map_inv, inv_div, sub_sub_cancel, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [this, mul_inv_cancel₀ h]

/-! ## 3. Return as an inverse step -/

theorem same_refl (f : Forest) : SameState f f :=
  ⟨fun _ => Iff.rfl, fun _ D h => ⟨D, h, fun _ => Iff.rfl⟩, fun _ D h => ⟨D, h, fun _ => Iff.rfl⟩,
    fun b h => ⟨b, h, rfl, fun _ => Iff.rfl⟩, fun b h => ⟨b, h, rfl, fun _ => Iff.rfl⟩⟩

theorem same_symm {f g : Forest} (h : SameState f g) : SameState g f :=
  ⟨fun c => (h.live c).symm,
    fun v E hE => (h.fans' v E hE).imp fun _ ⟨a, b⟩ => ⟨a, fun c => (b c).symm⟩,
    fun v D hD => (h.fans v D hD).imp fun _ ⟨a, b⟩ => ⟨a, fun c => (b c).symm⟩,
    fun b hb => (h.bonds' b hb).imp fun _ ⟨a, o, e⟩ => ⟨a, o.symm, fun c => (e c).symm⟩,
    fun b hb => (h.bonds b hb).imp fun _ ⟨a, o, e⟩ => ⟨a, o.symm, fun c => (e c).symm⟩⟩

theorem same_trans {f g k : Forest} (h : SameState f g) (h' : SameState g k) : SameState f k := by
  refine ⟨fun c => (h.live c).trans (h'.live c), fun v D hD => ?_, fun v D hD => ?_,
    fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨E, hE, e1⟩ := h.fans v D hD
    obtain ⟨F, hF, e2⟩ := h'.fans v E hE
    exact ⟨F, hF, fun c => (e1 c).trans (e2 c)⟩
  · obtain ⟨E, hE, e1⟩ := h'.fans' v D hD
    obtain ⟨F, hF, e2⟩ := h.fans' v E hE
    exact ⟨F, hF, fun c => (e2 c).trans (e1 c)⟩
  · obtain ⟨b1, hb1, o1, e1⟩ := h.bonds b hb
    obtain ⟨b2, hb2, o2, e2⟩ := h'.bonds b1 hb1
    exact ⟨b2, hb2, o1.trans o2, fun c => (e1 c).trans (e2 c)⟩
  · obtain ⟨b1, hb1, o1, e1⟩ := h'.bonds' b hb
    obtain ⟨b2, hb2, o2, e2⟩ := h.bonds' b1 hb1
    exact ⟨b2, hb2, o2.trans o1, fun c => (e2 c).trans (e1 c)⟩

theorem same_of_mem {f g : Forest} (hl : ∀ c, c ∈ f.live ↔ c ∈ g.live)
    (hr : ∀ u, receipt f u = receipt g u) (hb : ∀ b, b ∈ f.bonds ↔ b ∈ g.bonds) :
    SameState f g :=
  ⟨hl, fun u D h => ⟨D, hr u ▸ h, fun _ => Iff.rfl⟩, fun u D h => ⟨D, (hr u).symm ▸ h, fun _ => Iff.rfl⟩,
    fun b h => ⟨b, (hb b).1 h, rfl, fun _ => Iff.rfl⟩,
    fun b h => ⟨b, (hb b).2 h, rfl, fun _ => Iff.rfl⟩⟩

/-- Every bond endpoint was allocated. -/
def BondsBelow (f : Forest) : Prop := ∀ b ∈ f.bonds, ∀ c ∈ b.ends, c < f.next

/-- Reachable shape: FanForestKnowsAt's WF plus allocated bond endpoints. -/
def Good (f : Forest) : Prop := WF f ∧ BondsBelow f

theorem good_step {f g : Forest} {m : Move} (h : Good f) (hs : step f m = some g) : Good g := by
  refine ⟨wf_step h.1 hs, fun b hb c hc => ?_⟩
  rcases step_cases hs with ⟨s, v, -, -, rfl⟩ | ⟨b0, rfl, -, -, h3⟩ | ⟨v, C, D, -, -, -, rfl⟩
  · exact lt_of_lt_of_le (h.2 b hb c hc) (Nat.le_add_right _ _)
  · have hok := step_bond_iff.1 (show (step f (.bond b0)).isSome = true by rw [hs]; rfl)
    rw [h3]
    simp only [step] at hs
    split_ifs at hs
    · cases hs; exact h.2 b hb c hc
    · cases hs
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1.live_lt c (hok.2.1 c hc)
      · exact h.2 b hb c hc
  · exact h.2 b (mem_closeAt_bonds.1 hb).1 c hc

theorem good_exec (k : ℕ) (ms : List Move) : Good (exec (seeds k) ms) := by
  suffices ∀ f, Good f → Good (exec f ms) from this _ ⟨wf_seeds k, by simp [BondsBelow, seeds]⟩
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    intro f h
    simp only [exec]
    cases hs : step f m with
    | none => exact ih f h
    | some g => exact ih g (good_step h hs)

theorem step_split_iff {f g : Forest} {s : Split} {v : Addr} :
    step f (.split s v) = some g ↔ v ∈ f.live ∧ g = splitAt f s v := by
  simp only [step, mem]
  by_cases hv : v ∈ f.live <;> simp [hv, eq_comm]

theorem step_ret_iff {f g : Forest} {v : Addr} {C : List Addr} :
    step f (.ret v C) = some g ↔
      enabled f v C = true ∧ ∃ D, receipt f v = some D ∧ g = closeAt f v D := by
  simp only [step]
  split_ifs with he
  · simp [he, eq_comm]
  · simp [he]

/-- The cohort a split at v will record. -/
def cohort (f : Forest) (s : Split) : List Addr := fresh f.next (arity s)

/-- Return carrying the stored cohort at v. -/
def retAt (f : Forest) (v : Addr) : Option Forest :=
  (receipt f v).bind fun D => step f (.ret v D)

theorem receipt_splitAt_self (f : Forest) (s : Split) (v : Addr) :
    receipt (splitAt f s v) v = some (cohort f s) := by
  simp [receipt, splitAt, lookup, cohort]

theorem retAt_eq {f : Forest} {v : Addr} {D : List Addr} (hr : receipt f v = some D)
    (he : enabled f v D = true) : retAt f v = some (closeAt f v D) := by
  simp [retAt, hr, step_ret_iff.2 ⟨he, D, hr, rfl⟩]

/-- Immediately after a split, Return of that split is enabled. -/
theorem enabled_after_split {f : Forest} (h : Good f) (s : Split) (v : Addr) :
    enabled (splitAt f s v) v (cohort f s) = true := by
  refine enabled_iff.2 ⟨_, receipt_splitAt_self f s v, fun _ => Iff.rfl,
    fun c hc => List.mem_append_right _ hc, fun b hb => Or.inr fun c hc hcb => ?_⟩
  exact absurd (h.2 b hb c hcb) (not_lt.2 (mem_fresh.1 hc).1)

/-- The forest without the bonds owned by v. -/
def release (f : Forest) (v : Addr) : Forest :=
  { f with bonds := f.bonds.filter (fun b => decide (b.owner ≠ some v)) }

/-- §04 owner cycle: split then Return gives back the start, minus the bonds v owned. -/
theorem closeAt_splitAt {f : Forest} (h : WF f) (s : Split) {v : Addr} (hv : v ∈ f.live) :
    SameState (closeAt (splitAt f s v) v (cohort f s)) (release f v) := by
  have h1 := (wf_splitAt h s hv).one_receipt
  have hno : ∀ r ∈ f.fans, r.1 ≠ v := fun r hr e => h.src_closed r hr (e ▸ hv)
  refine same_of_mem (fun c => ?_) (fun u => ?_) (fun b => Iff.rfl)
  · rw [mem_closeAt_live]
    change _ ↔ c ∈ f.live
    simp only [splitAt, List.mem_append, h.live_nodup.mem_erase_iff]
    constructor
    · rintro (rfl | ⟨⟨-, hc⟩ | hc, hn⟩)
      · exact hv
      · exact hc
      · exact absurd hc hn
    · intro hc
      by_cases e : c = v
      · exact Or.inl e
      · exact Or.inr ⟨Or.inl ⟨e, hc⟩, fun hf => not_lt.2 (mem_fresh.1 hf).1 (h.live_lt c hc)⟩
  · have hf : (closeAt (splitAt f s v) v (cohort f s)).fans = f.fans := by
      simp only [closeAt, splitAt, List.filter_cons, ne_eq, not_true_eq_false, decide_false]
      exact List.filter_eq_self.2 fun r hr => decide_eq_true (hno r hr)
    simp only [receipt, hf, release]

/-- Exact characterization: Return undoes a split on the state key exactly when the source
owned no bond. -/
theorem return_split_iff {f : Forest} (h : Good f) (s : Split) {v : Addr} (hv : v ∈ f.live) :
    ∃ g, (step f (.split s v)).bind (retAt · v) = some g ∧
      (SameState g f ↔ ∀ b ∈ f.bonds, b.owner ≠ some v) := by
  refine ⟨_, by rw [step_split_iff.2 ⟨hv, rfl⟩, Option.bind_some,
    retAt_eq (receipt_splitAt_self f s v) (enabled_after_split h s v)], ?_⟩
  have hs := closeAt_splitAt h.1 s hv
  constructor
  · intro hg b hb ho
    obtain ⟨b', hb', ho', -⟩ := hg.bonds' b hb
    exact (mem_closeAt_bonds.1 hb').2 (ho'.trans ho)
  · intro hn
    exact same_trans hs (same_of_mem (fun _ => Iff.rfl) (fun _ => rfl) fun b =>
      ⟨fun hb => (List.mem_filter.1 hb).1, fun hb => List.mem_filter.2 ⟨hb, decide_eq_true (hn b hb)⟩⟩)

theorem next_le_exec (f : Forest) (ms : List Move) : f.next ≤ (exec f ms).next := by
  induction ms generalizing f with
  | nil => exact le_rfl
  | cons m ms ih =>
    simp only [exec]
    cases hs : step f m with
    | none => exact ih f
    | some g => exact le_trans (next_le_step hs) (ih g)

theorem two_le_arity (s : Split) : 2 ≤ arity s := by cases s <;> decide

/-- §06: the allocator is not rewound, so no history after a split reaches the literal start. -/
theorem no_literal_return (f : Forest) (s : Split) (v : Addr) (ms : List Move) :
    exec (splitAt f s v) ms ≠ f := by
  intro e
  have h := next_le_exec (splitAt f s v) ms
  rw [e] at h
  have := two_le_arity s
  change f.next + arity s ≤ f.next at h
  dsimp only [Addr] at h
  omega

/-- The other direction fails on the state key: re-splitting after a Return allocates new
identities. -/
theorem split_after_return_ne {f g k : Forest} (h : WF f) {v : Addr} {C : List Addr}
    (hr : step f (.ret v C) = some g) (s : Split) (u : Addr) (hk : step g (.split s u) = some k) :
    ¬ SameState k f := by
  obtain ⟨-, D, -, rfl⟩ := step_ret_iff.1 hr
  obtain ⟨-, rfl⟩ := step_split_iff.1 hk
  intro hs
  have hc : f.next ∈ fresh f.next (arity s) :=
    mem_fresh.2 ⟨le_rfl, Nat.lt_add_of_pos_right (lt_of_lt_of_le (by decide) (two_le_arity s))⟩
  exact lt_irrefl _ (h.live_lt _ ((hs.live _).1 (List.mem_append_right _ hc)))

/-- An accepted Return removes exactly one receipt. -/
theorem ret_fans_length {f g : Forest} (h : OneReceipt f) {v : Addr} {C : List Addr}
    (hr : step f (.ret v C) = some g) : g.fans.length + 1 = f.fans.length := by
  obtain ⟨-, D, hD, rfl⟩ := step_ret_iff.1 hr
  have key : ∀ L : List (Addr × List Addr), (L.map Prod.fst).Nodup → (v, D) ∈ L →
      (L.filter (fun r => decide (r.1 ≠ v))).length + 1 = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      by_cases e : r.1 = v
      · have : L.filter (fun r => decide (r.1 ≠ v)) = L := List.filter_eq_self.2 fun q hq =>
          decide_eq_true fun e' => hn.1 (List.mem_map.2 ⟨q, hq, e'.trans e.symm⟩)
        rw [List.filter_cons_of_neg (by simp [e]), this]; rfl
      · have hm' : (v, D) ∈ L := (List.mem_cons.1 hm).resolve_left fun e' => e (by rw [← e'])
        simpa [e] using ih hn.2 hm'
  exact key _ h (lookup_eq_some_mem hD)

/-- No accepted Return leaves the state key unchanged. -/
theorem ret_ne {f g : Forest} (h : OneReceipt f) {v : Addr} {C : List Addr}
    (hr : step f (.ret v C) = some g) : ¬ SameState g f := by
  obtain ⟨-, D, hD, rfl⟩ := step_ret_iff.1 hr
  intro hs
  obtain ⟨E, hE, -⟩ := hs.fans' v D hD
  exact ((receipt_closeAt_iff h).1 hE).2 rfl

/-- Return cannot be repeated at the same source. -/
theorem ret_not_twice {f g : Forest} {v : Addr} {C : List Addr}
    (hr : step f (.ret v C) = some g) (C' : List Addr) : step g (.ret v C') = none := by
  obtain ⟨-, D, -, rfl⟩ := step_ret_iff.1 hr
  have : receipt (closeAt f v D) v = none :=
    lookup_eq_none_iff.2 fun r hm => (mem_closeAt_fans.1 hm).2
  simp [step, enabled, this]

/-- Return is never total: every well-formed forest refuses some request. -/
theorem ret_refuses {f : Forest} (h : WF f) (C : List Addr) : step f (.ret f.next C) = none := by
  have : receipt f f.next = none :=
    lookup_eq_none_iff.2 fun r hm e => lt_irrefl _ (e ▸ h.src_lt r hm)
  simp [step, enabled, this]

/-- A run of accepted Returns. -/
inductive Returns : ℕ → Forest → Forest → Prop
  | nil (f : Forest) : Returns 0 f f
  | cons {n : ℕ} {f g k : Forest} {v : Addr} {C : List Addr} :
      step f (.ret v C) = some g → Returns n g k → Returns (n + 1) f k

/-- §10: a return-only run is bounded by the number of receipts. -/
theorem Returns.length {n : ℕ} {f k : Forest} (hr : Returns n f k) (h : WF f) :
    k.fans.length + n = f.fans.length := by
  induction hr with
  | nil => rfl
  | cons hs _ ih =>
    have := ih (wf_step h hs)
    have := ret_fans_length h.one_receipt hs
    omega

/-! ### Unwinding a whole construction -/

theorem exec_append (f : Forest) (A B : List Move) : exec f (A ++ B) = exec (exec f A) B := by
  induction A generalizing f with
  | nil => rfl
  | cons m A ih => simp [exec, ih]

theorem legal_append (f : Forest) (A B : List Move) :
    legal f (A ++ B) = (legal f A && legal (exec f A) B) := by
  induction A generalizing f with
  | nil => rfl
  | cons m A ih => cases hm : step f m <;> simp [legal, exec, hm, ih]

theorem closeAt_congr {f g : Forest} (hf : OneReceipt f) (hg : OneReceipt g) (h : SameState f g)
    (v : Addr) {D E : List Addr} (hDE : ∀ c, c ∈ D ↔ c ∈ E) :
    SameState (closeAt f v D) (closeAt g v E) := by
  refine ⟨fun c => ?_, fun u X hX => ?_, fun u X hX => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rw [mem_closeAt_live, mem_closeAt_live, h.live c, hDE c]
  · obtain ⟨hX, hu⟩ := (receipt_closeAt_iff hf).1 hX
    obtain ⟨Y, hY, e⟩ := h.fans u X hX
    exact ⟨Y, (receipt_closeAt_iff hg).2 ⟨hY, hu⟩, e⟩
  · obtain ⟨hX, hu⟩ := (receipt_closeAt_iff hg).1 hX
    obtain ⟨Y, hY, e⟩ := h.fans' u X hX
    exact ⟨Y, (receipt_closeAt_iff hf).2 ⟨hY, hu⟩, e⟩
  · obtain ⟨hb, ho⟩ := mem_closeAt_bonds.1 hb
    obtain ⟨b', hb', o, e⟩ := h.bonds b hb
    exact ⟨b', mem_closeAt_bonds.2 ⟨hb', o ▸ ho⟩, o, e⟩
  · obtain ⟨hb, ho⟩ := mem_closeAt_bonds.1 hb
    obtain ⟨b', hb', o, e⟩ := h.bonds' b hb
    exact ⟨b', mem_closeAt_bonds.2 ⟨hb', fun x => ho (o ▸ x)⟩, o, e⟩

theorem release_same {f : Forest} {v : Addr} (hn : ∀ b ∈ f.bonds, b.owner ≠ some v) :
    SameState (release f v) f :=
  same_of_mem (fun _ => Iff.rfl) (fun _ => rfl) fun b =>
    ⟨fun hb => (List.mem_filter.1 hb).1, fun hb => List.mem_filter.2 ⟨hb, decide_eq_true (hn b hb)⟩⟩

/-- Build by a list of addressed splits, recording the Returns that undo them, newest first. -/
def build : Forest → List (Split × Addr) → Option (Forest × List Move)
  | f, [] => some (f, [])
  | f, (s, v) :: rest =>
    (step f (.split s v)).bind fun g =>
      (build g rest).map fun p => (p.1, p.2 ++ [.ret v (cohort f s)])

/-- §02: returning the recorded fans in reverse construction order is legal and restores
the state key of the start, provided no source used owns a bond. -/
theorem build_unwind {f g : Forest} {L : List (Split × Addr)} {R : List Move} (h : Good f)
    (hb : build f L = some (g, R)) (hown : ∀ p ∈ L, ∀ b ∈ f.bonds, b.owner ≠ some p.2) :
    legal g R = true ∧ SameState (exec g R) f ∧ WF g := by
  induction L generalizing f R with
  | nil =>
    simp only [build, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨rfl, same_refl _, h.1⟩
  | cons p rest ih =>
    obtain ⟨s, v⟩ := p
    simp only [build, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨g1, hs, ⟨g2, R2⟩, hb2, e⟩ := hb
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hv, rfl⟩ := step_split_iff.1 hs
    have h1 := good_step h hs
    obtain ⟨hl, hsame, hg⟩ := ih h1 hb2 fun q hq => hown q (List.mem_cons_of_mem _ hq)
    have he' : enabled (exec g2 R2) v (cohort f s) = true :=
      (hsame.enabled_eq v _).trans (enabled_after_split h s v)
    obtain ⟨E, hE, hCE, -, -⟩ := enabled_iff.1 he'
    have hstep : step (exec g2 R2) (.ret v (cohort f s)) = some (closeAt (exec g2 R2) v E) :=
      step_ret_iff.2 ⟨he', E, hE, rfl⟩
    refine ⟨by rw [legal_append, hl]; simp [legal, hstep], ?_, hg⟩
    rw [exec_append]
    simp only [exec, hstep, Option.getD_some]
    exact same_trans (closeAt_congr (wf_exec hg R2).one_receipt h1.1.one_receipt hsame v
      fun c => (hCE c).symm) (same_trans (closeAt_splitAt h.1 s hv)
        (release_same (hown (s, v) List.mem_cons_self)))

/-! ## 4. Both sides as guarded pairs -/

/-- Split at v, undone by Return at v. The forward guard additionally asks for a good forest
in which v owns no bond (a restriction of this bridge). -/
noncomputable def returnPair (s : Split) (v : Addr) : GuardedPair Forest Forest :=
  open Classical in
  { eqX := SameState
    fwd := fun f => if Good f ∧ ∀ b ∈ f.bonds, b.owner ≠ some v then step f (.split s v) else none
    bwd := fun g => retAt g v
    undo := fun {f g} e => by
      split_ifs at e with hc
      obtain ⟨hv, rfl⟩ := step_split_iff.1 e
      exact ⟨_, retAt_eq (receipt_splitAt_self f s v) (enabled_after_split hc.1 s v),
        same_trans (closeAt_splitAt hc.1.1 s hv) (release_same hc.2)⟩ }

def dualPair {l : Loc} (L : l.Laws) : GuardedPair l.Par l.Par :=
  .ofInvolution dualP (dualP_involutive_of_laws L)

/-- The functional equation as a transport of functions: forward sends g to f. -/
noncomputable def funEqPair (e : ℂ → ℂ) (he : ∀ s, e s ≠ 0) :
    GuardedPair (ℂ → ℂ) (ℂ → ℂ) where
  eqX := Eq
  fwd g := some fun s => e s * g (1 - s)
  bwd f := some fun t => invFactor e t * f (1 - t)
  undo {g f} h := by
    cases h
    exact ⟨g, congrArg some (funext fun t => (funEq_reverse (f := fun s => e s * g (1 - s))
      (g := g) he (fun _ => rfl) t).symm), rfl⟩

theorem funEqPair_twoSided (e : ℂ → ℂ) (he : ∀ s, e s ≠ 0) :
    (funEqPair e he).Total ∧ (funEqPair e he).TwoSided Eq := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun {f g} h => ?_⟩
  cases h
  refine ⟨f, congrArg some (funext fun s => ?_), rfl⟩
  simp only [invFactor, sub_sub_cancel]
  exact mul_inv_cancel_left₀ (he s) _

theorem retAt_spec {f g : Forest} {v : Addr} (h : retAt f v = some g) :
    ∃ D, receipt f v = some D ∧ step f (.ret v D) = some g := by
  obtain ⟨D, hD, hs⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨D, hD, hs⟩

theorem returnPair_fwd {s : Split} {v : Addr} {f g : Forest}
    (h : (returnPair s v).fwd f = some g) : Good f ∧ step f (.split s v) = some g := by
  simp only [returnPair] at h
  split_ifs at h with hc
  exact ⟨hc.1, h⟩

/-- On the state key, the Return pair is neither total, nor two-sided, nor self-inverse. -/
theorem returnPair_props (s : Split) :
    ¬ (returnPair s 0).Total ∧ ¬ (returnPair s 0).TwoSided SameState ∧
      ¬ (returnPair s 0).SelfInverse := by
  have hg : Good (seeds 1) := good_exec 1 []
  have hnone : retAt (seeds 1) 0 = none := rfl
  have hfwd : (returnPair s 0).fwd (seeds 1) = some (splitAt (seeds 1) s 0) := by
    have hc : Good (seeds 1) ∧ ∀ b ∈ (seeds 1).bonds, b.owner ≠ some 0 := ⟨hg, by simp [seeds]⟩
    simp only [returnPair, ite_eq_left hc]
    exact step_split_iff.2 ⟨by decide, rfl⟩
  have hback := retAt_eq (receipt_splitAt_self (seeds 1) s 0) (enabled_after_split hg s 0)
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have := t.2 (seeds 1)
    change (retAt (seeds 1) 0).isSome = true at this
    simp [hnone] at this
  · obtain ⟨y, hy, hs⟩ := t (y := splitAt (seeds 1) s 0) (x := closeAt (splitAt (seeds 1) s 0) 0 (cohort (seeds 1) s)) hback
    exact split_after_return_ne (wf_splitAt hg.1 s (by decide))
      (step_ret_iff.2 ⟨enabled_after_split hg s 0, _, receipt_splitAt_self _ s 0, rfl⟩) s 0
      (returnPair_fwd hy).2 hs
  · have : (returnPair s 0).fwd (seeds 1) = retAt (seeds 1) 0 := congrFun t _
    rw [hfwd, hnone] at this
    cases this

/-- On the count readout alone, split and Return are two-sided inverses. -/
def countPair (s : Split) : GuardedPair ℕ ℕ where
  eqX := Eq
  fwd n := some (n + s.gain)
  bwd n := if s.gain ≤ n then some (n - s.gain) else none
  undo {n m} h := by
    cases h
    exact ⟨n, by simp, rfl⟩

theorem countPair_twoSided (s : Split) : (countPair s).TwoSided Eq := by
  intro m n h
  simp only [countPair] at h
  split_ifs at h with hle
  cases h
  exact ⟨m, congrArg some (Nat.sub_add_cancel hle), rfl⟩

theorem count_of_same {f g : Forest} (hf : WF f) (hg : WF g) (h : SameState f g) :
    count f = count g :=
  ((List.perm_ext_iff_of_nodup hf.live_nodup hg.live_nodup).2 h.live).length_eq

theorem count_roundTrip {f : Forest} (h : Good f) (s : Split) {v : Addr} (hv : v ∈ f.live) :
    (countPair s).fwd (count f) = some (count (splitAt f s v)) ∧
    (countPair s).bwd (count (splitAt f s v)) =
      some (count (closeAt (splitAt f s v) v (cohort f s))) := by
  have hw := wf_closeAt (wf_splitAt h.1 s hv) (v := v) (D := cohort f s) List.mem_cons_self
    fun c hc => List.mem_append_right _ hc
  have hc : count (closeAt (splitAt f s v) v (cohort f s)) = count f :=
    ((List.perm_ext_iff_of_nodup hw.live_nodup h.1.live_nodup).2
      (closeAt_splitAt h.1 s hv).live).length_eq
  rw [hc, count_splitAt s hv]
  simp [countPair]

/-! ## 5. Separation -/

/-- A relation that strictly lowers a natural measure. -/
def Descends {X : Type} (m : X → ℕ) (R : X → X → Prop) : Prop := ∀ x y, R x y → m y < m x

/-- No encoding that separates different measures carries a descending relation into a map
of finite order k ≥ 1, once a chain of length k exists. -/
theorem no_intertwining {X Y : Type} {m : X → ℕ} {R : X → X → Prop} (hR : Descends m R)
    {d : Y → Y} {k : ℕ} (hk : 0 < k) (hd : ∀ y, d^[k] y = y) (c : ℕ → X)
    (hc : ∀ i < k, R (c i) (c (i + 1))) (ι : X → Y)
    (hsep : ∀ x y, ι x = ι y → m x = m y) :
    ¬ ∀ i < k, ι (c (i + 1)) = d (ι (c i)) := by
  intro hι
  have key : ∀ i, i ≤ k → ι (c i) = d^[i] (ι (c 0)) ∧ m (c i) + i ≤ m (c 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨a, b⟩ := ih (Nat.le_of_succ_le hi)
      have := hR _ _ (hc i hi)
      exact ⟨by rw [hι i hi, a, Function.iterate_succ_apply'], by omega⟩
  obtain ⟨a, b⟩ := key k le_rfl
  rw [hd] at a
  have := hsep _ _ a
  omega

/-- An accepted Return between well-formed forests. -/
def RetStep (f g : Forest) : Prop := WF f ∧ ∃ v C, step f (.ret v C) = some g

theorem retStep_descends : Descends (fun f => f.fans.length) RetStep := by
  rintro f g ⟨h, v, C, hs⟩
  have := ret_fans_length h.one_receipt hs
  change g.fans.length < f.fans.length
  omega

/-- The chain of the §02 example, unwound. -/
def chain : ℕ → Forest
  | 0 => minus6
  | 1 => exec minus6 [R_ 7 [8, 9, 10]]
  | _ => exec minus6 [R_ 7 [8, 9, 10], R_ 4 [5, 6, 7]]

theorem chain_steps : ∀ i < 2, RetStep (chain i) (chain (i + 1)) := by
  have h0 : WF minus6 := wf_exec (wf_seeds 2) _
  intro i hi
  interval_cases i
  · exact ⟨h0, 7, [8, 9, 10], by decide⟩
  · exact ⟨wf_exec h0 _, 4, [5, 6, 7], by decide⟩

/-- Main separation: no encoding of forests into gln parameters that tells different
numbers of receipts apart sends Return to dualP. -/
theorem return_not_dualP {l : Loc} (L : l.Laws) (ι : Forest → l.Par)
    (hsep : ∀ f g, ι f = ι g → f.fans.length = g.fans.length) :
    ¬ ∀ f g, RetStep f g → ι g = dualP (ι f) := fun h =>
  no_intertwining retStep_descends (d := dualP) (k := 2) (by decide)
    (dualP_involutive_of_laws L) chain chain_steps ι hsep fun i hi => h _ _ (chain_steps i hi)

/-- The same obstruction for the reflection s ↦ 1 − s. -/
theorem return_not_reflect (ι : Forest → ℂ)
    (hsep : ∀ f g, ι f = ι g → f.fans.length = g.fans.length) :
    ¬ ∀ f g, RetStep f g → ι g = reflect (ι f) := fun h =>
  no_intertwining retStep_descends (d := reflect) (k := 2) (by decide)
    reflect_involutive chain chain_steps ι hsep fun i hi => h _ _ (chain_steps i hi)

/-- No involution on forests performs every Return, even up to the state key. -/
theorem return_not_involution (d : Forest → Forest) (hd : Function.Involutive d)
    (hcong : ∀ f g, SameState f g → SameState (d f) (d g)) :
    ¬ ∀ f g, RetStep f g → SameState (d f) g := by
  intro h
  have h1 := h _ _ (chain_steps 0 (by decide))
  have h2 := h _ _ (chain_steps 1 (by decide))
  have h3 := same_trans (hcong _ _ h1) h2
  rw [hd] at h3
  obtain ⟨E, hE, -⟩ := h3.fans 7 [8, 9, 10] rfl
  have : receipt (chain 2) 7 = none := by decide
  change receipt (chain 2) 7 = some E at hE
  rw [this] at hE
  cases hE

/-- Duality can fix a point; Return never does. -/
theorem fixed_point_contrast {l : Loc} (L : l.Laws) :
    (∃ φ : l.Par, φ ≠ 0 ∧ dualP φ = φ) ∧ ∀ f g, RetStep f g → ¬ SameState g f :=
  ⟨⟨_, Multiset.singleton_ne_zero _, dualP_fixed L⟩,
    fun _ _ ⟨h, _, _, hs⟩ => ret_ne h.one_receipt hs⟩

/-! ## 6. The closer counterpart in the paper: the lane swap of §05 -/

/-- Ordered sign ports (P, N). -/
abbrev Lanes := Addr × Addr

/-- §05: −A = (N, P). -/
def swapLanes (A : Lanes) : Lanes := A.swap

def laneValue (f : Forest) (A : Lanes) : ℤ := signed f A.1 A.2

def laneTotal (f : Forest) (A : Lanes) : ℕ := portCount f A.1 + portCount f A.2

theorem swapLanes_involutive : Function.Involutive swapLanes := Prod.swap_swap

theorem laneValue_swap (f : Forest) (A : Lanes) :
    laneValue f (swapLanes A) = -laneValue f A ∧ laneTotal f (swapLanes A) = laneTotal f A :=
  ⟨signed_swap f A.1 A.2, Nat.add_comm _ _⟩

/-- Our encoding: the signed readout as the shift of one self-dual irreducible. -/
def encodeLane (l : Loc) (k : ℤ) : l.Par := {(l.one, (k : ℝ))}

theorem encodeLane_injective (l : Loc) : Function.Injective (encodeLane l) := by
  intro a b h
  simpa [encodeLane] using h

/-- Swapping the lanes acts on the encoding exactly as dualP. -/
theorem swapLanes_dualP {l : Loc} (L : l.Laws) (f : Forest) (A : Lanes) :
    encodeLane l (laneValue f (swapLanes A)) = dualP (encodeLane l (laneValue f A)) := by
  simp [encodeLane, dualP, L.dual_one, (laneValue_swap f A).1]

/-- The same encoding read through 1 − s: the lane value is the offset from 1/2. -/
noncomputable def encodeOffset (k : ℤ) : ℂ := 1 / 2 + k

theorem swapLanes_reflect (f : Forest) (A : Lanes) :
    encodeOffset (laneValue f (swapLanes A)) = reflect (encodeOffset (laneValue f A)) := by
  rw [(laneValue_swap f A).1]
  simp only [encodeOffset, reflect]
  push_cast
  ring

/-- §01 and Theorem 4 in general form: a choice that respects an involution must land on a
fixed point when the input is fixed. -/
theorem equivariant_choice {X Y : Type} {d : X → X} {e : Y → Y} (pick : X → Y)
    (h : ∀ x, pick (d x) = e (pick x)) {x : X} (hx : d x = x) : e (pick x) = pick x := by
  rw [← h, hx]

/-! ## 7. gfy-proofs' reversible pebbling -/

/-- Copied verbatim from gfy-proofs Stage8DAGPebbling. -/
def validStep (preds : Nat → List Nat) (cur next : List Nat) : Prop :=
  ∀ v ∈ next, v ∉ cur → ∀ u ∈ preds v, u ∈ cur

/-- Copied verbatim from gfy-proofs Stage8ReversiblePebbling. -/
def validRevStep (preds : Nat → List Nat) (cur next : List Nat) : Prop :=
  validStep preds cur next ∧ validStep preds next cur

theorem validRevStep_symm {preds : Nat → List Nat} {c1 c2 : List Nat}
    (h : validRevStep preds c1 c2) : validRevStep preds c2 c1 := ⟨h.2, h.1⟩

/-- Our reading, for a fixed universe U of addresses: a pebble on each address that has no
active receipt. -/
def closedSet (U : List Nat) (f : Forest) : List Nat := U.filter fun c => (receipt f c).isNone

/-- Our reading: the predecessors of an address are its children in a fixed table T. -/
def deps (T : List (Addr × List Addr)) (v : Nat) : List Nat := (lookup v T).getD []

theorem mem_closedSet {U : List Nat} {f : Forest} {c : Nat} :
    c ∈ closedSet U f ↔ c ∈ U ∧ receipt f c = none := by
  simp [closedSet]

/-- Closing an enabled receipt v is a valid reversible pebbling step when the table T
records v's cohort. -/
theorem ret_validRevStep {f g : Forest} (h : WF f) {U : List Nat} {T : List (Addr × List Addr)}
    {v : Addr} {C D : List Addr} (hD : receipt f v = some D) (hT : lookup v T = some D)
    (hU : ∀ c ∈ D, c ∈ U) (hs : step f (.ret v C) = some g) :
    validRevStep (deps T) (closedSet U f) (closedSet U g) := by
  obtain ⟨he, D1, hD1, rfl⟩ := step_ret_iff.1 hs
  rw [hD] at hD1; cases hD1
  obtain ⟨D2, hD2, -, ht, -⟩ := enabled_iff.1 he
  rw [hD] at hD2; cases hD2
  refine ⟨fun w hw hn u hu => ?_, fun w hw hn => ?_⟩
  · obtain ⟨hwU, hwn⟩ := mem_closedSet.1 hw
    have e : w = v := by
      by_contra hne
      apply hn
      refine mem_closedSet.2 ⟨hwU, ?_⟩
      cases hr : receipt f w with
      | none => rfl
      | some E => rw [(receipt_closeAt_iff h.one_receipt).2 ⟨hr, hne⟩] at hwn; cases hwn
    subst e
    have hu' : u ∈ D := by simpa [deps, hT] using hu
    exact mem_closedSet.2 ⟨hU u hu', lookup_eq_none_iff.2 fun r hr e =>
      h.src_closed r hr (e ▸ ht u hu')⟩
  · obtain ⟨hwU, hwn⟩ := mem_closedSet.1 hw
    refine absurd (mem_closedSet.2 ⟨hwU, ?_⟩) hn
    cases hr : receipt (closeAt f v D) w with
    | none => rfl
    | some E => rw [((receipt_closeAt_iff h.one_receipt).1 hr).1] at hwn; cases hwn

/-- §A.5 "reversal is narrower": in the §04 fixture the pebbling rule would allow closing
the held fan, and the Return guard refuses it. -/
theorem return_narrower_than_pebbling :
    validRevStep (deps held2.fans) (closedSet [0, 3, 4] held2)
      (closedSet [0, 3, 4] (closeAt held2 0 [3, 4])) ∧ step held2 (.ret 0 [3, 4]) = none := by
  refine ⟨⟨fun v hv hn u hu => ?_, fun v hv hn => ?_⟩, by decide⟩
  · have a : closedSet [0, 3, 4] held2 = [3, 4] := by decide
    have b : closedSet [0, 3, 4] (closeAt held2 0 [3, 4]) = [0, 3, 4] := by decide
    rw [a] at hn ⊢; rw [b] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact (show ∀ u ∈ deps held2.fans 0, u ∈ [3, 4] by decide) u hu
    · simp at hn
    · simp at hn
  · have a : closedSet [0, 3, 4] held2 = [3, 4] := by decide
    have b : closedSet [0, 3, 4] (closeAt held2 0 [3, 4]) = [0, 3, 4] := by decide
    rw [a] at hv; rw [b] at hn
    exact absurd (List.mem_cons_of_mem _ hv) hn

/-- The graph transition relation itself is not symmetric: a split can never be undone
literally by one move. -/
theorem step_not_symm {f g : Forest} {s : Split} {v : Addr} (hs : step f (.split s v) = some g)
    (m : Move) : step g m ≠ some f := by
  obtain ⟨-, rfl⟩ := step_split_iff.1 hs
  intro h
  exact no_literal_return f s v [m] (by simp [exec, h])

/-! ## 8. Concrete instances -/

/-- A toy local datum with an involutive dual. -/
noncomputable def toyLoc : Loc where
  Irr := ℤ
  dim _ := 1
  one := (0 : ℤ)
  dual a := -(show ℤ from a)
  ten a _ := {a}
  cu a := a
  len _ := 1
  unr _ := True
  ev _ := 1
  q := 2
  Linv _ _ := 1
  eps _ _ := 1

/-- A toy local datum whose dual is not involutive. -/
noncomputable def badLoc : Loc := { toyLoc with dual := fun _ => (0 : ℤ) }

theorem toy_dualP : dualP (l := toyLoc) {((3 : ℤ), 2)} = {((-3 : ℤ), -2)} ∧
    Function.Involutive (dualP (l := toyLoc)) :=
  ⟨by change Multiset.map _ _ = _; erw [Multiset.map_singleton]; rfl, dualP_involutive fun a => neg_neg (show ℤ from a)⟩

/-- Without Loc.Laws, dualP need not be an involution. -/
theorem bad_dualP : ¬ Function.Involutive (dualP (l := badLoc)) := fun h => by
  have := dualP_involutive_iff.1 h (1 : ℤ)
  exact absurd (show (0 : ℤ) = 1 from this) (by decide)

/-- The paper's fixtures unwind to their seeds. -/
theorem fixtures_unwind :
    (build (seeds 1) [(.D, 0), (.T, 1), (.T, 2)]) = some (prod23, [R_ 2 [6, 7, 8], R_ 1 [3, 4, 5], R_ 0 [1, 2]]) ∧
    SameState (exec prod23 [R_ 2 [6, 7, 8], R_ 1 [3, 4, 5], R_ 0 [1, 2]]) (seeds 1) ∧
    SameState (exec prod32 [R_ 3 [8, 9], R_ 2 [6, 7], R_ 1 [4, 5], R_ 0 [1, 2, 3]]) (seeds 1) ∧
    SameState (exec minus6 [R_ 7 [8, 9, 10], R_ 4 [5, 6, 7], R_ 1 [2, 3, 4]]) (seeds 2) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact (build_unwind (L := [(.D, 0), (.T, 1), (.T, 2)]) (good_exec 1 []) (by decide) (by decide)).2.1
  · exact (build_unwind (L := [(.T, 0), (.D, 1), (.D, 2), (.D, 3)]) (good_exec 1 []) (by decide) (by decide)).2.1
  · exact (build_unwind (L := [(.T, 1), (.T, 4), (.T, 7)]) (good_exec 2 []) (by decide) (by decide)).2.1

/-- §04: the owner cycle at 1 does not restore the state key. -/
theorem fixture_owner_cycle : ¬ SameState held1 held2 := by
  obtain ⟨g, hg, hiff⟩ := return_split_iff (good_exec 3 [D_ 0, B_ 1 [3], B_ 2 [4]]) .D
    (v := 1) (by decide)
  have : g = held1 := Option.some.inj (hg.symm.trans (by decide))
  subst this
  exact fun h => hiff.1 h ⟨some 1, [3]⟩ (by decide) rfl

theorem fixture_lanes : laneValue minus6 (swapLanes (0, 1)) = 6 ∧
    laneTotal minus6 (swapLanes (0, 1)) = 8 := by decide

end ReturnDuality

#print axioms ReturnDuality.GuardedPair.ofInvolution_props
#print axioms ReturnDuality.GuardedPair.fwd_inj
#print axioms ReturnDuality.dualP_involutive
#print axioms ReturnDuality.dualP_involutive_of_laws
#print axioms ReturnDuality.dualP_involutive_iff
#print axioms ReturnDuality.parameterDim_dualP
#print axioms ReturnDuality.dualP_shift
#print axioms ReturnDuality.dualP_add
#print axioms ReturnDuality.dualP_fixed
#print axioms ReturnDuality.RI_dual_involutive
#print axioms ReturnDuality.reflect_involutive
#print axioms ReturnDuality.reflect_fixed_iff
#print axioms ReturnDuality.funEq_reverse
#print axioms ReturnDuality.invFactor_involutive
#print axioms ReturnDuality.funEq_factor_sq
#print axioms ReturnDuality.funEq_zero_factor
#print axioms ReturnDuality.epsForm_ne_zero
#print axioms ReturnDuality.invFactor_epsForm
#print axioms ReturnDuality.dual_involutive
#print axioms ReturnDuality.dualFamily_involutive
#print axioms ReturnDuality.par_dual_dual
#print axioms ReturnDuality.isEps_ne_zero
#print axioms ReturnDuality.nice_roundTrip
#print axioms ReturnDuality.nice_dual
#print axioms ReturnDuality.gam_mul_dual
#print axioms ReturnDuality.same_refl
#print axioms ReturnDuality.same_symm
#print axioms ReturnDuality.same_trans
#print axioms ReturnDuality.same_of_mem
#print axioms ReturnDuality.good_step
#print axioms ReturnDuality.good_exec
#print axioms ReturnDuality.step_split_iff
#print axioms ReturnDuality.step_ret_iff
#print axioms ReturnDuality.receipt_splitAt_self
#print axioms ReturnDuality.retAt_eq
#print axioms ReturnDuality.enabled_after_split
#print axioms ReturnDuality.closeAt_splitAt
#print axioms ReturnDuality.return_split_iff
#print axioms ReturnDuality.next_le_exec
#print axioms ReturnDuality.two_le_arity
#print axioms ReturnDuality.no_literal_return
#print axioms ReturnDuality.split_after_return_ne
#print axioms ReturnDuality.ret_fans_length
#print axioms ReturnDuality.ret_ne
#print axioms ReturnDuality.ret_not_twice
#print axioms ReturnDuality.ret_refuses
#print axioms ReturnDuality.Returns.length
#print axioms ReturnDuality.exec_append
#print axioms ReturnDuality.legal_append
#print axioms ReturnDuality.closeAt_congr
#print axioms ReturnDuality.release_same
#print axioms ReturnDuality.build_unwind
#print axioms ReturnDuality.funEqPair_twoSided
#print axioms ReturnDuality.retAt_spec
#print axioms ReturnDuality.returnPair_fwd
#print axioms ReturnDuality.returnPair_props
#print axioms ReturnDuality.countPair_twoSided
#print axioms ReturnDuality.count_of_same
#print axioms ReturnDuality.count_roundTrip
#print axioms ReturnDuality.no_intertwining
#print axioms ReturnDuality.retStep_descends
#print axioms ReturnDuality.chain_steps
#print axioms ReturnDuality.return_not_dualP
#print axioms ReturnDuality.return_not_reflect
#print axioms ReturnDuality.return_not_involution
#print axioms ReturnDuality.fixed_point_contrast
#print axioms ReturnDuality.swapLanes_involutive
#print axioms ReturnDuality.laneValue_swap
#print axioms ReturnDuality.encodeLane_injective
#print axioms ReturnDuality.swapLanes_dualP
#print axioms ReturnDuality.swapLanes_reflect
#print axioms ReturnDuality.equivariant_choice
#print axioms ReturnDuality.validRevStep_symm
#print axioms ReturnDuality.mem_closedSet
#print axioms ReturnDuality.ret_validRevStep
#print axioms ReturnDuality.return_narrower_than_pebbling
#print axioms ReturnDuality.step_not_symm
#print axioms ReturnDuality.toy_dualP
#print axioms ReturnDuality.bad_dualP
#print axioms ReturnDuality.fixtures_unwind
#print axioms ReturnDuality.fixture_owner_cycle
#print axioms ReturnDuality.fixture_lanes
