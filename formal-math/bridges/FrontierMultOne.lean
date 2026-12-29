import Results.AllFields.RestrictedTensorProducts.IsotypicModules
import Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import FanForestKnowsAt

/-!
# Frontier row 2: multiplicity one

gln side, imported unmodified:
* 'FlathDecomposition.Simple', 'Occurs', 'IsEquivariant₂', 'Joint', 'isotypic'
  (Results/AllFields/RestrictedTensorProducts), the algebra under 'Line.s_line'.
* 'RegularReciprocity.World.StrongMultiplicityOneLaw', a statement of strong multiplicity one.

gln side, transcribed because its import closure has about 68,000 modules:
* 'typed', 'Thin', 'Thin.line' from Results/AllFields/ArchimedeanWeights/MultiplicityOneAlgebra.lean.
'St_line' itself and the proof of strong multiplicity one are not imported.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace FrontierMultOne

open Module Filter
open MainClauses.ArithmeticGeometry.FlathDecomposition (Simple Occurs IsEquivariant₂ Joint isotypic)
open ShortestRouteBridge
open FanForestKnowsAt

/-! ## 1. The shared abstract statement -/

section Abstract
variable {X O : Type*}

/-- Rigidity: inside the class C, agreement forces sameness. -/
def Rigid (C : X → Prop) (agree same : X → X → Prop) : Prop :=
  ∀ x y, C x → C y → agree x y → same x y

/-- Agreement of an observation. -/
def AgreeOn (obs : X → O) (x y : X) : Prop := obs x = obs y

/-- One generator: every member of C reaches every other. This is the shape of 'St_line'. -/
def OneOrbit (C : X → Prop) (reach : X → X → Prop) : Prop := Rigid C (fun _ _ => True) reach

theorem Rigid.mono {C C' : X → Prop} {a a' s s' : X → X → Prop} (h : Rigid C a s)
    (hC : ∀ x, C' x → C x) (hag : ∀ x y, a' x y → a x y) (hs : ∀ x y, s x y → s' x y) :
    Rigid C' a' s' := fun x y hx hy hxy => hs x y (h x y (hC x hx) (hC y hy) (hag x y hxy))

theorem not_rigid {C : X → Prop} {a s : X → X → Prop} {x y : X}
    (hx : C x) (hy : C y) (ha : a x y) (hs : ¬ s x y) : ¬ Rigid C a s := fun h => hs (h x y hx hy ha)

theorem rigid_iff_factorsThrough (obs : X → O) :
    Rigid (fun _ => True) (AgreeOn obs) Eq ↔ Function.FactorsThrough (id : X → X) obs :=
  ⟨fun h _ _ e => h _ _ trivial trivial e, fun h _ _ _ _ e => h e⟩

/-- Shared mechanism: a normal form computed from the observation gives rigidity. -/
theorem rigid_of_normalForm {C : X → Prop} {obs : X → O} {same : X → X → Prop}
    (hsame : Equivalence same) (nf : O → X) (h : ∀ x, C x → same x (nf (obs x))) :
    Rigid C (AgreeOn obs) same := fun x y hx hy e =>
  hsame.trans (h x hx) (hsame.symm (e ▸ h y hy))

/-- Conversely, rigidity up to equality yields a reconstruction map. -/
theorem exists_reconstruction [Nonempty X] {C : X → Prop} {obs : X → O}
    (h : Rigid C (AgreeOn obs) Eq) : ∃ nf : O → X, ∀ x, C x → nf (obs x) = x := by
  classical
  refine ⟨fun o => if ho : ∃ x, C x ∧ obs x = o then ho.choose else Classical.arbitrary X, fun x hx => ?_⟩
  have ho : ∃ y, C y ∧ obs y = obs x := ⟨x, hx, rfl⟩
  simp only [ho, ↓reduceDIte]
  exact h _ _ ho.choose_spec.1 hx ho.choose_spec.2

/-- Shared mechanism (the argument of 'Line.thin'): if every member of a class of functions
is propagated from its value at one probe g₀ by fixed maps, that value determines it. -/
theorem rigid_of_propagation {G A : Type*} {C : (G → A) → Prop} (g₀ : G) (τ : G → A → A)
    (h : ∀ f, C f → ∀ g, f g = τ g (f g₀)) : Rigid C (AgreeOn fun f => f g₀) Eq :=
  fun f f' hf hf' e => funext fun g => by
    rw [h f hf g, h f' hf' g, show f g₀ = f' g₀ from e]

/-- Agreement at all but finitely many places. -/
def AgreeAE {V A : Type*} (loc : X → V → A) (x y : X) : Prop := ∀ᶠ v in cofinite, loc x v = loc y v

/-- On finitely many places, almost-everywhere agreement says nothing, so cofinite rigidity
holds only when the whole class is one object up to sameness. -/
theorem rigid_ae_finite_iff {V A : Type*} [Finite V] (C : X → Prop) (loc : X → V → A)
    (same : X → X → Prop) : Rigid C (AgreeAE loc) same ↔ OneOrbit C same := by
  refine ⟨fun h x y hx hy _ => h x y hx hy ?_, fun h x y hx hy _ => h x y hx hy trivial⟩
  simp [AgreeAE, cofinite_eq_bot]

end Abstract

/-- Link to gln's KnowsAt: for a finite family, rigidity up to equality is knowing the object. -/
theorem rigid_iff_seenBy {S W : Type} [Fintype S] (obs : S → W) :
    Rigid (fun _ => True) (AgreeOn obs) Eq ↔ SeenBy obs (id : S → S) :=
  (rigid_iff_factorsThrough obs).trans seenBy_iff.symm

/-! ## 2. gln side: the line behind 'St_line' -/

section Line
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Transcribed from MultiplicityOneAlgebra.lean. -/
def typed (a : O → End ℂ X) (R : O → ℂ → Prop) : Submodule ℂ X where
  carrier := {x | ∀ o c, R o c → a o x = c • x}
  add_mem' p q o c r := by rw [map_add, p o c r, q o c r, smul_add]
  zero_mem' o c _ := by rw [map_zero, smul_zero]
  smul_mem' s x p o c r := by rw [map_smul, p o c r, smul_comm]

variable {a : O → End ℂ X} {b : O → End ℂ Y} {R : O → ℂ → Prop}

theorem typed_map {f : Y →ₗ[ℂ] X} (e : IsEquivariant₂ b a f) {y} (h : y ∈ typed b R) :
    f y ∈ typed a R := fun o c r => by rw [← e, h o c r, map_smul]

variable (a R) in
/-- Transcribed from MultiplicityOneAlgebra.lean. -/
def Thin : Prop := ∀ x ∈ typed a R, x ≠ 0 → ∃ N : Submodule ℂ X, (∀ o, ∀ u ∈ N, a o u ∈ N) ∧ x ∉ N ∧
  ∀ x' ∈ typed a R, ∃ c : ℂ, x' - c • x ∈ N

/-- Transcribed from MultiplicityOneAlgebra.lean, over gln's real 'Simple' and 'Occurs'. -/
theorem Thin.line (h : Thin a R) (s : Simple b) (oc : Occurs b a) :
    ∀ y ∈ typed b R, y ≠ 0 → ∀ y' ∈ typed b R, ∃ c : ℂ, y' = c • y := by
  obtain ⟨f, ne, e⟩ := oc
  have k (N : Submodule ℂ X) (st : ∀ o, ∀ u ∈ N, a o u ∈ N) (y) (n : f y ∉ N) (u) (m : f u ∈ N) : u = 0 :=
    (s.2 (N.comap f) fun o v q => show f (b o v) ∈ N from (e o v).symm ▸ st o _ q).elim
      (fun z => z.le m) fun z => (n (z.ge Submodule.mem_top)).elim
  intro y m n y' m'
  obtain ⟨y₀, n₀⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨N, st, o, l⟩ := h _ (typed_map e m) fun z => n (k ⊥ (by rintro o _ rfl; exact map_zero _) y₀ n₀ y z)
  obtain ⟨c, q⟩ := l _ (typed_map e m')
  exact ⟨c, sub_eq_zero.1 (k N st y o _ (by rwa [map_sub, map_smul]))⟩

/-- y lies on the line through x. -/
def OnLine (x y : X) : Prop := ∃ c : ℂ, y = c • x

/-- The local multiplicity one of 'Thin.line' as an instance of the shared statement. -/
theorem thin_oneOrbit (h : Thin a R) (s : Simple b) (oc : Occurs b a) :
    OneOrbit (fun y => y ∈ typed b R ∧ y ≠ 0) OnLine :=
  fun y y' hy hy' _ => h.line s oc y hy.1 hy.2 y' hy'.1

/-- The core of 'Line.thin': functions propagated multiplicatively from one probe. -/
def Propagated {G : Type} (g₀ : G) (c : G → ℂ) (f : G → ℂ) : Prop := ∀ g, f g = c g * f g₀

theorem propagated_rigid {G : Type} (g₀ : G) (c : G → ℂ) :
    Rigid (Propagated g₀ c) (AgreeOn fun f => f g₀) Eq :=
  rigid_of_propagation g₀ (fun g z => c g * z) fun _ h => h

theorem propagated_oneOrbit {G : Type} (g₀ : G) (c : G → ℂ) :
    OneOrbit (fun f => Propagated g₀ c f ∧ f ≠ 0) OnLine := by
  rintro f f' ⟨hf, hne⟩ ⟨hf', -⟩ -
  have h0 : f g₀ ≠ 0 := fun z => hne (propagated_rigid g₀ c f 0 hf (fun g => by simp) (by simpa [AgreeOn] using z))
  refine ⟨f' g₀ / f g₀, funext fun g => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hf' g, hf g]
  field_simp

/-- With gln's real 'isotypic': inside a jointly simple module, a local line stays one line
exactly when the local component occurs in at most one copy. This is why 'St_line'
concludes membership in the span of finite translates rather than proportionality. -/
theorem isotypic_oneOrbit_iff {ι : Type} {Op : ι → Type} {A : ∀ i, Op i → End ℂ X} {i : ι}
    {B : Op i → End ℂ Y} {Q : Op i → ℂ → Prop} (J : Joint A) (s : Simple B) (oc : Occurs B (A i))
    {y : Y} (hy : y ∈ typed B Q) (hy0 : y ≠ 0) (hline : ∀ y' ∈ typed B Q, OnLine y y') :
    ∃ (K : Type) (E : X ≃ₗ[ℂ] (K →₀ Y)), (∀ o x j, E (A i o x) j = B o (E x j)) ∧
      (OneOrbit (fun x => x ∈ typed (A i) Q ∧ x ≠ 0) OnLine ↔ Subsingleton K) := by
  classical
  obtain ⟨K, E, hE⟩ := isotypic ι X Y Op A i B J s oc
  refine ⟨K, E, hE, fun h => ⟨fun j j' => ?_⟩, fun hK => ?_⟩
  · by_contra hne
    have mem1 : ∀ j, E.symm (Finsupp.single j y) ∈ typed (A i) Q ∧ E.symm (Finsupp.single j y) ≠ 0 := fun j => by
      refine ⟨fun o c r => E.injective (Finsupp.ext fun l => ?_), by simpa using hy0⟩
      rw [hE, map_smul, E.apply_symm_apply, Finsupp.smul_apply]
      by_cases hl : j = l
      · subst hl; simpa using hy o c r
      · simp [Finsupp.single_eq_of_ne (Ne.symm hl)]
    obtain ⟨c, hc⟩ := h _ _ (mem1 j) (mem1 j') trivial
    have := congrArg (fun x => E x j') hc
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)] at this
    exact hy0 this
  · have t : ∀ x ∈ typed (A i) Q, ∀ j, E x j ∈ typed B Q := fun x m j =>
      typed_map (f := Finsupp.lapply j ∘ₗ E.toLinearMap) (fun o x => hE o x j) m
    rintro x x' ⟨hx, hx0⟩ ⟨hx', -⟩ -
    obtain ⟨j, hj⟩ : ∃ j, E x j ≠ 0 := by
      by_contra hn; push Not at hn
      exact hx0 (E.map_eq_zero_iff.1 (Finsupp.ext hn))
    obtain ⟨c, hc⟩ := hline _ (t x hx j)
    obtain ⟨d, hd⟩ := hline _ (t x' hx' j)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hj hc
    refine ⟨d / c, E.injective (Finsupp.ext fun j' => ?_)⟩
    rw [Subsingleton.elim j' j, map_smul, Finsupp.smul_apply, hd, hc, smul_smul, div_mul_cancel₀ _ hc0]

/-- Two copies really do break the line. -/
theorem two_copies_not_oneOrbit :
    ¬ OneOrbit (fun x : ℂ × ℂ => x ∈ typed (fun _ : Unit => (1 : End ℂ (ℂ × ℂ))) (fun _ c => c = 1) ∧ x ≠ 0) OnLine := by
  refine not_rigid (x := (1, 0)) (y := (0, 1)) ⟨?_, by simp⟩ ⟨?_, by simp⟩ trivial ?_
  · rintro o c rfl; simp
  · rintro o c rfl; simp
  · rintro ⟨c, hc⟩; simp [Prod.ext_iff] at hc

/-- The shape of 'St_line': inside a class, any nonzero member generates every other
through the span of its translates. -/
def SpanShape {T : Type} (C : X → Prop) (tr : T → X → X) : Prop :=
  ∀ x y, C x → C y → x ≠ 0 → y ∈ Submodule.span ℂ (Set.range fun t => tr t x)

theorem spanShape_iff {T : Type} (C : X → Prop) (tr : T → X → X) :
    SpanShape C tr ↔ Rigid C (fun x _ => x ≠ 0) (fun x y => y ∈ Submodule.span ℂ (Set.range fun t => tr t x)) :=
  ⟨fun h x y hx hy h0 => h x y hx hy h0, fun h x y hx hy h0 => h x y hx hy h0⟩

end Line

/-! ## 3. gln side: strong multiplicity one -/

open RegularReciprocity in
/-- gln's 'StrongMultiplicityOneLaw' is an instance of the shared statement. -/
theorem smo_iff_rigid (W : World) :
    W.StrongMultiplicityOneLaw ↔ ∀ k, Nice k →
      Rigid (fun _ : W.I k => True) (fun A B => AEv fun P => W.satI A P = W.satI B P) Eq :=
  ⟨fun h k hk A B _ _ e => h k hk A B e, fun h k hk A B e => h k hk A B trivial trivial e⟩

open RegularReciprocity in
/-- Under that law, agreement at every place also determines the object. -/
theorem smo_full {W : World} (h : W.StrongMultiplicityOneLaw) {k} (hk : Nice k) :
    Rigid (fun _ : W.I k => True) (AgreeOn fun A => W.satI A) Eq :=
  fun A B _ _ e => h k hk A B ⟨∅, fun P _ _ => congrFun e P⟩

/-! ## 4. Paper side -/

/-- When one T costs more than two D, the leaf count determines the cheapest word. -/
theorem cheapest_rigid {cD cT : ℝ} (hc : 2 * cD < cT) :
    Rigid (fun w => cost cD cT w ≤ cost cD cT (allD (gain w))) (AgreeOn leaves) Eq :=
  rigid_of_normalForm eq_equivalence (fun n => allD (n - 1)) fun w hw => by
    simpa [leaves, run] using allD_unique hc w hw

/-- A word of minimal length for its leaf count (Theorem 1). -/
def Shortest (w : Word) : Prop := w.length ≤ halfCeil (gain w)

theorem shortest_perm_greedy {w : Word} (h : Shortest w) : w.Perm (greedy (gain w)) := by
  have h1 := gain_eq w
  have h2 := length_eq w
  unfold Shortest halfCeil at h
  have hT : nT w = gain w / 2 := by omega
  have hD : nD w = gain w % 2 := by omega
  have := perm_canonical w
  rwa [hT, hD] at this

/-- Theorem 1: the leaf count determines a shortest word up to reordering. -/
theorem shortest_rigid_perm : Rigid Shortest (AgreeOn leaves) List.Perm :=
  rigid_of_normalForm ⟨List.Perm.refl, List.Perm.symm, List.Perm.trans⟩ (fun n => greedy (n - 1))
    fun w hw => by simpa [leaves, run] using shortest_perm_greedy hw

/-- But not up to equality: TD and DT are both shortest for 4. -/
theorem shortest_not_rigid_eq : ¬ Rigid Shortest (AgreeOn leaves) Eq :=
  not_rigid (x := [.T, .D]) (y := [.D, .T]) (by unfold Shortest; decide) (by unfold Shortest; decide) rfl (by decide)

/-- Among the canonical witnesses T^q D^r, the count determines the word exactly. -/
theorem canonical_rigid : Rigid (fun w => w = greedy (gain w)) (AgreeOn leaves) Eq :=
  rigid_of_normalForm eq_equivalence (fun n => greedy (n - 1)) fun w hw => by simpa [leaves, run] using hw

/-- Without the minimality restriction, the count does not determine even the multiset of moves. -/
theorem count_not_rigid_perm : ¬ Rigid (fun _ : Word => True) (AgreeOn leaves) List.Perm :=
  not_rigid (x := [.T]) (y := [.D, .D]) trivial trivial rfl (by decide)

/-- One receipt per source in every reachable forest. -/
theorem receipt_rigid (k : ℕ) (ms : List Move) :
    Rigid (fun r => r ∈ (exec (seeds k) ms).fans) (AgreeOn Prod.fst) Eq := by
  rintro ⟨v, D⟩ ⟨v', D'⟩ h h' e
  obtain rfl : v = v' := e
  have h1 := (receipt_iff_mem (oneReceipt_exec k ms)).2 h
  have h2 := (receipt_iff_mem (oneReceipt_exec k ms)).2 h'
  rw [h1] at h2; cases h2; rfl

/-- One parent per child in every reachable forest. -/
theorem parent_rigid (k : ℕ) (ms : List Move) (c : Addr) :
    OneOrbit (fun r : Addr × List Addr => r ∈ (exec (seeds k) ms).fans ∧ c ∈ r.2) (AgreeOn Prod.fst) :=
  fun r r' hr hr' _ => (wf_exec (wf_seeds k) ms).one_parent r hr.1 r' hr'.1 c hr.2 hr'.2

/-- gfy's trajectory determines the wire history. -/
theorem trajectory_rigid :
    Rigid (fun _ => True) (AgreeOn ReadoutHistoryBridge.forwardTrajectory) Eq :=
  fun _ _ _ _ e => ReadoutHistoryBridge.forwardTrajectory_injective e

/-- The records at the source and its exits determine the Return guard. -/
theorem guard_rigid (v : Addr) (C : List Addr) :
    Rigid (fun _ : Forest => True) (fun f g => ∀ c, c = v ∨ c ∈ C → recAt f c = recAt g c)
      (AgreeOn fun f => enabled f v C) :=
  fun _ _ _ _ h => enabled_congr (h v (Or.inl rfl)) fun c hc => h c (Or.inr hc)

/-! ## 5. Where the two sides part -/

/-- Forests reachable from k seeds. -/
def Reachable (k : ℕ) (f : Forest) : Prop := ∃ ms, exec (seeds k) ms = f

/-- The fan data stored at an address: liveness and receipt. -/
def fanData (f : Forest) (c : Addr) : Bool × Option (List Addr) := (mem c f.live, receipt f c)

theorem fanData_beyond {f : Forest} (h : WF f) {c : Addr} (hc : f.next ≤ c) : fanData f c = (false, none) := by
  have h1 : c ∉ f.live := fun m => absurd (h.live_lt c m) (not_lt.2 hc)
  have h2 : receipt f c = none := lookup_eq_none_iff.2 fun r hr e => absurd (e ▸ h.src_lt r hr) (not_lt.2 hc)
  simp [fanData, mem, h1, h2]

/-- Separation 1: any two well-formed forests agree at all but finitely many addresses. -/
theorem forests_agreeAE {f g : Forest} (hf : WF f) (hg : WF g) : AgreeAE fanData f g := by
  refine eventually_cofinite.2 ((Set.finite_lt_nat (max f.next g.next)).subset fun c hc => ?_)
  by_contra hn
  have hn : max f.next g.next ≤ c := not_lt.1 hn
  exact hc ((fanData_beyond hf (le_of_max_le_left hn)).trans (fanData_beyond hg (le_of_max_le_right hn)).symm)

/-- So the cofinite form of strong multiplicity one fails for forests, even for the count. -/
theorem forests_not_rigid_ae : ¬ Rigid (Reachable 1) (AgreeAE fanData) (AgreeOn count) :=
  not_rigid (x := exec (seeds 1) []) (y := exec (seeds 1) [D_ 0]) ⟨[], rfl⟩ ⟨[D_ 0], rfl⟩
    (forests_agreeAE (wf_exec (wf_seeds 1) []) (wf_exec (wf_seeds 1) [D_ 0])) (by unfold AgreeOn; decide)

/-- Separation 2: the finite analogue, tolerating the loss of any one address, also fails.
For any enabled fan, hiding one exit can hide a hold. -/
theorem guard_not_rigid_drop_one {f : Forest} {v c : Addr} {C : List Addr}
    (h : enabled f v C = true) (hc : c ∈ C) :
    ¬ Rigid (fun g => g = f ∨ g = hold f c) (fun g g' => ∀ d, d ≠ c → recAt g d = recAt g' d)
      (AgreeOn fun g => enabled g v C) :=
  not_rigid (x := f) (y := hold f c) (Or.inl rfl) (Or.inr rfl) (fun _ hd => (recAt_hold_ne f hd).symm)
    (by simp [AgreeOn, h, enabled_hold h hc])

/-- Separation 3: dropping one interior point of a trajectory loses the order of two moves. -/
theorem trajectory_drop_one :
    (ReadoutHistoryBridge.forwardTrajectory [.D, .T]).tail = (ReadoutHistoryBridge.forwardTrajectory [.T, .D]).tail ∧
    ¬ Rigid (fun _ => True) (AgreeOn fun w => (ReadoutHistoryBridge.forwardTrajectory w).tail) Eq := by
  have e : (ReadoutHistoryBridge.forwardTrajectory [.D, .T]).tail =
      (ReadoutHistoryBridge.forwardTrajectory [.T, .D]).tail := by decide
  exact ⟨e, not_rigid trivial trivial e (by decide)⟩

/-- Separation 4: on a line, distinct vectors are identified up to scale. Rigidity up to
equality fails for the same class that is one orbit up to scale. -/
theorem line_not_rigid_eq {G : Type} (g₀ : G) (c : G → ℂ) (hc : c g₀ = 1) :
    OneOrbit (fun f => Propagated g₀ c f ∧ f ≠ 0) OnLine ∧
      ¬ OneOrbit (fun f => Propagated g₀ c f ∧ f ≠ 0) Eq := by
  refine ⟨propagated_oneOrbit g₀ c, not_rigid (x := c) (y := fun g => 2 * c g) ⟨fun g => by simp [hc], ?_⟩
    ⟨fun g => by simp [hc]; ring, ?_⟩ trivial fun e => ?_⟩
  · intro e; simpa [hc] using congrFun e g₀
  · intro e; simpa [hc] using congrFun e g₀
  · have := congrFun e g₀; norm_num [hc] at this

/-- Separation 5 (§03): two forests with six leaves and different receipts. -/
theorem count_not_rigid_forest :
    ¬ Rigid (Reachable 1) (AgreeOn count) (AgreeOn fun f => receipt f 0) :=
  not_rigid (x := prod23) (y := prod32) ⟨_, rfl⟩ ⟨_, rfl⟩ (by unfold AgreeOn; decide) (by unfold AgreeOn; decide)

end FrontierMultOne

#print axioms FrontierMultOne.Rigid.mono
#print axioms FrontierMultOne.not_rigid
#print axioms FrontierMultOne.rigid_iff_factorsThrough
#print axioms FrontierMultOne.rigid_of_normalForm
#print axioms FrontierMultOne.exists_reconstruction
#print axioms FrontierMultOne.rigid_of_propagation
#print axioms FrontierMultOne.rigid_ae_finite_iff
#print axioms FrontierMultOne.rigid_iff_seenBy
#print axioms FrontierMultOne.typed_map
#print axioms FrontierMultOne.Thin.line
#print axioms FrontierMultOne.thin_oneOrbit
#print axioms FrontierMultOne.propagated_rigid
#print axioms FrontierMultOne.propagated_oneOrbit
#print axioms FrontierMultOne.isotypic_oneOrbit_iff
#print axioms FrontierMultOne.two_copies_not_oneOrbit
#print axioms FrontierMultOne.spanShape_iff
#print axioms FrontierMultOne.smo_iff_rigid
#print axioms FrontierMultOne.smo_full
#print axioms FrontierMultOne.cheapest_rigid
#print axioms FrontierMultOne.shortest_perm_greedy
#print axioms FrontierMultOne.shortest_rigid_perm
#print axioms FrontierMultOne.shortest_not_rigid_eq
#print axioms FrontierMultOne.canonical_rigid
#print axioms FrontierMultOne.count_not_rigid_perm
#print axioms FrontierMultOne.receipt_rigid
#print axioms FrontierMultOne.parent_rigid
#print axioms FrontierMultOne.trajectory_rigid
#print axioms FrontierMultOne.guard_rigid
#print axioms FrontierMultOne.fanData_beyond
#print axioms FrontierMultOne.forests_agreeAE
#print axioms FrontierMultOne.forests_not_rigid_ae
#print axioms FrontierMultOne.guard_not_rigid_drop_one
#print axioms FrontierMultOne.trajectory_drop_one
#print axioms FrontierMultOne.line_not_rigid_eq
#print axioms FrontierMultOne.count_not_rigid_forest
