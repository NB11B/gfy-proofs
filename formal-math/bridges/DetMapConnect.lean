import DeterminationMap

/-!
# Connecting the isolated domains of the determination map

The user's root assumption, "all of math is connected", is treated here as a hypothesis
about this map and never as evidence.

An encoding is a map e : H → H'. A correspondence between a node A of H and a node B of H'
is faithful when B ∘ e and A have the same kernel (Corr). Then an arrow of H' pulls back
to H (pull) and a non-arrow of H pushes forward to H' (push).

Criterion. The formal gate is a faithful correspondence of a non-constant node. Section 0
proves that no purely extensional test suffices: loose correspondences, injections and
even exact agreements can be manufactured. So an edge is counted only if, in addition, e
is fixed by the meaning of the objects: an execution, serialization or evaluation of
them, or a construction whose image provably realizes their defining content. That second
condition is a judgment of Grok Bot, recorded per edge in model-of-math/detmap-connect.md.

Tiers: C = counted total edge; R = counted edge on a restricted subdomain; W = proved but
weak or conflicting, not counted; I = indexed relation through one fixed spectrum, which
is not a map between domains.

All encodings, the dyadic reading of plans and the tiers are Grok Bot's modeling choices.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DetMapConnect
open DeterminationMap

/-! ## 0. Correspondence, transfer and the criterion -/

section Core
variable {H H' O P O' P' : Type}

/-- A node that takes at least two values. -/
def Varies (A : H → O) : Prop := ∃ x y, A x ≠ A y

/-- Correspondence in the loose sense: the target node read through e is a function of
the source node. -/
def Carries (e : H → H') (A : H → O) (B : H' → P) : Prop := Det A (B ∘ e)

/-- Faithful correspondence: through e the two nodes have the same kernel. -/
def Corr (e : H → H') (A : H → O) (B : H' → P) : Prop := Same A (B ∘ e)

theorem corr_eq {e : H → H'} {A : H → O} {B : H' → O} (h : ∀ x, B (e x) = A x) : Corr e A B :=
  ⟨fun x y hxy => by simp only [Function.comp, h, hxy], fun x y hxy => by simpa [Function.comp, h] using hxy⟩

/-- A correspondence through a decoder that is injective on the values A takes. -/
theorem corr_of {e : H → H'} {A : H → O} {B : H' → P} (g : O → P) (h : ∀ x, B (e x) = g (A x))
    (hg : ∀ x y, g (A x) = g (A y) → A x = A y) : Corr e A B :=
  ⟨fun x y hxy => by simp only [Function.comp, h, hxy],
   fun x y hxy => hg x y (by simpa [Function.comp, h] using hxy)⟩

theorem corr_inj {e : H → H'} {A : H → O} {B : H' → P} (hA : Function.Injective A)
    (hB : Function.Injective (B ∘ e)) : Corr e A B :=
  ⟨fun _ _ h => by rw [hA h], fun _ _ h => by rw [hB h]⟩

/-- Transfer of an arrow from the target domain back to the source domain. -/
theorem pull {e : H → H'} {A : H → O} {B : H → P} {A' : H' → O'} {B' : H' → P'}
    (hA : Corr e A A') (hB : Corr e B B') (h : Det A' B') : Det A B :=
  det_trans hA.1 (det_trans (det_restrict e h) hB.2)

/-- Transfer of a non-arrow from the source domain forward to the target domain. -/
theorem push {e : H → H'} {A : H → O} {B : H → P} {A' : H' → O'} {B' : H' → P'}
    (hA : Corr e A A') (hB : Corr e B B') (h : ¬ Det A B) : ¬ Det A' B' :=
  fun d => h (pull hA hB d)

/-- The formal gate: a faithful correspondence of a non-constant node. -/
def Gate (e : H → H') (A : H → O) (B : H' → P) : Prop := Corr e A B ∧ Varies A

theorem gate_not_const {e : H → H'} {A : H → O} {B : H' → P} (h : Gate e A B) : Varies e :=
  let ⟨x, y, hxy⟩ := h.2; ⟨x, y, fun e' => hxy (h.1.2 x y (congrArg B e'))⟩

theorem const_fails_gate (c : H') (A : H → O) (B : H' → P) : ¬ Gate (fun _ => c) A B :=
  fun h => let ⟨_, _, hxy⟩ := gate_not_const h; hxy rfl

/-- The loose criterion is empty: whenever A and B both vary, some map carries A to B with
a varying image. -/
theorem loose_criterion_vacuous {A : H → O} {B : H' → P} (hA : Varies A) (hB : Varies B) :
    ∃ e : H → H', Carries e A B ∧ Varies (B ∘ e) := by
  classical
  obtain ⟨x, y, hxy⟩ := hA
  obtain ⟨u, v, huv⟩ := hB
  refine ⟨fun z => if A z = A x then u else v, fun z w h => by simp [Function.comp, h], x, y, ?_⟩
  simpa [Function.comp, Ne.symm hxy] using huv

/-- Even the faithful gate can be met by an arbitrary map, as soon as every value of A
occurs as a value of B. So the gate is necessary but not sufficient. -/
theorem gate_by_choice {A : H → O} {B : H' → O} (hA : Varies A) (h : ∀ x, ∃ u, B u = A x) :
    ∃ e : H → H', (∀ x, B (e x) = A x) ∧ Gate e A B :=
  ⟨fun x => (h x).choose, fun x => (h x).choose_spec,
   corr_eq fun x => (h x).choose_spec, hA⟩

/-- Injectivity alone is also cheap: every countable domain injects into every infinite one. -/
theorem injection_cheap [Countable H] [Infinite H'] : ∃ e : H → H', Function.Injective e := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat H
  exact ⟨fun x => Infinite.natEmbedding H' (f x), (Infinite.natEmbedding H').injective.comp hf⟩

/-- Generic obstruction: two faithful correspondences cannot coexist when the source has a
non-arrow where the target has an arrow. -/
theorem no_corr_of_mismatch {A : H → O} {B : H → P} {A' : H' → O'} {B' : H' → P'}
    (h : ¬ Det A B) (d : Det A' B') : ¬ ∃ e : H → H', Corr e A A' ∧ Corr e B B' :=
  fun ⟨_, hA, hB⟩ => h (pull hA hB d)

end Core

/-! ## 1. Donor plans as D/T words -/

open AssumedProduct (Plan)
open ShortestRouteBridge (Split Word)

/-- The splits of a plan in preorder: a binary node is D, a ternary node is T. -/
def planWord : Plan → Word
  | .unit => []
  | .two a b => .D :: (planWord a ++ planWord b)
  | .three a b c => .T :: (planWord a ++ planWord b ++ planWord c)

theorem planWord_length (p : Plan) : (planWord p).length = p.events := by
  induction p <;> simp [planWord, Plan.events, *] <;> omega

theorem planWord_gain (p : Plan) : ShortestRouteBridge.gain (planWord p) + 1 = p.size := by
  induction p with
  | unit => rfl
  | two a b iha ihb =>
    simp only [planWord, Plan.size, ShortestRouteBridge.gain, Split.gain, ShortestRouteBridge.gain_append]; omega
  | three a b c iha ihb ihc =>
    simp only [planWord, Plan.size, ShortestRouteBridge.gain, Split.gain, ShortestRouteBridge.gain_append]; omega

theorem nD_append (u v : Word) : ShortestRouteBridge.nD (u ++ v) = ShortestRouteBridge.nD u + ShortestRouteBridge.nD v := by
  have := ShortestRouteBridge.gain_eq (u ++ v); have := ShortestRouteBridge.length_eq (u ++ v)
  have := ShortestRouteBridge.gain_eq u; have := ShortestRouteBridge.length_eq u
  have := ShortestRouteBridge.gain_eq v; have := ShortestRouteBridge.length_eq v
  rw [ShortestRouteBridge.gain_append] at *; rw [List.length_append] at *; omega

/-- C1. Donor → Route. -/
def donorToRoute : Plan → Word := planWord

theorem donor_route_len (p : Plan) : Route.len (donorToRoute p) = Donor.events p := planWord_length p

theorem donor_route_leaves (p : Plan) : Route.leafN (donorToRoute p) = Donor.size p := by
  have := planWord_gain p
  change 1 + ShortestRouteBridge.gain (planWord p) = p.size; omega

theorem donor_route_dist (p : Plan) : Route.distN (donorToRoute p) = Donor.short p := by
  have := planWord_gain p
  change ShortestRouteBridge.halfCeil (ShortestRouteBridge.gain (planWord p)) =
    ShortestRouteBridge.halfCeil (p.size - 1)
  congr 1; omega

theorem donor_route_corr :
    Corr donorToRoute Donor.events Route.len ∧ Corr donorToRoute Donor.size Route.leafN ∧
      Corr donorToRoute Donor.short Route.distN :=
  ⟨corr_eq donor_route_len, corr_eq donor_route_leaves, corr_eq donor_route_dist⟩

theorem donor_route_gate : Gate donorToRoute Donor.size Route.leafN :=
  ⟨donor_route_corr.2.1, .unit, Plan.bin, by decide⟩

theorem donorToRoute_not_inj : ¬ Function.Injective donorToRoute := fun h =>
  absurd (@h (.two (.two .unit .unit) .unit) (.two .unit (.two .unit .unit)) rfl) (by decide)

/-- Transferred: size → short comes back from Route; size ↛ events goes forward. -/
theorem donor_route_transfer :
    Det Donor.size Donor.short ∧ ¬ Det Route.leafN Route.len :=
  ⟨pull donor_route_corr.2.1 donor_route_corr.2.2 (det_trans Route.arrow_leafN_gainN Route.arrow_gainN_distN),
   push donor_route_corr.2.1 donor_route_corr.1 (not_det_of_pair _ _ Donor.sep_size_events.1 Donor.sep_size_events.2)⟩

/-! ## 2. Freeze constructions -/

open ReadoutHistoryBridge (Weight3 TernaryOwner Vec4)

/-- Height of a plan. -/
def height : Plan → ℕ
  | .unit => 0
  | .two a b => max (height a) (height b) + 1
  | .three a b c => max (max (height a) (height b)) (height c) + 1

/-- Dyadic numerators of the leaves, left to right, over the denominator 2^k. Each binary
split halves the mass. (Ternary nodes are outside this reading and get no leaves.) -/
def dyadic : Plan → ℕ → List ℕ
  | .unit, k => [2 ^ k]
  | .two a b, k => dyadic a (k - 1) ++ dyadic b (k - 1)
  | .three _ _ _, _ => []

/-- The construction record read off a three-leaf plan. For a binary nesting the three
leaves are a, b, c. For a single ternary split the first two leaves go to a and the third
to b, which is the grouping gfy's (2, 1, 0)/3 requires. -/
def conOfPlan (p : Plan) : Freeze.Con :=
  match p with
  | .three .unit .unit .unit => ⟨⟨2, 1, 0, 3⟩, 0, .exactThirds 2 1 0, 0, 1, 0, 0⟩
  | _ =>
    let w := dyadic p (height p)
    ⟨⟨w.getD 0 0, w.getD 1 0, w.getD 2 0, 2 ^ height p⟩, height p, .none,
      ShortestRouteBridge.nD (planWord p), ShortestRouteBridge.nT (planWord p), 0, 0⟩

/-- C2. Freeze → Donor: B(B(a,b),c), B(a,B(b,c)), the depth-1 unfolding B(a,B(x,b)), and
one T split. -/
def freezeToDonor : Fin 4 → Plan
  | 0 => .two (.two .unit .unit) .unit
  | 1 => .two .unit (.two .unit .unit)
  | 2 => .two .unit (.two .unit .unit)
  | 3 => .three .unit .unit .unit

/-- The record recomputed from the plan is gfy's record. -/
theorem freeze_donor_record : ∀ i, conOfPlan (freezeToDonor i) = Freeze.whole i := by decide

theorem freeze_donor_events : ∀ i, Donor.events (freezeToDonor i) =
    (Freeze.counts i).1 + (Freeze.counts i).2.1 := by decide

theorem freeze_donor_corr :
    Corr freezeToDonor Freeze.whole Donor.plan ∧ Corr freezeToDonor Freeze.counts Donor.events :=
  ⟨⟨fun x y h => by revert h; revert x y; decide,
    fun x y h => by simp only [Function.comp, Donor.plan, id] at h; rw [← freeze_donor_record x, ← freeze_donor_record y, h]⟩,
   corr_of (fun c => c.1 + c.2.1) freeze_donor_events (by decide)⟩

theorem freeze_donor_gate : Gate freezeToDonor Freeze.counts Donor.events :=
  ⟨freeze_donor_corr.2, 0, 3, by decide⟩

/-- Not injective on the four names, because cRightNest and cUnfinishedD1 are one record. -/
theorem freezeToDonor_not_inj : ¬ Function.Injective freezeToDonor ∧ Freeze.whole 1 = Freeze.whole 2 :=
  ⟨fun h => absurd (@h 1 2 rfl) (by decide), rfl⟩

/-- Donor.size is constant on the image, so it carries nothing. -/
theorem freeze_donor_size_const : ∀ i, Donor.size (freezeToDonor i) = 3 := by decide

theorem freeze_donor_transfer : Det Freeze.whole Freeze.counts :=
  pull freeze_donor_corr.1 freeze_donor_corr.2 Donor.arrow_plan_events

/-- C2 then C1 (derived). Freeze → Route: the splits of the same plans. -/
def freezeToRoute (i : Fin 4) : Word := planWord (freezeToDonor i)

theorem freeze_route_counts : ∀ i, Route.counts (freezeToRoute i) =
    ((Freeze.counts i).1, (Freeze.counts i).2.1) ∧ (Freeze.counts i).2.2 = (0, 0) := by decide

theorem freeze_route_corr : Corr freezeToRoute Freeze.counts Route.counts :=
  corr_of (fun c => (c.1, c.2.1)) (fun i => (freeze_route_counts i).1) (by decide)

theorem freeze_route_gate : Gate freezeToRoute Freeze.counts Route.counts :=
  ⟨freeze_route_corr, 0, 3, by decide⟩

theorem freezeToRoute_not_inj : ¬ Function.Injective freezeToRoute := fun h => absurd (@h 0 1 rfl) (by decide)

/-- Obstruction: no map into Route keeps the counts exactly and the centroid faithfully. -/
theorem freeze_route_obstruction : ¬ ∃ e : Fin 4 → Word,
    (∀ i, Route.counts (e i) = ((Freeze.counts i).1, (Freeze.counts i).2.1)) ∧
      Corr e Freeze.centroid Route.word := by
  rintro ⟨e, hc, hw⟩
  have key : ∀ w : Word, Route.counts w = (2, 0) → w = [.D, .D] := by
    intro w h
    simp only [Route.counts, Prod.mk.injEq] at h
    have hl := ShortestRouteBridge.length_eq w
    rw [h.1, h.2] at hl
    match w, hl, h with
    | [.D, .D], _, _ => rfl
    | [.D, .T], _, h | [.T, .D], _, h | [.T, .T], _, h => simp [ShortestRouteBridge.nD] at h
  have e0 := key _ (hc 0); have e1 := key _ (hc 1)
  exact absurd (hw.2 0 1 (e0.trans e1.symm)) (by decide)

/-- W1. Freeze → Wire, following the comments on gfy's dyadicCentroidOfWire. -/
def freezeToWire : Fin 4 → Wire.Hist
  | 0 => [.D, .B]
  | 1 => [.B, .D]
  | 2 => [.B, .D]
  | 3 => [.T]

theorem freeze_wire_agree : ∀ i, Wire.centroid (freezeToWire i) = Freeze.centroid i ∧
    Wire.owner (freezeToWire i) = Freeze.owner i ∧ Wire.ratio (freezeToWire i) = Freeze.ratio i := by decide

theorem freeze_wire_corr : Corr freezeToWire Freeze.centroid Wire.centroid ∧
    Corr freezeToWire Freeze.owner Wire.owner ∧ Corr freezeToWire Freeze.ratio Wire.ratio :=
  ⟨corr_eq fun i => (freeze_wire_agree i).1, corr_eq fun i => (freeze_wire_agree i).2.1,
   corr_eq fun i => (freeze_wire_agree i).2.2⟩

theorem freeze_wire_gate : Gate freezeToWire Freeze.centroid Wire.centroid :=
  ⟨freeze_wire_corr.1, 0, 1, by decide⟩

theorem freeze_wire_transfer : Det Freeze.centroid Freeze.owner ∧
    ¬ Det Wire.owner Wire.ratio ∧ ¬ Det Wire.ratio Wire.owner :=
  ⟨pull freeze_wire_corr.1 freeze_wire_corr.2.1 Wire.arrow_centroid_owner,
   push freeze_wire_corr.2.1 freeze_wire_corr.2.2 (not_det_of_pair _ _ Freeze.sep_owner_ratio.1 Freeze.sep_owner_ratio.2),
   push freeze_wire_corr.2.2 freeze_wire_corr.2.1 (not_det_of_pair _ _ Freeze.sep_ratio_owner.1 Freeze.sep_ratio_owner.2)⟩

def vecOf (c : ℕ × ℕ × ℕ × ℕ) : Vec4 := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- The same map contradicts gfy's counts: (2,0,0,0) against (1,0,1,0). -/
theorem freeze_wire_counts_conflict : Wire.counts (freezeToWire 0) = ⟨1, 0, 1, 0⟩ ∧
    vecOf (Freeze.counts 0) = ⟨2, 0, 0, 0⟩ := by decide

/-- Obstruction: no wire history has both the centroid and the counts of cLeftNest. -/
theorem freeze_wire_obstruction : ¬ ∃ w : Wire.Hist,
    Wire.centroid w = Freeze.centroid 0 ∧ Wire.counts w = vecOf (Freeze.counts 0) := by
  rintro ⟨w, hc, hn⟩
  change ReadoutHistoryBridge.dyadicCentroidOfWire w = _ at hc
  unfold ReadoutHistoryBridge.dyadicCentroidOfWire at hc
  split at hc <;> first | exact absurd hn (by decide) | exact absurd hc (by decide)

/-! ## 3. Unfinished thirds -/

/-- C3. Thirds → Donor: the finite unfolding of gfy's x = B(a, B(x, b)). -/
def thirdsToDonor : ℕ → Plan
  | 0 => .unit
  | n + 1 => .two .unit (.two (thirdsToDonor n) .unit)

theorem thirds_donor_events (n : ℕ) : Donor.events (thirdsToDonor n) = 2 * Thirds.depth n := by
  change (thirdsToDonor n).events = 2 * n
  induction n with
  | zero => rfl
  | succ n ih => simp only [thirdsToDonor, Plan.events, ih]; omega

theorem thirds_donor_size (n : ℕ) : Donor.size (thirdsToDonor n) = 2 * Thirds.depth n + 1 := by
  change (thirdsToDonor n).size = 2 * n + 1
  induction n with
  | zero => rfl
  | succ n ih => simp only [thirdsToDonor, Plan.size, ih]; omega

theorem thirds_donor_height (n : ℕ) : height (thirdsToDonor n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [thirdsToDonor, height, ih]; omega

/-- Sum the dyadic leaf numerators of the unfolding by role (a, b, u). -/
def roles : ℕ → List ℕ → ℕ × ℕ × ℕ
  | 0, w => (0, 0, w.getD 0 0)
  | n + 1, w =>
    let r := roles n ((w.drop 1).dropLast)
    (w.getD 0 0 + r.1, w.getLastD 0 + r.2.1, r.2.2)

theorem dyadic_thirds (n : ℕ) : dyadic (thirdsToDonor (n + 1)) (2 * (n + 1)) =
    2 ^ (2 * n + 1) :: (dyadic (thirdsToDonor n) (2 * n) ++ [2 ^ (2 * n)]) := by
  simp only [thirdsToDonor, dyadic]
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * n + 1 - 1 = 2 * n by omega]
  rfl

/-- The dyadic weights of the unfolded plan are gfy's state, and its denominator is den. -/
theorem thirds_donor_state (n : ℕ) :
    roles n (dyadic (thirdsToDonor n) (height (thirdsToDonor n))) =
      (Thirds.aN n, Thirds.bN n, Thirds.uN n) ∧ 2 ^ height (thirdsToDonor n) = Thirds.den n := by
  rw [thirds_donor_height]
  refine ⟨?_, by rw [pow_mul]; rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dyadic_thirds]
    simp only [roles, List.drop_succ_cons, List.drop_zero, List.dropLast_concat, ih,
      List.getD_cons_zero, List.getLastD_cons, List.getLastD_concat]
    have h1 := Thirds.inv n; have h2 := Thirds.inv (n + 1)
    simp only [Thirds.aN, Thirds.bN, Thirds.uN, Prod.mk.injEq] at *
    rw [pow_succ, pow_mul, show (2:ℕ) ^ 2 = 4 from rfl]
    rw [pow_succ] at h2
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem thirds_donor_freeze : thirdsToDonor 1 = freezeToDonor 2 ∧
    Freeze.centroid 2 = ⟨Thirds.aN 1, Thirds.bN 1, Thirds.uN 1, Thirds.den 1⟩ := ⟨rfl, rfl⟩

theorem thirdsToDonor_inj : Function.Injective thirdsToDonor := fun m n h => by
  have := congrArg Donor.events h
  simp only [thirds_donor_events, Thirds.depth, id] at this; omega

theorem thirds_donor_corr : Corr thirdsToDonor Thirds.depth Donor.events ∧
    Corr thirdsToDonor Thirds.den Donor.size :=
  ⟨corr_of (fun n => 2 * n) thirds_donor_events fun _ _ h => by omega,
   corr_inj (fun _ _ h => Thirds.den_inj h) fun m n h => by
     simp only [Function.comp, thirds_donor_size, Thirds.depth, id] at h; omega⟩

theorem thirds_donor_gate : Gate thirdsToDonor Thirds.depth Donor.events :=
  ⟨thirds_donor_corr.1, 0, 1, by decide⟩

/-- On the image the restriction creates events → size; nothing nontrivial transfers. -/
theorem thirds_donor_restriction : Det (Donor.events ∘ thirdsToDonor) (Donor.size ∘ thirdsToDonor) :=
  fun m n h => by
    change Donor.events _ = Donor.events _ at h
    change Donor.size _ = Donor.size _
    rw [thirds_donor_events, thirds_donor_events] at h
    rw [thirds_donor_size, thirds_donor_size]; omega

/-- W2. Thirds → DTX: two doublings per level. -/
def thirdsToDTX (n : ℕ) : DTX.XW := List.replicate (2 * n) .X

theorem exec_X (k a : ℕ) : ShortestRouteBlockers.exec a (List.replicate k .X) = a * 2 ^ k := by
  induction k generalizing a with
  | zero => simp [ShortestRouteBlockers.exec]
  | succ k ih => rw [List.replicate_succ, ShortestRouteBlockers.exec, ih]; simp [ShortestRouteBlockers.Move.app, pow_succ]; ring

theorem thirds_dtx_value (n : ℕ) : DTX.value (thirdsToDTX n) = Thirds.den n := by
  rw [DTX.value, thirdsToDTX, exec_X, one_mul, pow_mul]; rfl

theorem thirds_dtx_corr : Corr thirdsToDTX Thirds.den DTX.value := corr_eq thirds_dtx_value

theorem thirds_dtx_gate : Gate thirdsToDTX Thirds.den DTX.value := ⟨thirds_dtx_corr, 0, 1, by decide⟩

theorem thirdsToDTX_inj : Function.Injective thirdsToDTX := fun _ _ h =>
  Thirds.den_inj (thirds_dtx_corr.2 _ _ (congrArg DTX.value h))

/-- The step b ↦ 4b+1 is (X X D) only from 0; the DTX domain starts at 1. -/
def thirdsStepWord (n : ℕ) : DTX.XW := (List.replicate n [ShortestRouteBlockers.Move.X, .X, .D]).flatten

theorem thirds_step_from_zero (n : ℕ) : ShortestRouteBlockers.exec 0 (thirdsStepWord n) = Thirds.bN n := by
  have app : ∀ (u v : DTX.XW) (a : ℕ), ShortestRouteBlockers.exec a (u ++ v) =
      ShortestRouteBlockers.exec (ShortestRouteBlockers.exec a u) v := by
    intro u v a; induction u generalizing a <;> simp [ShortestRouteBlockers.exec, *]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [thirdsStepWord, List.replicate_succ', List.flatten_append, app, ← thirdsStepWord, ih]
    have h1 := Thirds.inv n; have h2 := Thirds.inv (n + 1)
    rw [pow_succ] at h2
    unfold Thirds.bN at *
    change 2 * (2 * (Prereg001Other.Thirds.state n).b) + 1 = _
    omega

/-- Obstruction: no DTX word started at 1 reaches b at depth 0. -/
theorem thirds_dtx_obstruction : ¬ ∃ e : ℕ → DTX.XW, ∀ n, DTX.value (e n) = Thirds.bN n := by
  rintro ⟨e, h⟩
  have mono : ∀ (w : DTX.XW) (a : ℕ), a ≤ ShortestRouteBlockers.exec a w := by
    intro w a
    induction w generalizing a with
    | nil => exact le_rfl
    | cons m w ih =>
      refine le_trans ?_ (ih (m.app a)); cases m <;> simp only [ShortestRouteBlockers.Move.app] <;> omega
  have := mono (e 0) 1
  have h0 : ShortestRouteBlockers.exec 1 (e 0) = 0 := h 0
  omega

/-- Obstruction: the four Freeze names cannot carry the depths. -/
theorem thirds_freeze_obstruction : ¬ ∃ e : ℕ → Fin 4, Corr e Thirds.depth Freeze.whole := by
  rintro ⟨e, h⟩
  have : Function.Injective e := fun m n hm => h.2 m n (congrArg Freeze.whole hm)
  exact not_injective_infinite_finite e this

/-! ## 4. Shadow forests -/

section Forests
open FanForestKnowsAt

/-- The move list of a split history, and its execution. -/
theorem splits_exec {f g : Forest} {w : Word} (h : Splits f w g) :
    ∃ ms, exec f ms = g ∧ legal f ms = true := by
  induction h with
  | nil f => exact ⟨[], rfl, rfl⟩
  | @cons f g s v w hv _ ih =>
    obtain ⟨ms, h1, h2⟩ := ih
    have hs : step f (.split s v) = some (splitAt f s v) := by simp [step, mem, hv]
    exact ⟨.split s v :: ms, by simp only [exec, hs, Option.getD_some, h1], by simp only [legal, hs, h2]⟩

theorem splits_append {f g k : Forest} {u v : Word} (h : Splits f u g) (h' : Splits g v k) :
    Splits f (u ++ v) k := by
  induction h with
  | nil => exact h'
  | cons hv _ ih => exact .cons hv (ih h')

/-- Executing a plan is a split history whose word is planWord. -/
theorem build_splits (p : Plan) : ∀ (f : Forest) (v : Addr), WF f → v ∈ f.live →
    Splits f (planWord p) (Prereg001Graph.build p f v) := by
  induction p with
  | unit => intro f v _ _; exact .nil f
  | two a b iha ihb =>
    intro f v hw hv
    have hw' := wf_splitAt hw .D hv
    have l0 := Prereg001Graph.live_splitAt_new f .D v (i := 0) (by decide)
    have A := Prereg001Graph.built a _ _ hw' l0
    have l1 := A.live _ (Prereg001Graph.live_splitAt_new f .D v (i := 1) (by decide)) (by simp)
    exact .cons hv (splits_append (iha _ _ hw' l0) (ihb _ _ A.wf l1))
  | three a b c iha ihb ihc =>
    intro f v hw hv
    have hw' := wf_splitAt hw .T hv
    have l0 := Prereg001Graph.live_splitAt_new f .T v (i := 0) (by decide)
    have A := Prereg001Graph.built a _ _ hw' l0
    have l1 := A.live _ (Prereg001Graph.live_splitAt_new f .T v (i := 1) (by decide)) (by simp)
    have B := Prereg001Graph.built b _ _ A.wf l1
    have l2 := B.live _ (A.live _ (Prereg001Graph.live_splitAt_new f .T v (i := 2) (by decide)) (by simp)) (by simp)
    exact .cons hv (splits_append (splits_append (iha _ _ hw' l0) (ihb _ _ A.wf l1)) (ihc _ _ B.wf l2))

theorem donor_splits (p : Plan) : Splits (seeds 1) (planWord p) (Prereg001Graph.donor p) :=
  build_splits p _ 0 (wf_seeds 1) (by decide)

theorem donor_count (p : Plan) : count (Prereg001Graph.donor p) = p.size :=
  (donor_splits p).count_eq.trans (donor_route_leaves p)

/-! ### Reading a plan back from any one-seed forest -/

/-- The plan stored below c. -/
def planBelow (f : Forest) : ℕ → Addr → Plan
  | 0, _ => .unit
  | k + 1, c => match receipt f c with
    | some [x, y] => .two (planBelow f k x) (planBelow f k y)
    | some [x, y, z] => .three (planBelow f k x) (planBelow f k y) (planBelow f k z)
    | _ => .unit

/-- All occurrences in the subtree below c. -/
def sub (f : Forest) : ℕ → Addr → List Addr
  | 0, _ => []
  | k + 1, c => match receipt f c with
    | none => [c]
    | some D => c :: D.flatMap (sub f k)

def Pres (f : Forest) (c : Addr) : Prop := c ∈ f.live ∨ ∃ r ∈ f.fans, r.1 = c

theorem pres_lt {f : Forest} (hw : WF f) {c : Addr} (h : Pres f c) : c < f.next := by
  rcases h with h | ⟨r, hr, rfl⟩
  · exact hw.live_lt c h
  · exact hw.src_lt r hr

theorem shape_cases {f : Forest} (hw : WF f) {c : Addr} {D : List Addr} (h : receipt f c = some D) :
    (∃ x y, D = [x, y]) ∨ ∃ x y z, D = [x, y, z] := by
  have := (hw.fan_shape _ (lookup_eq_some_mem h)).2
  match D, this with
  | [x, y], _ => exact Or.inl ⟨x, y, rfl⟩
  | [x, y, z], _ => exact Or.inr ⟨x, y, z, rfl⟩

theorem live_none {f : Forest} (hw : WF f) {c : Addr} (hc : Pres f c) (h : receipt f c = none) :
    c ∈ f.live := hc.resolve_right fun ⟨r, hm, e⟩ => lookup_eq_none_iff.1 h r hm e

theorem some_not_live {f : Forest} (hw : WF f) {c : Addr} {D : List Addr} (h : receipt f c = some D) :
    c ∉ f.live := hw.src_closed _ (lookup_eq_some_mem h)

theorem child_ge {f : Forest} (hw : WF f) {c d : Addr} {D : List Addr} (h : receipt f c = some D)
    (hd : d ∈ D) : c < d ∧ Pres f d :=
  ⟨(hw.child_gt _ (lookup_eq_some_mem h) d hd).1, hw.child_present _ (lookup_eq_some_mem h) d hd⟩

/-- The leaves of the subtree are exactly the size of the plan read there. -/
theorem sub_leaves {f : Forest} (hw : WF f) : ∀ k c, Pres f c → f.next < c + k →
    ((sub f k c).filter (fun d => mem d f.live)).length = (planBelow f k c).size := by
  intro k
  induction k with
  | zero => intro c hc hk; have := pres_lt hw hc; exact absurd hk (Nat.not_lt.2 this.le)
  | succ k ih =>
    intro c hc hk
    have ch : ∀ D d, receipt f c = some D → d ∈ D →
        ((sub f k d).filter (fun d => mem d f.live)).length = (planBelow f k d).size := by
      intro D d h hd; obtain ⟨h1, h2⟩ := child_ge hw h hd
      exact ih d h2 (by dsimp only [Addr] at *; omega)
    cases h : receipt f c with
    | none => simp [sub, planBelow, h, mem, live_none hw hc h, Plan.size]
    | some D =>
      have hn : mem c f.live = false := by simp [mem, some_not_live hw h]
      rcases shape_cases hw h with ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩
      · simp only [sub, planBelow, h, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.filter_cons, hn, Bool.false_eq_true, ite_false, List.filter_append, List.length_append, Plan.size]
        rw [ch _ x h (by simp), ch _ y h (by simp)]
      · simp only [sub, planBelow, h, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.filter_cons, hn, Bool.false_eq_true, ite_false, List.filter_append, List.length_append, Plan.size]
        rw [ch _ x h (by simp), ch _ y h (by simp), ch _ z h (by simp)]; omega

/-- d lies in the subtree of c. -/
inductive Desc (f : Forest) (c : Addr) : Addr → Prop
  | refl : Desc f c c
  | step {x y : Addr} {D : List Addr} : Desc f c x → receipt f x = some D → y ∈ D → Desc f c y

theorem Desc.trans {f : Forest} {c d e : Addr} (h : Desc f c d) (h' : Desc f d e) : Desc f c e := by
  induction h' with
  | refl => exact h
  | step _ hr hy ih => exact .step ih hr hy

theorem Desc.le {f : Forest} (hw : WF f) {c d : Addr} (h : Desc f c d) : c ≤ d := by
  induction h with
  | refl => exact le_rfl
  | step _ hr hy ih => exact le_trans ih (child_ge hw hr hy).1.le

theorem Desc.first {f : Forest} {c d : Addr} (h : Desc f c d) :
    c = d ∨ ∃ D x, receipt f c = some D ∧ x ∈ D ∧ Desc f x d := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hr hy ih =>
    rcases ih with rfl | ⟨D, x, h1, h2, h3⟩
    · exact Or.inr ⟨_, _, hr, hy, .refl⟩
    · exact Or.inr ⟨D, x, h1, h2, .step h3 hr hy⟩

theorem desc_disjoint {f : Forest} (hw : WF f) {c x y d : Addr} {D : List Addr}
    (h : receipt f c = some D) (hx : x ∈ D) (hy : y ∈ D) (h1 : Desc f x d) (h2 : Desc f y d) : x = y := by
  have par : ∀ {u v w D E}, receipt f u = some D → w ∈ D → receipt f v = some E → w ∈ E → u = v :=
    fun a b a' b' => hw.one_parent _ (lookup_eq_some_mem a) _ (lookup_eq_some_mem a') _ b b'
  induction h1 with
  | refl =>
    cases h2 with
    | refl => rfl
    | step h3 hr hw' =>
      obtain rfl := par h hx hr hw'
      have := h3.le hw; have := (child_ge hw h hy).1; dsimp only [Addr] at *; omega
  | step h3 hr hw' ih =>
    cases h2 with
    | refl =>
      obtain rfl := par h hy hr hw'
      have := h3.le hw; have := (child_ge hw h hx).1; dsimp only [Addr] at *; omega
    | step h4 hr' hw'' =>
      obtain rfl := par hr hw' hr' hw''
      exact ih h4

theorem mem_sub {f : Forest} (hw : WF f) : ∀ k c d, Pres f c → f.next < c + k →
    (d ∈ sub f k c ↔ Desc f c d) := by
  intro k
  induction k with
  | zero => intro c d hc hk; have := pres_lt hw hc; exact absurd hk (Nat.not_lt.2 this.le)
  | succ k ih =>
    intro c d hc hk
    cases h : receipt f c with
    | none =>
      simp only [sub, h, List.mem_singleton]
      refine ⟨fun e => e ▸ .refl, fun hd => ?_⟩
      rcases hd.first with e | ⟨D, x, h1, -⟩
      · exact e.symm
      · rw [h] at h1; cases h1
    | some D =>
      simp only [sub, h, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨x, hx, hd⟩)
        · exact .refl
        · obtain ⟨a, b⟩ := child_ge hw h hx
          exact Desc.trans (.step .refl h hx) ((ih x d b (by dsimp only [Addr] at *; omega)).1 hd)
      · intro hd
        rcases hd.first with rfl | ⟨E, x, h1, hx, h3⟩
        · exact Or.inl rfl
        · rw [h] at h1; cases h1
          obtain ⟨a, b⟩ := child_ge hw h hx
          exact Or.inr ⟨x, hx, (ih x d b (by dsimp only [Addr] at *; omega)).2 h3⟩

theorem sub_nodup {f : Forest} (hw : WF f) : ∀ k c, Pres f c → f.next < c + k → (sub f k c).Nodup := by
  intro k
  induction k with
  | zero => intro c _ _; simp [sub]
  | succ k ih =>
    intro c hc hk
    cases h : receipt f c with
    | none => simp [sub, h]
    | some D =>
      have fuel : ∀ x ∈ D, f.next < x + k := fun x hx => by
        have := (child_ge hw h hx).1; dsimp only [Addr] at *; omega
      have ms : ∀ x ∈ D, ∀ d ∈ sub f k x, Desc f x d := fun x hx d hd =>
        (mem_sub hw k x d (child_ge hw h hx).2 (fuel x hx)).1 hd
      simp only [sub, h, List.nodup_cons, List.mem_flatMap, not_exists, not_and]
      refine ⟨fun x hx hd => ?_, List.nodup_flatMap.2 ⟨fun x hx => ih x (child_ge hw h hx).2 (fuel x hx), ?_⟩⟩
      · have := (ms x hx c hd).le hw; have := (child_ge hw h hx).1; dsimp only [Addr] at *; omega
      · refine ((hw.fan_shape _ (lookup_eq_some_mem h)).1).imp_of_mem ?_
        intro x y hx hy hne d h1 h2
        exact hne (desc_disjoint hw h hx hy (ms x hx d h1) (ms y hy d h2))

theorem rooted_of {k : ℕ} {f : Forest} (h : FrontierMultOne.Reachable k f) : FrontierBUnique.Rooted k f := by
  obtain ⟨ms, rfl⟩ := h
  exact FrontierBUnique.rooted_exec (wf_seeds k) (FrontierBUnique.rooted_seeds k) ms

theorem desc_root {f : Forest} (hw : WF f) (hr : FrontierBUnique.Rooted 1 f) :
    ∀ c, Pres f c → Desc f 0 c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    rcases (hr.1 c).1 hc with h0 | ⟨⟨u, D⟩, hm, hd⟩
    · obtain rfl : c = 0 := by dsimp only [Addr] at *; omega
      exact .refl
    · exact .step (ih u (hw.child_gt _ hm c hd).1 (Or.inr ⟨_, hm, rfl⟩))
        ((receipt_iff_mem hw.one_receipt).2 hm) hd

/-- C4. Shadows → Donor: the plan stored below the seed. -/
def shadowsToDonor (x : Shadows.WF10) : Plan := planBelow x.1 11 0

theorem shadows_donor_size (x : Shadows.WF10) : Donor.size (shadowsToDonor x) = Shadows.leafN x := by
  have hw := Shadows.wf x
  have hr := rooted_of x.2.1
  have h0 : Pres x.1 0 := (hr.1 0).2 (Or.inl (by decide))
  have hk : x.1.next < 0 + 11 := by have := x.2.2; dsimp only [Addr] at *; omega
  change (planBelow _ _ _).size = x.1.live.length
  rw [← sub_leaves hw _ 0 h0 hk]
  refine ((List.perm_ext_iff_of_nodup ((sub_nodup hw _ 0 h0 hk).filter _) hw.live_nodup).2 fun d => ?_).length_eq
  simp only [List.mem_filter, mem, decide_eq_true_eq, mem_sub hw _ 0 d h0 hk]
  exact ⟨And.right, fun hd => ⟨desc_root hw hr d (Or.inl hd), hd⟩⟩

end Forests

section Forests2
open FanForestKnowsAt

def sh0 : Shadows.WF10 := Shadows.mk [] (by decide)
def shD : Shadows.WF10 := Shadows.mk [D_ 0] (by decide)
def shDR : Shadows.WF10 := Shadows.mk [D_ 0, R_ 0 [1, 2]] (by decide)
def shT : Shadows.WF10 := Shadows.mk [T_ 0] (by decide)
def shDD : Shadows.WF10 := Shadows.mk [D_ 0, D_ 1] (by decide)

theorem shadows_donor_corr : Corr shadowsToDonor Shadows.leafN Donor.size ∧
    Corr shadowsToDonor Shadows.coarse Donor.size :=
  ⟨corr_eq shadows_donor_size,
   ⟨det_trans Shadows.arrow_coarse_leafN (corr_eq shadows_donor_size).1,
    det_trans (corr_eq shadows_donor_size).2 Shadows.arrow_leafN_coarse⟩⟩

theorem shadows_donor_gate : Gate shadowsToDonor Shadows.leafN Donor.size :=
  ⟨shadows_donor_corr.1, sh0, shD, by decide⟩

/-- The allocator, bonds and addresses are forgotten. -/
theorem shadowsToDonor_not_inj : ¬ Function.Injective shadowsToDonor := fun h =>
  Shadows.sep_receipts_forest.2 (congrArg Subtype.val (@h sh0 shDR rfl))

/-- The encoding reads receipts only. -/
theorem shadows_donor_of_receipts : Det Shadows.receipts shadowsToDonor := by
  intro x y e
  have hr : receipt x.1 = receipt y.1 := funext fun c => by
    by_cases hc : c < 10
    · exact congrFun e ⟨c, hc⟩
    · have a := congrArg Prod.snd (FrontierMultOne.fanData_beyond (Shadows.wf x) (c := c) (le_trans x.2.2 (not_lt.1 hc)))
      have b := congrArg Prod.snd (FrontierMultOne.fanData_beyond (Shadows.wf y) (c := c) (le_trans y.2.2 (not_lt.1 hc)))
      exact a.trans b.symm
  have key : ∀ k c, planBelow x.1 k c = planBelow y.1 k c := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih => intro c; simp only [planBelow, hr, ih]
  exact key 11 0

/-- C4 then C1 (derived). Shadows → Route: the splits stored in the forest. -/
def shadowsToRoute (x : Shadows.WF10) : Word := planWord (shadowsToDonor x)

theorem shadows_route_leaves (x : Shadows.WF10) : Route.leafN (shadowsToRoute x) = Shadows.leafN x :=
  (donor_route_leaves _).trans (shadows_donor_size x)

theorem shadows_route_corr : Corr shadowsToRoute Shadows.leafN Route.leafN ∧
    Corr shadowsToRoute Shadows.coarse Route.chainLeaves := by
  have c1 := corr_eq shadows_route_leaves
  have c2 : Corr shadowsToRoute Shadows.leafN Route.chainLeaves :=
    corr_eq fun x => (Route.chainLeaves_eq _).trans (shadows_route_leaves x)
  exact ⟨c1, det_trans Shadows.arrow_coarse_leafN c2.1, det_trans c2.2 Shadows.arrow_leafN_coarse⟩

theorem shadows_route_gate : Gate shadowsToRoute Shadows.leafN Route.leafN :=
  ⟨shadows_route_corr.1, sh0, shD, by decide⟩

theorem shadowsToRoute_not_inj : ¬ Function.Injective shadowsToRoute := fun h =>
  Shadows.sep_receipts_forest.2 (congrArg Subtype.val (@h sh0 shDR rfl))

/-- Equal coarse shadows can hide different numbers of splits. -/
theorem shadows_route_lossy : Shadows.coarse shT = Shadows.coarse shDD ∧
    Route.len (shadowsToRoute shT) ≠ Route.len (shadowsToRoute shDD) :=
  ⟨(Shadows.coarse_iff _ _).2 rfl, by decide⟩

/-! ### Restricted encodings into the window -/

/-- D/T words whose chain forest fits in the window. -/
abbrev RouteW := {w : Word // (Route.chainForest w).next ≤ 10}

/-- R1. Route (inside the window) → Shadows. -/
def routeToShadows (w : RouteW) : Shadows.WF10 :=
  ⟨Route.chainForest w.1, let ⟨ms, h, _⟩ := splits_exec (Route.chain_splits' w.1); ⟨ms, h⟩, w.2⟩

theorem routeToShadows_inj : Function.Injective routeToShadows := fun _ _ h =>
  Subtype.ext (Route.arrow_chainForest_word _ _ (congrArg Subtype.val h))

theorem route_shadows_corr :
    Corr routeToShadows (Route.chainForest ∘ Subtype.val) Shadows.forest ∧
    Corr routeToShadows (Route.word ∘ Subtype.val) Shadows.forest ∧
    Corr routeToShadows (Route.leafN ∘ Subtype.val) Shadows.leafN ∧
    Corr routeToShadows (Route.leafN ∘ Subtype.val) Shadows.coarse := by
  have c : Corr routeToShadows (Route.leafN ∘ Subtype.val) Shadows.leafN :=
    corr_eq fun w => Route.chainLeaves_eq w.1
  exact ⟨corr_eq fun _ => rfl, corr_inj Subtype.val_injective (Subtype.val_injective.comp routeToShadows_inj),
    c, det_trans c.1 (det_restrict _ Shadows.arrow_leafN_coarse), det_trans (det_restrict _ Shadows.arrow_coarse_leafN) c.2⟩

def rw0 : RouteW := ⟨[], by decide⟩
def rwT : RouteW := ⟨[.T], by decide⟩
def rwDD : RouteW := ⟨[.D, .D], by decide⟩

theorem route_shadows_gate : Gate routeToShadows (Route.leafN ∘ Subtype.val) Shadows.leafN :=
  ⟨route_shadows_corr.2.2.1, rw0, rwT, by decide⟩

/-- A separation inside the window pushes into Shadows. -/
theorem route_shadows_transfer : ¬ Det Shadows.coarse Shadows.forest :=
  push route_shadows_corr.2.2.2 route_shadows_corr.2.1 (not_det_of_pair rwT rwDD rfl (by decide))

/-- Reading back recovers the word. -/
theorem route_shadows_roundtrip (w : RouteW) :
    Route.readChain (receipt (routeToShadows w).1) (w.1.length + 1) 0 = w.1 :=
  Route.readChain_chain w.1 _ 0 _ (wf_seeds 1) (by decide) (Nat.lt_succ_self _)

/-- Plans whose executed donor fits in the window. -/
abbrev DonorW := {p : Plan // (Prereg001Graph.donor p).next ≤ 10}

/-- R2. Donor (inside the window) → Shadows. -/
def donorToShadows (p : DonorW) : Shadows.WF10 :=
  ⟨Prereg001Graph.donor p.1, let ⟨ms, h, _⟩ := splits_exec (donor_splits p.1); ⟨ms, h⟩, p.2⟩

theorem planBelow_stored {g : Forest} {v : Addr} {p : Plan} (h : Prereg001Graph.Stored g v p) :
    ∀ k, p.events < k → planBelow g k v = p := by
  induction h with
  | unit hr => intro k _; cases k <;> simp [planBelow, hr]
  | two hr _ _ iha ihb =>
    intro k hk; simp only [Plan.events] at hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [planBelow, hr, iha k (by omega), ihb k (by omega)]
  | three hr _ _ _ iha ihb ihc =>
    intro k hk; simp only [Plan.events] at hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [planBelow, hr, iha k (by omega), ihb k (by omega), ihc k (by omega)]

theorem splits_next {f g : Forest} {w : Word} (h : Splits f w g) : f.next + w.length ≤ g.next := by
  induction h with
  | nil => exact le_rfl
  | @cons f g s v w _ _ ih =>
    have : f.next + 1 ≤ (splitAt f s v).next := by cases s <;> simp [splitAt, arity]
    simp only [List.length_cons]; dsimp only [Addr] at *; omega

/-- C4 retracts R2. -/
theorem shadows_donor_retract (p : DonorW) : shadowsToDonor (donorToShadows p) = p.1 := by
  apply planBelow_stored (Prereg001Graph.built p.1 (seeds 1) 0 (wf_seeds 1) (by decide)).stored.toStored
  have := splits_next (donor_splits p.1)
  rw [planWord_length] at this
  have := p.2
  change p.1.events < 11
  dsimp only [Addr] at *; omega

theorem donorToShadows_inj : Function.Injective donorToShadows := fun p q h =>
  Subtype.ext (by rw [← shadows_donor_retract p, ← shadows_donor_retract q, h])

theorem donor_shadows_corr :
    Corr donorToShadows (Donor.shape ∘ Subtype.val) Shadows.forest ∧
    Corr donorToShadows (Donor.size ∘ Subtype.val) Shadows.leafN :=
  ⟨⟨fun p q h => by rw [Subtype.ext (Donor.arrow_shape_plan _ _ h)],
    fun p q h => congrArg (fun f => Prereg001Graph.shapeOf f 0) h⟩,
   corr_eq fun p => donor_count p.1⟩

def dw0 : DonorW := ⟨.unit, by decide⟩
def dw23 : DonorW := ⟨Plan.bin.subst Plan.ter, by decide⟩
def dw32 : DonorW := ⟨Plan.ter.subst Plan.bin, by decide⟩

theorem donor_shadows_gate : Gate donorToShadows (Donor.size ∘ Subtype.val) Shadows.leafN :=
  ⟨donor_shadows_corr.2, dw0, dw23, by decide⟩

/-- The two six-leaf products of §03, carried into Shadows. -/
theorem donor_shadows_transfer : ¬ Det Shadows.leafN Shadows.forest :=
  push donor_shadows_corr.2 donor_shadows_corr.1
    (not_det_of_pair dw23 dw32 rfl fun h => absurd (Donor.arrow_shape_plan _ _ h) (by decide))

/-! ### Obstructions -/

/-- No total map from Route keeps the chain forest: the window is too small. -/
theorem route_shadows_total_obstruction : ¬ ∃ e : Word → Shadows.WF10,
    ∀ w, Shadows.forest (e w) = Route.chainForest w := by
  rintro ⟨e, h⟩
  have h1 := (e (List.replicate 5 .D)).2.2
  have h2 : (e (List.replicate 5 .D)).1 = _ := h _
  rw [h2] at h1; exact absurd h1 (by decide)

/-- No total map from Route keeps the leaf count. -/
theorem route_shadows_count_obstruction : ¬ ∃ e : Word → Shadows.WF10,
    ∀ w, Shadows.leafN (e w) = Route.leafN w := by
  rintro ⟨e, h⟩
  have hb : ∀ x : Shadows.WF10, Shadows.leafN x ≤ 10 := fun x => by
    have := AssumedShadow.rk_liveSlots (N := 10) (Shadows.wf x) x.2.2
    have hc : (AssumedShadow.liveSlots 10 x.1).set.card ≤ 10 := by
      simpa using Finset.card_le_univ (AssumedShadow.liveSlots 10 x.1).set
    rw [AssumedShadow.rk_slots] at this
    exact_mod_cast (show (count x.1 : ℝ) ≤ 10 by rw [← this]; exact_mod_cast hc)
  have := hb (e (List.replicate 10 .D)); rw [h] at this; exact absurd this (by decide)

/-- No forest of Shadows is a forest of Graph: one seed against two. -/
theorem shadows_graph_disjoint (x : Shadows.WF10) (g : Graph.LH) : Shadows.forest x ≠ Graph.forest g := by
  intro e
  change x.1 = Graph.st g at e
  have r1 := rooted_of x.2.1
  have r2 := rooted_of (Graph.st_reach g)
  rw [← e] at r2
  have p1 : Pres x.1 1 := (r2.1 1).2 (Or.inl (by decide))
  rcases (r1.1 1).1 p1 with h | h
  · exact absurd h (by decide)
  · exact absurd (r2.2.2 1 h) (by decide)

end Forests2

/-! ## 5. Expression trees -/

section Polys
open FrontierBUnique.Expr

/-- C5. Donor → Poly: each leaf is one term x and each split is a sum. -/
def donorToPoly : Plan → Poly.E
  | .unit => x
  | .two a b => add (donorToPoly a) (donorToPoly b)
  | .three a b c => add (donorToPoly a) (add (donorToPoly b) (donorToPoly c))

theorem donor_poly_leaves (p : Plan) : Poly.leafN (donorToPoly p) = Donor.size p := by
  change leaves (donorToPoly p) = p.size
  induction p <;> simp [donorToPoly, leaves, Plan.size, *, Nat.add_assoc]

theorem donor_poly_card (p : Plan) : Multiset.card (donorToPoly p).poly = p.size := by
  induction p <;> simp [donorToPoly, poly, Plan.size, *, Nat.add_assoc]

theorem donor_poly_probe0 (p : Plan) : Poly.probe0 (donorToPoly p) = Donor.size p := by
  rw [Poly.p0, donor_poly_card]; rfl

theorem donor_poly_corr : Corr donorToPoly Donor.size Poly.leafN ∧ Corr donorToPoly Donor.size Poly.probe0 :=
  ⟨corr_eq donor_poly_leaves, corr_of (fun n : ℕ => (n : ℚ)) donor_poly_probe0 fun _ _ h => Nat.cast_injective h⟩

theorem donor_poly_gate : Gate donorToPoly Donor.size Poly.probe0 :=
  ⟨donor_poly_corr.2, .unit, Plan.bin, by decide⟩

theorem donorToPoly_not_inj : ¬ Function.Injective donorToPoly := fun h =>
  absurd (@h Plan.ter (.two .unit Plan.bin) rfl) (by decide)

theorem card_mul (a b : Poly.E) : Multiset.card (mul a b).poly = Multiset.card a.poly * Multiset.card b.poly := by
  have : ((Multiset.card (mul a b).poly : ℕ) : ℚ) = (Multiset.card a.poly : ℚ) * Multiset.card b.poly := by
    have h1 := Poly.p0 (mul a b); have h2 := Poly.p0 a; have h3 := Poly.p0 b
    rw [← h1, ← h2, ← h3]; rfl
  exact_mod_cast this

/-- Grounding: substituting a donor at every socket multiplies term counts exactly as ×
does on expressions (the product of §03). -/
theorem donor_poly_subst (p u : Plan) :
    Poly.probe0 (donorToPoly (p.subst u)) = Poly.probe0 (mul (donorToPoly p) (donorToPoly u)) := by
  rw [Poly.p0, Poly.p0, card_mul, donor_poly_card, donor_poly_card, donor_poly_card, Plan.size_subst]

/-! ### Poly → Parse at the §A.6 fixture -/

/-- The literal packets of the fixture: 1/3, 1/2, 2, spelled as in W17. -/
def fixOperand : Poly.E → AssumedCircuit.Operand
  | x => .frac [] [true]
  | y => .frac [] [false]
  | z => .lit [false]
  | add a b => .sub (.app (.legacy .D) [fixOperand a, fixOperand b])
  | mul a b => .sub (.app (.legacy .B) [fixOperand a, fixOperand b])

theorem fixOperand_valid (e : Poly.E) : AssumedCircuit.ValidO (fixOperand e) := by
  induction e <;> simp_all [fixOperand, AssumedCircuit.ValidO, AssumedCircuit.ValidE,
    AssumedCircuit.ValidL, AssumedCircuit.Tag.arity]

theorem fixOperand_val (e : Poly.E) : AssumedCircuit.lowerO AssumedCircuit.ratInterp (fixOperand e) = fixture e := by
  induction e with
  | x | y | z => norm_num [fixOperand, AssumedCircuit.lowerO, AssumedCircuit.ratInterp, AssumedCircuit.blockVal, fixture, eval]
  | add a b iha ihb =>
    change AssumedCircuit.legacyVal (.legacy .D) [AssumedCircuit.lowerO _ (fixOperand a), AssumedCircuit.lowerO _ (fixOperand b)] = fixture a + fixture b
    rw [iha, ihb]; rfl
  | mul a b iha ihb =>
    change AssumedCircuit.legacyVal (.legacy .B) [AssumedCircuit.lowerO _ (fixOperand a), AssumedCircuit.lowerO _ (fixOperand b)] = fixture a * fixture b
    rw [iha, ihb]; rfl

def IsCompound : Poly.E → Bool
  | add _ _ | mul _ _ => true
  | _ => false

/-- Compound expressions. A bare variable is an operand, which the expression sort of
Parse does not contain. -/
abbrev PolyC := {e : Poly.E // IsCompound e = true}

def fixExpr : Poly.E → AssumedCircuit.Expr
  | add a b => .app (.legacy .D) [fixOperand a, fixOperand b]
  | mul a b => .app (.legacy .B) [fixOperand a, fixOperand b]
  | e => .app (.legacy .R) [fixOperand e, .lit []]

theorem fixExpr_sub (e : PolyC) : fixOperand e.1 = .sub (fixExpr e.1) := by
  obtain ⟨e, h⟩ := e; cases e <;> first | rfl | cases h

/-- R3. Poly (compound) → Parse. -/
def polyToParse (e : PolyC) : Parse.VE :=
  ⟨fixExpr e.1, by have := fixOperand_valid e.1; rw [fixExpr_sub] at this; exact this⟩

theorem poly_parse_value (e : PolyC) : Parse.value (polyToParse e) = Poly.fix e.1 := by
  have := fixOperand_val e.1
  rw [fixExpr_sub] at this; exact this

/-- Read an expression back from a parse. -/
def unfix : ℕ → AssumedCircuit.Operand → Poly.E
  | 0, _ => x
  | _ + 1, .frac _ [true] => x
  | _ + 1, .frac _ _ => y
  | _ + 1, .lit _ => z
  | k + 1, .sub (.app (.legacy .D) [a, b]) => add (unfix k a) (unfix k b)
  | k + 1, .sub (.app _ [a, b]) => mul (unfix k a) (unfix k b)
  | _ + 1, _ => x

theorem unfix_fix (e : Poly.E) : ∀ k, e.leaves < k → unfix k (fixOperand e) = e := by
  induction e with
  | x | y | z => intro k hk; obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro k hk; simp only [leaves] at hk
    have := a.leaves_pos; have := b.leaves_pos
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [fixOperand, unfix, iha k (by omega), ihb k (by omega)]

theorem polyToParse_inj : Function.Injective polyToParse := by
  intro e f h
  have h' : fixOperand e.1 = fixOperand f.1 := by
    rw [fixExpr_sub, fixExpr_sub]; exact congrArg (fun v : Parse.VE => AssumedCircuit.Operand.sub v.1) h
  apply Subtype.ext
  have a1 := unfix_fix e.1 (e.1.leaves + f.1.leaves + 1) (by omega)
  have a2 := unfix_fix f.1 (e.1.leaves + f.1.leaves + 1) (by omega)
  rw [h'] at a1; exact a1.symm.trans a2

def pc0 : PolyC := ⟨f₀, rfl⟩
def pc1 : PolyC := ⟨f₁, rfl⟩
def pc18 : PolyC := ⟨add x (mul y z), rfl⟩

/-- The encoding reproduces the paper's words W17, W18 and W19 letter for letter. -/
theorem poly_parse_paper :
    Parse.word (polyToParse pc0) = [.B,.B,.R,.R,.B,.D,.R,.B,.T,.B,.R,.B,.D,.B,.D,.B] ∧
    Parse.word (polyToParse pc18) = [.B,.D,.R,.B,.T,.B,.R,.R,.B,.B,.R,.B,.D,.B,.D,.B] ∧
    Parse.word (polyToParse pc1) = [.B,.D,.R,.R,.B,.B,.R,.B,.T,.B,.D,.B,.R,.R,.B,.B,.R,.B,.D,.B,.D,.B] := by decide

theorem poly_parse_corr : Corr polyToParse (Poly.fix ∘ Subtype.val) Parse.value ∧
    Corr polyToParse (Poly.tree ∘ Subtype.val) Parse.tree :=
  ⟨corr_eq poly_parse_value, corr_inj Subtype.val_injective (Subtype.val_injective.comp polyToParse_inj)⟩

theorem poly_parse_gate : Gate polyToParse (Poly.fix ∘ Subtype.val) Parse.value :=
  ⟨poly_parse_corr.1, pc0, pc18, by
    change fixture f₀ ≠ fixture (add x (mul y z)); norm_num [fixture, eval, f₀]⟩

theorem poly_parse_transfer : Det (Poly.tree ∘ (Subtype.val : PolyC → Poly.E)) (Poly.fix ∘ Subtype.val) ∧
    ¬ Det Parse.value Parse.tree :=
  ⟨pull poly_parse_corr.2 poly_parse_corr.1 Parse.arrow_tree_value,
   push poly_parse_corr.1 poly_parse_corr.2 (not_det_of_pair pc0 pc1 (by
     change fixture f₀ = fixture f₁; norm_num [fixture, eval, f₀, f₁]) (by decide))⟩

end Polys

/-! ## 6. Spectra -/

section Spec
open FrontierBUnique.Expr
open PadicSections.G.FunctionFieldLanglands.GenericPurity (ps)
open FontaineMazurTheory.Local.Parameters.Symmetric (character)

/-- Expressions with exactly two roots. -/
abbrev Poly2 := {e : Poly.E // Multiset.card e.roots = 2}

/-- The two roots in increasing order. -/
def twoRoots (e : Poly2) : ℚ × ℚ :=
  let l := e.1.roots.sort (· ≤ ·)
  (l.getD 0 0, l.getD 1 0)

theorem twoRoots_spec (e : Poly2) : e.1.roots = {(twoRoots e).1, (twoRoots e).2} := by
  have hl : (e.1.roots.sort (· ≤ ·)).length = 2 := by rw [Multiset.length_sort]; exact e.2
  have hc := Multiset.sort_eq e.1.roots (· ≤ ·)
  unfold twoRoots
  generalize e.1.roots.sort (· ≤ ·) = l at hl hc
  match l, hl, hc with
  | [a, b], _, hc => exact hc.symm

/-- R4. Poly (two roots) → Spectra. -/
def polyToSpectra (e : Poly2) : Spectra.AB := ((twoRoots e).1, (twoRoots e).2)

theorem ps_two (e : Poly2) (n : ℕ) : ps e.1.roots n = (twoRoots e).1 ^ n + (twoRoots e).2 ^ n := by
  conv_lhs => rw [twoRoots_spec e]
  simp [ps]

theorem poly_spectra_spec (e : Poly2) : Spectra.spec (polyToSpectra e) = (Poly.rootsN e.1).map ((↑) : ℚ → ℂ) := by
  change _ = e.1.roots.map _
  rw [twoRoots_spec e]; simp [Spectra.spec, polyToSpectra]

theorem poly_spectra_tr (e : Poly2) : Spectra.tr (polyToSpectra e) = Poly.probe1 e.1 := by
  change _ = ((probe e.1 1 : ℚ) : ℂ)
  rw [probe_eq_ps, ps_two]; simp [Spectra.tr, polyToSpectra]

/-- Power sums of the spectrum, computed from the character sequence alone. -/
def psOfChars (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => c 1
  | n + 2 => c (n + 2) - (c 1 * c 1 - c 2) * c n

theorem psOfChars_eq (p : Spectra.AB) (n : ℕ) : psOfChars (Spectra.chars p) n = p.1 ^ n + p.2 ^ n := by
  have hd : Spectra.chars p 1 * Spectra.chars p 1 - Spectra.chars p 2 = p.1 * p.2 := by
    change (p.1 + p.2) * (p.1 + p.2) - character (p.1 + p.2) (p.1 * p.2) 2 = _
    simp only [character]; ring
  have hc : ∀ m, Spectra.chars p m = FrontierBIncrement.hsum p.1 p.2 m :=
    FrontierBIncrement.character_eq_hsum p.1 p.2
  match n with
  | 0 => simp [psOfChars]; norm_num
  | 1 => change p.1 + p.2 = _; ring
  | n + 2 =>
    rw [psOfChars, hd, hc, hc]
    clear hd hc
    induction n with
    | zero =>
      rw [FrontierBIncrement.hsum_succ, FrontierBIncrement.hsum_succ]
      simp [FrontierBIncrement.hsum]; ring
    | succ n ih =>
      rw [FrontierBIncrement.hsum_succ _ _ (n + 2), FrontierBIncrement.hsum_succ _ _ n]
      linear_combination p.2 * ih

theorem poly_spectra_psums (e : Poly2) :
    psOfChars (Spectra.chars (polyToSpectra e)) = fun n => ((Poly.psums e.1 n : ℚ) : ℂ) := by
  funext n
  rw [psOfChars_eq]
  change _ = ((ps e.1.roots n : ℚ) : ℂ)
  rw [ps_two]; simp [polyToSpectra]

theorem poly_spectra_corr :
    Corr polyToSpectra (Poly.rootsN ∘ Subtype.val) Spectra.spec ∧
    Corr polyToSpectra (Poly.probe1 ∘ Subtype.val) Spectra.tr ∧
    Corr polyToSpectra (Poly.psums ∘ Subtype.val) Spectra.chars := by
  have c1 : Corr polyToSpectra (Poly.rootsN ∘ Subtype.val) Spectra.spec :=
    corr_of (Multiset.map ((↑) : ℚ → ℂ)) poly_spectra_spec fun _ _ h =>
      Multiset.map_injective (Rat.cast_injective (α := ℂ)) h
  refine ⟨c1, corr_of ((↑) : ℚ → ℂ) poly_spectra_tr fun _ _ h => Rat.cast_injective h, ?_, ?_⟩
  · exact det_trans (det_restrict _ Poly.arrow_psums_rootsN) (det_trans c1.1
      (det_restrict _ (det_trans Spectra.arrow_spec_td Spectra.arrow_td_chars)))
  · exact det_trans (det_restrict _ (det_trans Spectra.arrow_chars_td Spectra.arrow_td_spec))
      (det_trans c1.2 (det_restrict _ Poly.arrow_rootsN_psums))

def p2xx : Poly2 := ⟨add x x, by decide⟩
def p2xy : Poly2 := ⟨add x y, by decide⟩
def p2xz : Poly2 := ⟨mul x (add y z), by decide⟩

theorem poly_spectra_gate : Gate polyToSpectra (Poly.probe1 ∘ Subtype.val) Spectra.tr :=
  ⟨poly_spectra_corr.2.1, p2xx, p2xy, by
    change probe (add x x) 1 ≠ probe (add x y) 1; norm_num [probe, eval]⟩

theorem polyToSpectra_not_inj : ¬ Function.Injective polyToSpectra := fun h => by
  have := @h ⟨f₀, by decide⟩ ⟨f₁, by decide⟩ (by
    have e : f₀.roots = f₁.roots := congrArg (Multiset.map root) fixture_same.1
    simp only [polyToSpectra, twoRoots, e])
  exact fixture_same.2 (congrArg Subtype.val this)

theorem poly_spectra_transfer :
    Det (Poly.rootsN ∘ (Subtype.val : Poly2 → Poly.E)) (Poly.probe1 ∘ Subtype.val) :=
  pull poly_spectra_corr.1 poly_spectra_corr.2.1 Spectra.arrow_spec_tr

/-- Obstruction: no total map from Poly carries the roots onto two-element spectra. -/
theorem poly_spectra_total_obstruction : ¬ ∃ e : Poly.E → Spectra.AB,
    ∀ t, Spectra.spec (e t) = (Poly.rootsN t).map ((↑) : ℚ → ℂ) := by
  rintro ⟨e, h⟩
  have := congrArg Multiset.card (h x)
  simp [Spectra.spec, Poly.rootsN, roots, poly] at this

/-- Obstruction: no total map from Poly carries the power sums through psOfChars. -/
theorem poly_spectra_ps_obstruction : ¬ ∃ e : Poly.E → Spectra.AB,
    ∀ t n, psOfChars (Spectra.chars (e t)) n = ((Poly.psums t n : ℚ) : ℂ) := by
  rintro ⟨e, h⟩
  have := h x 0
  simp [psOfChars, Poly.psums, roots, poly, ps] at this

/-- Obstruction: Spectra is uncountable, so it injects into no countable domain. -/
theorem spectra_no_injection {H : Type} [Countable H] : ¬ ∃ e : Spectra.AB → H, Function.Injective e := by
  rintro ⟨e, he⟩
  have : Countable ℝ := (he.comp (fun a b h => Complex.ofReal_injective (congrArg Prod.fst h)) :
    Function.Injective fun r : ℝ => e ((r : ℂ), 0)).countable
  exact not_countable this

/-! ### Indexed relations: one fixed spectrum, the other domain supplies the index -/

/-- Every (trace, determinant) is realized by a spectrum. -/
theorem exists_spectrum (t d : ℂ) : ∃ p : Spectra.AB, Spectra.td p = (t, d) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t * t - 4 * d) (n := 2) (by norm_num)
  refine ⟨((t + s) / 2, (t - s) / 2), ?_⟩
  simp only [Spectra.td, Spectra.tr, Spectra.dt, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination (-1 / 4 : ℂ) * hs

theorem chars_of_td {p : Spectra.AB} {t d : ℂ} (h : Spectra.td p = (t, d)) : Spectra.chars p = character t d := by
  have := congrArg (fun q : ℂ × ℂ => character q.1 q.2) h; exact this

theorem char_cast (t d : ℤ) (m : ℕ) : character (t : ℂ) (d : ℂ) m = ((character t d m : ℤ) : ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [character]
  | one => rfl
  | more m ih ih' => rw [character, character, ih, ih']; push_cast; ring

/-- I1. One spectrum whose character sequence is the number of routes. -/
theorem route_spectra_indexed : ∃ p : Spectra.AB, ∀ w : Word,
    Spectra.chars p (Route.gainN w) = (Route.routes w : ℂ) := by
  obtain ⟨p, hp⟩ := exists_spectrum 1 (-1)
  refine ⟨p, fun w => ?_⟩
  rw [chars_of_td hp]
  have h1 := char_cast 1 (-1) (Route.gainN w)
  have h2 := congrArg (fun z : ℤ => (z : ℂ)) (Encoding.route_character w)
  push_cast at h1 h2
  rw [h1, h2]

/-- I2. The spectrum {4, 1}: b at depth n+1 is its character of degree n, and a is twice it. -/
theorem thirds_spectra_indexed (n : ℕ) :
    Spectra.chars (4, 1) n = (Thirds.bN (n + 1) : ℂ) ∧
      2 * Spectra.chars (4, 1) n = (Thirds.aN (n + 1) : ℂ) := by
  have key : ∀ m, 3 * character (5 : ℂ) 4 m + 1 = 4 ^ (m + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => norm_num [character]
    | one => norm_num [character]
    | more m ih ih' => rw [character, pow_succ]; rw [pow_succ] at ih; linear_combination 5 * ih' - 4 * ih
  have hc : Spectra.chars (4, 1) n = character 5 4 n := by
    change character (4 + 1) (4 * 1) n = _; norm_num
  obtain ⟨ha, -, hb⟩ := Thirds.inv (n + 1)
  have hb' : 3 * (Thirds.bN (n + 1) : ℂ) + 1 = 4 ^ (n + 1) := by exact_mod_cast hb
  have ha' : (Thirds.aN (n + 1) : ℂ) = 2 * Thirds.bN (n + 1) := by exact_mod_cast ha
  rw [hc, ha']
  constructor
  · linear_combination (key n - hb') / 3
  · linear_combination 2 * (key n - hb') / 3

end Spec

/-! ## 7. The cost toy -/

section Costs
open CostModelSeparation

/-- Code of a wire letter. -/
def opCode : ReadoutHistoryBridge.Op → Pair
  | .D => 0 | .T => 1 | .B => 2 | .R => 3

/-- W3. Wire → Cost: treat each letter as a request. Generic list structure only. -/
def wireToCost (w : Wire.Hist) : List Pair := w.map opCode

theorem wireToCost_inj : Function.Injective wireToCost :=
  List.map_injective_iff.2 fun a b h => by cases a <;> cases b <;> first | rfl | cases h

theorem wire_cost_len (w : Wire.Hist) : (Cost.len (wireToCost w) : ℤ) = Wire.len w := by
  simp [Cost.len, wireToCost, Wire.len]

theorem wire_cost_corr : Corr wireToCost Wire.len Cost.len :=
  ⟨fun a b h => by
    have := (wire_cost_len a).trans (h.trans (wire_cost_len b).symm)
    exact Int.ofNat_inj.1 this,
   fun a b h => by rw [← wire_cost_len, ← wire_cost_len]; exact congrArg _ h⟩

theorem wire_cost_gate : Gate wireToCost Wire.len Cost.len := ⟨wire_cost_corr, [], [.D], by decide⟩

/-- The set of distinct letters determines whether D occurs (one direction only). -/
theorem wire_cost_hasD : Det (Cost.view ∘ wireToCost) Wire.hasD := by
  have key : ∀ w : Wire.Hist, Wire.hasD w = decide ((0 : ℕ) ∈ Cost.view (wireToCost w)) := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      have hn := (Wire.counts_nonneg w).1
      change decide (0 < (ReadoutHistoryBridge.countVec w).d) = _ at ih
      change decide (0 < (ReadoutHistoryBridge.Vec4.basis a).d + (ReadoutHistoryBridge.countVec w).d) = _
      rw [Bool.eq_iff_iff] at ih ⊢
      simp only [decide_eq_true_eq, Cost.view, distinctView, wireToCost, List.mem_toFinset,
        List.map_cons, List.mem_cons] at ih ⊢
      rw [← ih]
      cases a <;> simp [opCode, ReadoutHistoryBridge.Vec4.basis]
      omega
  intro u v h
  rw [key, key]; exact congrArg (fun s : Finset Pair => decide ((0 : ℕ) ∈ s)) h

/-- Obstruction: on any letterwise image of wires, the shared cost is at most 4, so no
unbounded node of Wire corresponds to it faithfully. -/
theorem cost_shared_bounded (φ : ReadoutHistoryBridge.Op → Pair) (w : Wire.Hist) :
    Cost.shared (w.map φ) ≤ 4 := by
  change sharedCost _ ≤ 4
  rw [sharedCost_eq_distinct, distinct_eq_card]
  have : (w.map φ).toFinset ⊆ ([.D, .T, .B, .R].map φ).toFinset := by
    intro c hc
    simp only [List.mem_toFinset, List.mem_map] at hc ⊢
    obtain ⟨a, -, rfl⟩ := hc
    exact ⟨a, by cases a <;> simp, rfl⟩
  exact (Finset.card_le_card this).trans (List.toFinset_card_le _)

theorem cost_no_unbounded {O : Type} (φ : ReadoutHistoryBridge.Op → Pair) (A : Wire.Hist → O)
    (f : ℕ → Wire.Hist) (hf : Function.Injective (A ∘ f)) :
    ¬ Corr (List.map φ) A Cost.shared := by
  intro h
  have : Function.Injective fun n => (⟨Cost.shared ((f n).map φ), Nat.lt_succ_of_le (cost_shared_bounded φ _)⟩ : Fin 5) :=
    fun m n e => hf (h.2 _ _ (congrArg Fin.val e))
  exact not_injective_infinite_finite _ this

theorem cost_no_len (φ : ReadoutHistoryBridge.Op → Pair) : ¬ Corr (List.map φ) Wire.len Cost.shared :=
  cost_no_unbounded φ _ (fun n => List.replicate n .D) fun m n h => by simpa [Wire.len] using h

/-- Obstruction in the other direction: any letterwise map of requests into four letters
loses the shared cost. -/
theorem cost_wire_letterwise (φ : Pair → ReadoutHistoryBridge.Op) :
    ¬ Det (List.map φ) Cost.shared := by
  intro h
  have hfin : ∀ a : ReadoutHistoryBridge.Op, opCode a < 4 := by intro a; cases a <;> decide
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 5 => (⟨opCode (φ i), hfin _⟩ : Fin 4)) (by simp)
  have e' : φ i = φ j := List.map_injective_iff.1 wireToCost_inj (congrArg Fin.val e)
  have hne : (i : ℕ) ≠ j := fun q => hij (Fin.ext q)
  have h1 := h [i, i] [i, j] (by simp [e'])
  simp [Cost.shared, sharedCost, hne] at h1

/-- Obstruction: no map at all carries both the view and the routed cost faithfully onto
a pair of Route nodes where the first determines the second, e.g. counts and length. -/
theorem cost_route_obstruction : ¬ ∃ e : List Pair → Word,
    Corr e Cost.view Route.counts ∧ Corr e Cost.routed Route.len :=
  no_corr_of_mismatch (not_det_of_pair _ _ Cost.sep_view_routed.1 Cost.sep_view_routed.2) Route.arrow_counts_len

/-- And the converse warning: an arbitrary map can match the shared cost exactly with a
Route node. Exact agreement alone is not evidence. -/
theorem cost_route_artificial : ∃ e : List Pair → Word, Gate e Cost.shared Route.gainN :=
  let ⟨e, _, g⟩ := gate_by_choice (A := Cost.shared) (B := Route.gainN) ⟨[], [0], by decide⟩
    fun w => ⟨ShortestRouteBridge.allD (Cost.shared w), ShortestRouteBridge.gain_allD _⟩
  ⟨e, g⟩

end Costs

/-! ## 8. Trials -/

/-- C6. Trials → Records: the observed record as a one-element list. -/
def trialsToRecords (t : ClassicalShadowsBridge.Trial) : Records.RS := [Trials.record t]

theorem trials_records_est (t : ClassicalShadowsBridge.Trial) :
    Records.estSum (trialsToRecords t) = Trials.estimate t := by
  change Trials.estimate t + 0 = _; exact add_zero _

theorem trials_records_corr : Corr trialsToRecords Trials.record Records.recs ∧
    Corr trialsToRecords Trials.estimate Records.estSum :=
  ⟨corr_of (fun r => [r]) (fun _ => rfl) fun _ _ h => (List.cons.inj h).1, corr_eq trials_records_est⟩

theorem trials_records_gate : Gate trialsToRecords Trials.estimate Records.estSum :=
  ⟨trials_records_corr.2, ((0, true), (0, true)), ((0, true), (2, true)), by decide⟩

theorem trialsToRecords_not_inj : ¬ Function.Injective trialsToRecords := fun h =>
  Trials.sep_record_state.2 (congrArg Trials.state (@h ((0, true), (0, true)) ((2, true), (0, true)) rfl))

theorem trials_records_transfer : Det Trials.record Trials.estimate ∧ ¬ Det Records.estSum Records.recs :=
  ⟨pull trials_records_corr.1 trials_records_corr.2 (det_trans Records.arrow_recs_lanes (det_trans Records.arrow_lanes_val Records.arrow_val_estSum)),
   push trials_records_corr.2 trials_records_corr.1
     (not_det_of_pair ((0, true), (0, true)) ((0, true), (1, true)) (by decide) (by decide))⟩

/-! ## 9. Connected components of the domain graph -/

/-- Domain indices. -/
def domNames : List String := ["Wire", "Route", "ShortestRouteOnly", "DTX", "Graph", "Freeze",
  "Thirds", "Cmp", "Records", "Trials", "Cost", "Shadows", "Parse", "Donor", "Poly", "Spectra"]

/-- Merge the labels of the two ends of an edge. -/
def merge (lab : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let a := lab.getD e.1 0; let b := lab.getD e.2 0
  lab.map fun l => if l = b then a else l

def labels (E : List (ℕ × ℕ)) : List ℕ := E.foldl merge (List.range 16)

def ncomp (E : List (ℕ × ℕ)) : ℕ := (labels E).dedup.length

/-- E1, E2, E3, E4, E5, E6a, E6b, E9: the earlier encodings between two mapped domains. -/
def oldEdges : List (ℕ × ℕ) := [(1, 0), (2, 1), (1, 3), (4, 0), (4, 7), (8, 7), (8, 1), (12, 0)]
/-- E7, E10, E11 read as links to Records, Route and Route. -/
def looseOld : List (ℕ × ℕ) := [(9, 8), (13, 1), (15, 1)]
/-- C1–C6. -/
def newEdges : List (ℕ × ℕ) := [(13, 1), (5, 13), (6, 13), (11, 13), (13, 14), (9, 8)]
/-- R1–R4. -/
def restrictedEdges : List (ℕ × ℕ) := [(1, 11), (13, 11), (14, 12), (14, 15)]
/-- W1–W3. -/
def weakEdges : List (ℕ × ℕ) := [(5, 0), (6, 3), (0, 10)]
/-- I1, I2. -/
def indexedEdges : List (ℕ × ℕ) := [(1, 15), (6, 15)]

theorem components_before : ncomp oldEdges = 9 ∧ ncomp (oldEdges ++ looseOld) = 6 := by decide
theorem components_after : ncomp (oldEdges ++ newEdges) = 3 ∧
    ncomp (oldEdges ++ newEdges ++ restrictedEdges) = 2 ∧
    ncomp (oldEdges ++ newEdges ++ restrictedEdges ++ weakEdges) = 1 ∧
    ncomp (oldEdges ++ newEdges ++ indexedEdges) = 2 := by decide

/-- Every counted total edge passes the formal gate. -/
theorem all_gates :
    Gate donorToRoute Donor.size Route.leafN ∧ Gate freezeToDonor Freeze.counts Donor.events ∧
    Gate thirdsToDonor Thirds.depth Donor.events ∧
    Gate shadowsToDonor Shadows.leafN Donor.size ∧
    Gate donorToPoly Donor.size Poly.probe0 ∧ Gate trialsToRecords Trials.estimate Records.estSum :=
  ⟨donor_route_gate, freeze_donor_gate, thirds_donor_gate, shadows_donor_gate,
   donor_poly_gate, trials_records_gate⟩

end DetMapConnect
