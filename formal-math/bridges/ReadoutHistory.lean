import ForMathlib.Entropy.Basic

/-!
# Bridge 1: readout versus history

Connects the history/readout model of NB11B/gfy-proofs (commit e6ff02a,
`formal-math/ShadowsSpace001Coupling.lean`) to the entropy library of
constantterm/gln (commit 9924a35, `ForMathlib/Entropy/Uniform.lean` and
`ForMathlib/Entropy/Basic.lean`), on Lean 4.34.1 with Mathlib d13f23b.

## What is ported
Every definition from `Op` through `wTern` in `ShadowsSpace001Coupling.lean` is
copied unchanged, together with the lemmas needed for `invert_trajectory_exact`.
Only the namespace and one proof script differ: with Mathlib imported, `simp`
alone closes `Vec4.sub_add_cancel_left`, so the trailing `omega` is dropped. The remaining gfy theorems are not copied; their
witnesses are reused below.

## Simplifications and choices made by this bridge
* gfy has no probability distribution. Entropy needs one, so we choose either a
  finite set `S` of histories, each equally likely (gln's `Finset.entropy`), or
  any locally determined random history on gln's `Discrete.SampleSpace`.
* `ratioReadout` turns gfy's proposition `ratioTwoToOne` into a Boolean readout.
* `readTrajectory` reads a trajectory through gfy's decoder `invertTrajectory`.
* This models gfy's wire words only. The paper's live graph (receipts, owners,
  the Return guard) is not formalized in gfy and is not modelled here.
-/

namespace ReadoutHistoryBridge

/-! ## Ported verbatim from gfy-proofs `ShadowsSpace001Coupling.lean` -/

inductive Op where
  | D | T | B | R
  deriving DecidableEq, Repr, BEq

structure Vec4 where
  d : Int
  t : Int
  b : Int
  r : Int
  deriving DecidableEq, Repr, BEq

namespace Vec4

def zero : Vec4 := ⟨0, 0, 0, 0⟩
def add (u v : Vec4) : Vec4 := ⟨u.d + v.d, u.t + v.t, u.b + v.b, u.r + v.r⟩
def sub (u v : Vec4) : Vec4 := ⟨u.d - v.d, u.t - v.t, u.b - v.b, u.r - v.r⟩

def basis : Op → Vec4
  | .D => ⟨1, 0, 0, 0⟩
  | .T => ⟨0, 1, 0, 0⟩
  | .B => ⟨0, 0, 1, 0⟩
  | .R => ⟨0, 0, 0, 1⟩

def unbasis : Vec4 → Option Op
  | ⟨1, 0, 0, 0⟩ => some .D
  | ⟨0, 1, 0, 0⟩ => some .T
  | ⟨0, 0, 1, 0⟩ => some .B
  | ⟨0, 0, 0, 1⟩ => some .R
  | _ => none

theorem sub_add_cancel_left (u v : Vec4) : sub (add u v) u = v := by
  cases u; cases v
  simp [add, sub]

theorem unbasis_basis (a : Op) : unbasis (basis a) = some a := by
  cases a <;> rfl

end Vec4

structure BaryPoint where
  step : Nat
  scaled : Vec4
  deriving DecidableEq, Repr, BEq

def originBary : BaryPoint := { step := 0, scaled := Vec4.zero }

def stepBary (prev : BaryPoint) (a : Op) : BaryPoint :=
  { step := prev.step + 1, scaled := Vec4.add prev.scaled (Vec4.basis a) }

def forwardTrajectoryFrom (prev : BaryPoint) : List Op → List BaryPoint
  | [] => []
  | a :: rest =>
    let nxt := stepBary prev a
    nxt :: forwardTrajectoryFrom nxt rest

def forwardTrajectory (w : List Op) : List BaryPoint :=
  forwardTrajectoryFrom originBary w

def invertTrajectoryFrom (prev : BaryPoint) : List BaryPoint → Option (List Op)
  | [] => some []
  | cur :: rest =>
    if cur.step = prev.step + 1 then
      match Vec4.unbasis (Vec4.sub cur.scaled prev.scaled) with
      | some a =>
        match invertTrajectoryFrom cur rest with
        | some ops => some (a :: ops)
        | none => none
      | none => none
    else
      none

def invertTrajectory (traj : List BaryPoint) : Option (List Op) :=
  invertTrajectoryFrom originBary traj

theorem invertTrajectoryFrom_forwardTrajectoryFrom (prev : BaryPoint) (w : List Op) :
    invertTrajectoryFrom prev (forwardTrajectoryFrom prev w) = some w := by
  induction w generalizing prev with
  | nil => rfl
  | cons a rest ih =>
    simp [forwardTrajectoryFrom, invertTrajectoryFrom, stepBary,
          Vec4.sub_add_cancel_left, Vec4.unbasis_basis, ih]

theorem invert_trajectory_exact (w : List Op) :
    invertTrajectory (forwardTrajectory w) = some w :=
  invertTrajectoryFrom_forwardTrajectoryFrom originBary w

def countVec : List Op → Vec4
  | [] => Vec4.zero
  | a :: rest => Vec4.add (Vec4.basis a) (countVec rest)

/-! ### Mirrors of `ShadowsSpace001FreezeOrder` projections -/

structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

inductive TernaryOwner where
  | none : TernaryOwner
  | exactThirds (numA numB numU : Nat) : TernaryOwner
  deriving DecidableEq, Repr

def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

/-- Canonical projection of an ordered wire into its dyadic/ternary centroid readout. -/
def dyadicCentroidOfWire : List Op → Weight3
  | [.D, .B] => ⟨1, 1, 2, 4⟩   -- B(B(a,b),c)
  | [.B, .D] => ⟨2, 1, 1, 4⟩   -- B(a,B(b,c)) / depth-1 unfinished thirds
  | [.T]     => ⟨2, 1, 0, 3⟩   -- exact ternary T split
  | _        => ⟨0, 0, 1, 1⟩

/-- Canonical projection of an ordered wire into its ternary `T` ownership record. -/
def ternaryOwnerOfWire : List Op → TernaryOwner
  | [.T] => .exactThirds 2 1 0
  | _    => .none

/-- Soundness: `dyadicCentroidOfWire` factors through `invertTrajectory ∘ forwardTrajectory`. -/
theorem dyadic_factors_through_wire (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map dyadicCentroidOfWire =
    some (dyadicCentroidOfWire w) := by
  rw [invert_trajectory_exact]
  rfl

/-- Soundness: `ternaryOwnerOfWire` factors through `invertTrajectory ∘ forwardTrajectory`. -/
theorem ternary_factors_through_wire (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map ternaryOwnerOfWire =
    some (ternaryOwnerOfWire w) := by
  rw [invert_trajectory_exact]
  rfl

def wLeft : List Op := [.D, .B]
def wRight : List Op := [.B, .D]
def wTern : List Op := [.T]

/-! ## Created bridge definitions -/

open Real Finset
open scoped BigOperators

/-- The ordered wire history of gfy. -/
abbrev History := List Op

/-- A readout is any deterministic function of the history. -/
abbrev Readout (β : Type) := History → β

/-- The 2:1 ratio frame of gfy, as a Boolean readout. -/
def ratioReadout : Readout Bool := fun w =>
  decide (0 < (dyadicCentroidOfWire w).wb ∧
    (dyadicCentroidOfWire w).wa = 2 * (dyadicCentroidOfWire w).wb)

theorem ratioReadout_iff (w : History) :
    ratioReadout w = true ↔ ratioTwoToOne (dyadicCentroidOfWire w) := by
  unfold ratioReadout ratioTwoToOne
  exact decide_eq_true_iff

/-- Apply a readout to a recorded trajectory through gfy's decoder. -/
def readTrajectory {β : Type} (q : Readout β) (traj : List BaryPoint) : Option β :=
  (invertTrajectory traj).map q

/-- Information (in nats) that readout `q` loses about a history drawn uniformly from `S`. -/
noncomputable def lostInfo {β : Type} (S : Finset History) (q : Readout β) : ℝ :=
  S.condEntropy id q

/-- The three witness histories of gfy. -/
def witnesses : Finset History := {wLeft, wRight, wTern}

/-! ## General facts about gln's finite entropy -/

section General
variable {Ω α β : Type} {S : Finset Ω} {X : Ω → α} {Y : Ω → β}

theorem condEntropy_nonneg : 0 ≤ S.condEntropy X Y :=
  expect_nonneg fun _ _ => surprisal_nonneg _

/-- Finite form of gln's `entropy_le_of_factorsThrough`. -/
theorem finset_entropy_le_of_factorsThrough (h : Y.FactorsThrough X) :
    S.entropy Y ≤ S.entropy X := by
  rw [entropy_eq_add_condEntropy h]
  exact le_add_of_nonneg_right condEntropy_nonneg

theorem finset_entropy_eq_of_mutual (h₁ : Y.FactorsThrough X) (h₂ : X.FactorsThrough Y) :
    S.entropy Y = S.entropy X :=
  le_antisymm (finset_entropy_le_of_factorsThrough h₁) (finset_entropy_le_of_factorsThrough h₂)

/-- If two points of `S` agree on `Y` but differ on `X`, then `Y` has strictly less entropy. -/
theorem finset_entropy_lt_of_collision (h : Y.FactorsThrough X) {u v : Ω}
    (hu : u ∈ S) (hv : v ∈ S) (hY : Y u = Y v) (hX : X u ≠ X v) :
    S.entropy Y < S.entropy X := by
  rw [entropy_eq_add_condEntropy h]
  refine lt_add_of_pos_right _ (expect_pos' (fun _ _ => surprisal_nonneg _) ⟨u, hu, ?_⟩)
  have hmem : u ∈ S.fibre Y u := mem_fibre.2 ⟨hu, rfl⟩
  have hsub : (S.fibre Y u).fibre X u ⊂ S.fibre Y u := by
    refine (ssubset_iff_of_subset (fibre_subset u)).2 ⟨v, mem_fibre.2 ⟨hv, hY.symm⟩, ?_⟩
    intro hc
    exact hX (mem_fibre.1 hc).2.symm
  show 0 < (S.fibre Y u).surprisal X (X u)
  rw [surprisal_eq_log_sub hmem, sub_pos]
  exact log_lt_log (Nat.cast_pos.2 (fibre_nonempty hmem).card_pos)
    (Nat.cast_lt.2 (card_lt_card hsub))

end General

/-! ## The bridge -/

variable {β : Type}

/-- Main statement: no readout carries more information than the history. -/
theorem readout_entropy_le_history (S : Finset History) (q : Readout β) :
    S.entropy q ≤ S.entropy (id : History → History) :=
  finset_entropy_le_of_factorsThrough fun _ _ h => congrArg q h

/-- Exact accounting, by gln's `Finset.entropy_eq_add_condEntropy`. -/
theorem history_entropy_eq_readout_add_lost (S : Finset History) (q : Readout β) :
    S.entropy (id : History → History) = S.entropy q + lostInfo S q :=
  entropy_eq_add_condEntropy fun _ _ h => congrArg q h

/-- The same bound for any locally determined random history, by gln's
`Discrete.entropy_le_of_factorsThrough`. -/
theorem random_readout_entropy_le_history {W : Discrete.SampleSpace → History}
    (hW : Discrete.IsLocal W) (q : Readout β) :
    Discrete.entropy (q ∘ W) ≤ Discrete.entropy W :=
  Discrete.entropy_le_of_factorsThrough hW fun _ _ h => congrArg q h

theorem forwardTrajectory_injective : Function.Injective forwardTrajectory := by
  intro u v h
  have hu := invert_trajectory_exact u
  rw [h, invert_trajectory_exact] at hu
  exact (Option.some.inj hu).symm

/-- gfy's trajectory keeps all the information in the history. -/
theorem trajectory_entropy_eq_history (S : Finset History) :
    S.entropy forwardTrajectory = S.entropy (id : History → History) :=
  finset_entropy_eq_of_mutual (fun _ _ h => congrArg forwardTrajectory h)
    (fun _ _ h => forwardTrajectory_injective h)

theorem random_trajectory_entropy_eq_history (W : Discrete.SampleSpace → History) :
    Discrete.entropy (forwardTrajectory ∘ W) = Discrete.entropy W :=
  Discrete.entropy_comp_injective forwardTrajectory_injective

theorem readTrajectory_forward (q : Readout β) (w : History) :
    readTrajectory q (forwardTrajectory w) = some (q w) := by
  unfold readTrajectory
  rw [invert_trajectory_exact]
  rfl

/-- Every readout factors through the trajectory, in Mathlib's sense. -/
theorem readout_factorsThrough_trajectory (q : Readout β) :
    Function.FactorsThrough q forwardTrajectory :=
  forwardTrajectory_injective.factorsThrough q

/-- A collision inside `S` makes the loss strictly positive. -/
theorem readout_entropy_lt_history {S : Finset History} {q : Readout β} {u v : History}
    (hu : u ∈ S) (hv : v ∈ S) (hq : q u = q v) (hne : u ≠ v) :
    S.entropy q < S.entropy forwardTrajectory :=
  finset_entropy_lt_of_collision (readout_factorsThrough_trajectory q) hu hv hq
    fun h => hne (forwardTrajectory_injective h)

/-- gfy's `trajectory_strictly_refines_both`, restated in entropy. -/
theorem trajectory_strictly_more_entropy (S : Finset History)
    (hL : wLeft ∈ S) (hR : wRight ∈ S) (hT : wTern ∈ S) :
    S.entropy forwardTrajectory = S.entropy (id : History → History) ∧
    S.entropy ternaryOwnerOfWire < S.entropy forwardTrajectory ∧
    S.entropy countVec < S.entropy forwardTrajectory ∧
    S.entropy ratioReadout < S.entropy forwardTrajectory :=
  ⟨trajectory_entropy_eq_history S,
    readout_entropy_lt_history hL hR rfl (by decide),
    readout_entropy_lt_history hL hR (by decide) (by decide),
    readout_entropy_lt_history hR hT (by decide) (by decide)⟩

/-- Non-vacuity: the hypotheses hold on gfy's three witnesses. -/
theorem witnesses_strict :
    witnesses.entropy forwardTrajectory = witnesses.entropy (id : History → History) ∧
    witnesses.entropy ternaryOwnerOfWire < witnesses.entropy forwardTrajectory ∧
    witnesses.entropy countVec < witnesses.entropy forwardTrajectory ∧
    witnesses.entropy ratioReadout < witnesses.entropy forwardTrajectory :=
  trajectory_strictly_more_entropy witnesses (by decide) (by decide) (by decide)

/-- The centroid readout itself is injective on the three witnesses, but collides elsewhere. -/
theorem centroid_collides :
    dyadicCentroidOfWire [.D] = dyadicCentroidOfWire [.R] ∧ ([.D] : History) ≠ [.R] :=
  ⟨rfl, by decide⟩

theorem centroid_entropy_lt :
    ({[.D], [.R]} : Finset History).entropy dyadicCentroidOfWire <
      ({[.D], [.R]} : Finset History).entropy forwardTrajectory :=
  readout_entropy_lt_history (u := [.D]) (v := [.R]) (by decide) (by decide) rfl (by decide)

/-- A single site of modulus 3 on gln's sample space. -/
def witnessSite : Discrete.Site := (3, 0)

/-- A concrete random history: one of gfy's three witnesses, chosen by `witnessSite`. -/
def randomWitness (ω : Discrete.SampleSpace) : History :=
  if (ω witnessSite).val = 0 then wLeft else if (ω witnessSite).val = 1 then wRight else wTern

theorem randomWitness_isLocal : Discrete.IsLocal randomWitness :=
  ⟨{witnessSite}, fun _ _ h => by
    simp only [randomWitness, h witnessSite (by simp)]⟩

theorem randomWitness_bound :
    Discrete.entropy (countVec ∘ randomWitness) ≤ Discrete.entropy randomWitness :=
  random_readout_entropy_le_history randomWitness_isLocal countVec

end ReadoutHistoryBridge

#print axioms ReadoutHistoryBridge.readout_entropy_le_history
#print axioms ReadoutHistoryBridge.history_entropy_eq_readout_add_lost
#print axioms ReadoutHistoryBridge.random_readout_entropy_le_history
#print axioms ReadoutHistoryBridge.trajectory_entropy_eq_history
#print axioms ReadoutHistoryBridge.random_trajectory_entropy_eq_history
#print axioms ReadoutHistoryBridge.readTrajectory_forward
#print axioms ReadoutHistoryBridge.readout_factorsThrough_trajectory
#print axioms ReadoutHistoryBridge.ratioReadout_iff
#print axioms ReadoutHistoryBridge.readout_entropy_lt_history
#print axioms ReadoutHistoryBridge.trajectory_strictly_more_entropy
#print axioms ReadoutHistoryBridge.witnesses_strict
#print axioms ReadoutHistoryBridge.centroid_collides
#print axioms ReadoutHistoryBridge.centroid_entropy_lt
#print axioms ReadoutHistoryBridge.randomWitness_bound
