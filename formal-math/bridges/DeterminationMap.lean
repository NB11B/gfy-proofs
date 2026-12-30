import ModelOfMath
import PredictedBridges
import Prereg001Graph
import Prereg001Other
import FrontierBUnique
import ShortestRouteBlockers
import CostModelSeparation

/-!
# A determination map

The user described the aim of this work as "mapping the deterministic nature of math".
This file builds such a map out of the constructions already formalized in the bridges.

* A domain is a fixed type H of inputs. A node is a function A : H → O out of that domain.
* Arrow A → B: B is determined by A, i.e. B = f ∘ A for some f (det_iff_comp).
* Non-arrow A ↛ B: an explicit pair x, y with A x = A y and B x ≠ B y.
* For each domain a Boolean matrix is stated and one theorem, matrix_sound, proves that
  every cell, including the diagonal, agrees with determination. Arrows are derived from
  named direct arrows by transitivity; every non-arrow cell carries an explicit pair.

Modeling choices (Grok Bot's, not the paper's): the choice of domains and of nodes, the
restrictions placed on some domains, the fixed parameters (two seeds, the guard R(0; [2,3]),
window 10, axis 2), and the nodes marked as introduced here. An arrow is a statement about
its domain only; restricting a domain can create arrows.

Nodes are compared only inside one domain. The last section records proved encodings
between domains. They are not arrows between nodes of different domains.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DeterminationMap

open ModelOfMath (KnownFrom Refines)

/-! ## 0. The relation and the certificate -/

section Core
variable {H O P Q : Type}

/-- A determines B. Same relation as ModelOfMath.Refines. -/
def Det (A : H → O) (B : H → P) : Prop := ∀ x y, A x = A y → B x = B y

theorem det_iff_refines (A : H → O) (B : H → P) : Det A B ↔ Refines A B := Iff.rfl

theorem det_iff_factorsThrough (A : H → O) (B : H → P) : Det A B ↔ B.FactorsThrough A := Iff.rfl

/-- An arrow is a factorization B = f ∘ A. -/
theorem det_iff_comp [Nonempty P] (A : H → O) (B : H → P) : Det A B ↔ ∃ f : O → P, B = f ∘ A :=
  ⟨fun h => let ⟨f, hf⟩ := (ModelOfMath.knownFrom_iff_decoder A B).1 h; ⟨f, funext fun x => (hf x).symm⟩,
   fun ⟨f, hf⟩ x y h => by rw [hf]; exact congrArg f h⟩

/-- An arrow witnessed by an explicit decoder. -/
theorem det_of_comp {A : H → O} {B : H → P} (f : O → P) (h : ∀ x, f (A x) = B x) : Det A B :=
  fun x y e => by rw [← h x, ← h y, e]

theorem det_refl (A : H → O) : Det A A := fun _ _ h => h

theorem det_trans {A : H → O} {B : H → P} {C : H → Q} (h₁ : Det A B) (h₂ : Det B C) : Det A C :=
  fun x y h => h₂ x y (h₁ x y h)

/-- A non-arrow is exactly the existence of a separating pair. -/
theorem not_det_iff (A : H → O) (B : H → P) : ¬ Det A B ↔ ∃ x y, A x = A y ∧ B x ≠ B y := by
  simp only [Det, not_forall, exists_prop]

theorem not_det_of_pair {A : H → O} {B : H → P} (x y : H) (hA : A x = A y) (hB : B x ≠ B y) :
    ¬ Det A B := fun h => hB (h x y hA)

/-- Equivalence: arrows both ways. -/
def Same (A : H → O) (B : H → P) : Prop := Det A B ∧ Det B A

/-- The joint readout. -/
def both (A : H → O) (B : H → P) : H → O × P := fun x => (A x, B x)

/-- The joint readout is the least upper bound in the information order: C determines both
exactly when C determines the joint readout. -/
theorem det_both_iff (C : H → Q) (A : H → O) (B : H → P) :
    Det C (both A B) ↔ Det C A ∧ Det C B :=
  ⟨fun h => ⟨fun x y e => congrArg Prod.fst (h x y e), fun x y e => congrArg Prod.snd (h x y e)⟩,
   fun h x y e => Prod.ext (h.1 x y e) (h.2 x y e)⟩

/-- C is the join of A and B. -/
def IsJoin (C : H → Q) (A : H → O) (B : H → P) : Prop := Same C (both A B)

theorem IsJoin.universal {C : H → Q} {A : H → O} {B : H → P} (h : IsJoin C A B) {R : Type}
    (D : H → R) : Det D C ↔ Det D A ∧ Det D B := by
  rw [← det_both_iff]
  exact ⟨fun e => det_trans e h.1, fun e => det_trans e h.2⟩

/-- On a finite family, an arrow is gln's KnowsAt in its SeenBy form. -/
theorem det_iff_seenBy {S W M : Type} [Fintype S] (A : S → W) (B : S → M) :
    Det A B ↔ FanForestKnowsAt.SeenBy A B := FanForestKnowsAt.seenBy_iff.symm

/-- Restricting the domain keeps every arrow. -/
theorem det_restrict {H' : Type} {A : H → O} {B : H → P} (e : H' → H) (h : Det A B) :
    Det (A ∘ e) (B ∘ e) := fun x y => h (e x) (e y)

/-- A non-arrow seen through an encoding is a non-arrow on the target domain. -/
theorem not_det_of_restrict {H' : Type} {A : H → O} {B : H → P} (e : H' → H)
    (h : ¬ Det (A ∘ e) (B ∘ e)) : ¬ Det A B := fun d => h (det_restrict e d)

/-- A node with its codomain hidden. -/
structure Node (H : Type) where
  O : Type
  read : H → O
  ne : Nonempty O

def node (f : H → O) [ne : Nonempty O] : Node H := ⟨O, f, ne⟩

def Node.Det (a b : Node H) : Prop := DeterminationMap.Det a.read b.read

theorem Node.det_iff_comp (a b : Node H) : a.Det b ↔ ∃ f : a.O → b.O, b.read = f ∘ a.read :=
  have := b.ne; DeterminationMap.det_iff_comp a.read b.read

/-- A separating pair for the cell (i, j). -/
structure Sep (H : Type) (n : ℕ) where
  i : Fin n
  j : Fin n
  x : H
  y : H

def Sep.Holds {n : ℕ} (N : Fin n → Node H) (s : Sep H n) : Prop :=
  (N s.i).read s.x = (N s.i).read s.y ∧ (N s.j).read s.x ≠ (N s.j).read s.y

/-- Entry (i, j) of a table given as rows. -/
def cell {α : Type} {n : ℕ} (T : List (List α)) (d : α) (i j : Fin n) : α := (T.getD i []).getD j d

/-- One step of the derivation of an arrow cell: hop is a direct successor of i, and the
remaining distance from hop to j is smaller. -/
def arrowOK {n : ℕ} (E : List (Fin n × Fin n)) (M : Fin n → Fin n → Bool)
    (hop : Fin n → Fin n → Fin n) (dist : Fin n → Fin n → ℕ) (i j : Fin n) : Bool :=
  i == j || (E.contains (i, hop i j) && M (hop i j) j && decide (dist (hop i j) j < dist i j))

/-- A non-arrow cell (i, j) reuses the pair of a separation (a, b) with a → i and j → b. -/
def sepOK {n : ℕ} (S : List (Sep H n)) (M : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (i j : Fin n) : Bool :=
  match S[w i j]? with
  | some s => M s.i i && M j s.j
  | none => false

def check {n : ℕ} (E : List (Fin n × Fin n)) (S : List (Sep H n)) (M : Fin n → Fin n → Bool)
    (hop : Fin n → Fin n → Fin n) (dist w : Fin n → Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if M i j then arrowOK E M hop dist i j else sepOK S M w i j

theorem check_sound {n : ℕ} (N : Fin n → Node H) (E : List (Fin n × Fin n)) (S : List (Sep H n))
    (M : Fin n → Fin n → Bool) (hop : Fin n → Fin n → Fin n) (dist w : Fin n → Fin n → ℕ)
    (hE : ∀ e ∈ E, (N e.1).Det (N e.2)) (hS : ∀ s ∈ S, s.Holds N)
    (hc : check E S M hop dist w = true) (i j : Fin n) :
    (M i j = true ↔ (N i).Det (N j)) ∧
      (M i j = false → ∃ s ∈ S, (N i).read s.x = (N i).read s.y ∧ (N j).read s.x ≠ (N j).read s.y) := by
  have hcell : ∀ i j, (if M i j then arrowOK E M hop dist i j else sepOK S M w i j) = true := by
    intro i j
    simp only [check, List.all_eq_true] at hc
    exact hc i (List.mem_finRange i) j (List.mem_finRange j)
  have pos : ∀ k i j, dist i j = k → M i j = true → (N i).Det (N j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i j hk hm
      have h := hcell i j
      simp only [hm, ite_true, arrowOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        List.contains_iff_mem, decide_eq_true_eq] at h
      rcases h with rfl | ⟨⟨he, hm'⟩, hlt⟩
      · exact det_refl _
      · exact det_trans (hE _ he) (ih _ (hk ▸ hlt) _ _ rfl hm')
  have neg : ∀ i j, M i j = false →
      ∃ s ∈ S, (N i).read s.x = (N i).read s.y ∧ (N j).read s.x ≠ (N j).read s.y := by
    intro i j hm
    have h := hcell i j
    simp only [hm, Bool.false_eq_true, ite_false, sepOK] at h
    split at h
    · rename_i s hs
      simp only [Bool.and_eq_true] at h
      have hmem := List.mem_of_getElem? hs
      obtain ⟨h1, h2⟩ := hS s hmem
      exact ⟨s, hmem, pos _ _ _ rfl h.1 _ _ h1, fun e => h2 (pos _ _ _ rfl h.2 _ _ e)⟩
    · cases h
  refine ⟨⟨pos _ i j rfl, fun d => ?_⟩, neg i j⟩
  cases hm : M i j
  · obtain ⟨s, -, h1, h2⟩ := neg i j hm
    exact absurd (d _ _ h1) h2
  · rfl

end Core


/-! ## 1. Main domain: wire histories over D, T, B, R -/

namespace Wire
open ReadoutHistoryBridge

abbrev Hist := List Op

/-- The last point of a trajectory (the origin for the empty history). -/
def lastPt (t : List BaryPoint) : BaryPoint := t.getLastD originBary

def total (v : Vec4) : ℤ := v.d + v.t + v.b + v.r

/-- Decode a trajectory. -/
def decode (t : List BaryPoint) : Hist := (invertTrajectory t).getD []

theorem decode_traj (w : Hist) : decode (forwardTrajectory w) = w := by
  simp [decode, invert_trajectory_exact]

theorem lastPt_from (p : BaryPoint) (w : Hist) :
    (forwardTrajectoryFrom p w).getLastD p = ⟨p.step + w.length, Vec4.add p.scaled (countVec w)⟩ := by
  induction w generalizing p with
  | nil => obtain ⟨s, v⟩ := p; simp [forwardTrajectoryFrom, countVec, Vec4.add, Vec4.zero]
  | cons a w ih =>
    rw [forwardTrajectoryFrom, List.getLastD_cons, ih]
    simp only [stepBary, countVec, Vec4.add, List.length_cons, BaryPoint.mk.injEq, Vec4.mk.injEq]
    omega

theorem lastPt_traj (w : Hist) : lastPt (forwardTrajectory w) = ⟨w.length, countVec w⟩ := by
  have := lastPt_from originBary w
  have e : Vec4.add Vec4.zero (countVec w) = countVec w := by simp [Vec4.add, Vec4.zero]
  rw [show originBary.scaled = Vec4.zero from rfl, e] at this
  simpa [lastPt, forwardTrajectory, originBary] using this

theorem total_counts (w : Hist) : total (countVec w) = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [total] at ih ⊢
    cases a <;> simp only [countVec, Vec4.add, Vec4.basis, List.length_cons] <;> push_cast <;> omega

/-- The owner read off the centroid. -/
def ownerOf (c : Weight3) : TernaryOwner := if c = ⟨2, 1, 0, 3⟩ then .exactThirds 2 1 0 else .none

def ratioOf (c : Weight3) : Bool := decide (0 < c.wb ∧ c.wa = 2 * c.wb)

theorem centroid_cases (w : Hist) :
    (dyadicCentroidOfWire w = ⟨1, 1, 2, 4⟩ ∧ ternaryOwnerOfWire w = .none) ∨
    (dyadicCentroidOfWire w = ⟨2, 1, 1, 4⟩ ∧ ternaryOwnerOfWire w = .none) ∨
    (dyadicCentroidOfWire w = ⟨2, 1, 0, 3⟩ ∧ ternaryOwnerOfWire w = .exactThirds 2 1 0) ∨
    (dyadicCentroidOfWire w = ⟨0, 0, 1, 1⟩ ∧ ternaryOwnerOfWire w = .none) := by
  unfold dyadicCentroidOfWire ternaryOwnerOfWire
  split <;> simp_all

/-- The D and T letters of a history, in order. -/
def splitsOf (w : Hist) : List Op := w.filter fun o => decide (o = .D ∨ o = .T)

/-- Leaves added by the D and T letters. B and R are ignored. -/
def gainOf (v : Vec4) : ℤ := v.d + 2 * v.t

theorem counts_splits (w : Hist) :
    (countVec (splitsOf w)).d = (countVec w).d ∧ (countVec (splitsOf w)).t = (countVec w).t := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    cases a <;> simp_all [splitsOf, countVec, Vec4.add, Vec4.basis]

/-- The three Boolean views of ClassicalShadows.gfyViews, read together. -/
def viewsOf (w : Hist) : Bool × Bool × Bool :=
  (ClassicalShadowsBridge.gfyViews 0 w, ClassicalShadowsBridge.gfyViews 1 w,
    ClassicalShadowsBridge.gfyViews 2 w)

def viewsFrom (c : Weight3) (d : Bool) : Bool × Bool × Bool :=
  (ratioOf c, decide (ownerOf c ≠ .none), d)

theorem ownerOf_eq (w : Hist) : ownerOf (dyadicCentroidOfWire w) = ternaryOwnerOfWire w := by
  rcases centroid_cases w with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide

def history : Hist → Hist := id
def trajectory : Hist → List BaryPoint := forwardTrajectory
def bits : Hist → List (Bool × Bool) := List.map AssumedCircuit.opBits
def tail : Hist → List BaryPoint := fun w => (forwardTrajectory w).tail
def endpoint : Hist → BaryPoint := fun w => lastPt (forwardTrajectory w)
def counts : Hist → Vec4 := countVec
def len : Hist → ℤ := fun w => w.length
def centroid : Hist → Weight3 := dyadicCentroidOfWire
def owner : Hist → TernaryOwner := ternaryOwnerOfWire
def ratio : Hist → Bool := ratioReadout
def head : Hist → Option Op := List.head?
def startsD : Hist → Bool := fun w => decide (w.head? = some .D)
def numD : Hist → ℤ := fun w => (countVec w).d
def numT : Hist → ℤ := fun w => (countVec w).t
def hasD : Hist → Bool := ClassicalShadowsBridge.gfyViews 2
def splits : Hist → List Op := splitsOf
def splitGain : Hist → ℤ := fun w => gainOf (countVec w)
def views : Hist → Bool × Bool × Bool := viewsOf

instance : Nonempty Weight3 := ⟨⟨0, 0, 0, 0⟩⟩
instance : Nonempty TernaryOwner := ⟨.none⟩
instance : Nonempty BaryPoint := ⟨originBary⟩
instance : Nonempty Vec4 := ⟨Vec4.zero⟩

/-- The Boolean node startsD has the kernel of ClassicalShadows.startsD. -/
theorem startsD_same : Same startsD ClassicalShadowsBridge.startsD := by
  refine ⟨det_of_comp (fun b => if b then 1 else 0) fun w => by simp [startsD, ClassicalShadowsBridge.startsD], ?_⟩
  intro x y h
  simp only [startsD, ClassicalShadowsBridge.startsD] at *
  split_ifs at h <;> simp_all

theorem owner_hasOwner : Same owner (ClassicalShadowsBridge.gfyViews 1) := by
  refine ⟨fun x y h => congrArg (fun o => decide (o ≠ TernaryOwner.none)) h, fun x y h => ?_⟩
  have hx := centroid_cases x; have hy := centroid_cases y
  change decide (ternaryOwnerOfWire x ≠ .none) = decide (ternaryOwnerOfWire y ≠ .none) at h
  change ternaryOwnerOfWire x = ternaryOwnerOfWire y
  rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ <;>
    rcases hy with ⟨-, hy⟩ | ⟨-, hy⟩ | ⟨-, hy⟩ | ⟨-, hy⟩ <;> rw [hx, hy] at h ⊢ <;> simp at h

theorem counts_nonneg (w : Hist) :
    0 ≤ (countVec w).d ∧ 0 ≤ (countVec w).t ∧ 0 ≤ (countVec w).b ∧ 0 ≤ (countVec w).r := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp only [countVec, Vec4.add, Vec4.basis] <;> omega

theorem counts_single_T (w : Hist) : countVec w = ⟨0, 1, 0, 0⟩ ↔ w = [.T] := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have ht := total_counts w
  rw [h] at ht
  simp only [total] at ht
  obtain ⟨a, rfl⟩ : ∃ a, w = [a] := List.length_eq_one_iff.1 (by omega)
  cases a <;> first | rfl | exact absurd h (by decide)

theorem ownerFromCounts (w : Hist) :
    (if counts w = ⟨0, 1, 0, 0⟩ then TernaryOwner.exactThirds 2 1 0 else .none) = owner w := by
  simp only [counts, owner, counts_single_T]
  split_ifs with h
  · subst h; rfl
  · unfold ternaryOwnerOfWire; split <;> simp_all

theorem arrow_history_trajectory : Det history trajectory :=
  det_of_comp (forwardTrajectory) fun _ => rfl

theorem arrow_trajectory_history : Det trajectory history :=
  det_of_comp (decode) decode_traj

theorem arrow_history_bits : Det history bits :=
  det_of_comp (List.map AssumedCircuit.opBits) fun _ => rfl

theorem arrow_bits_history : Det bits history :=
  det_of_comp (List.map AssumedCircuit.bitsOp) fun w => by simp [bits, history, Function.comp_def, AssumedCircuit.bitsOp_opBits]

theorem arrow_trajectory_tail : Det trajectory tail :=
  det_of_comp (List.tail) fun _ => rfl

theorem arrow_trajectory_endpoint : Det trajectory endpoint :=
  det_of_comp (lastPt) fun _ => rfl

theorem arrow_endpoint_counts : Det endpoint counts :=
  det_of_comp (BaryPoint.scaled) fun w => by simp [endpoint, counts, lastPt_traj]

theorem arrow_counts_endpoint : Det counts endpoint :=
  det_of_comp (fun v => ⟨(total v).toNat, v⟩) fun w => by simp [endpoint, counts, lastPt_traj, total_counts]

theorem arrow_counts_len : Det counts len :=
  det_of_comp (total) total_counts

theorem arrow_history_centroid : Det history centroid :=
  det_of_comp (dyadicCentroidOfWire) fun _ => rfl

theorem arrow_centroid_owner : Det centroid owner :=
  det_of_comp (ownerOf) ownerOf_eq

theorem arrow_centroid_ratio : Det centroid ratio :=
  det_of_comp (ratioOf) fun _ => rfl

theorem arrow_counts_owner : Det counts owner :=
  det_of_comp (fun v => if v = ⟨0, 1, 0, 0⟩ then .exactThirds 2 1 0 else .none) ownerFromCounts

theorem arrow_history_head : Det history head :=
  det_of_comp (List.head?) fun _ => rfl

theorem arrow_head_startsD : Det head startsD :=
  det_of_comp (fun o => decide (o = some .D)) fun _ => rfl

theorem arrow_counts_numD : Det counts numD :=
  det_of_comp (Vec4.d) fun _ => rfl

theorem arrow_counts_numT : Det counts numT :=
  det_of_comp (Vec4.t) fun _ => rfl

theorem arrow_numD_hasD : Det numD hasD :=
  det_of_comp (fun d => decide (0 < d)) fun _ => rfl

theorem arrow_history_splits : Det history splits :=
  det_of_comp (splitsOf) fun _ => rfl

theorem arrow_splits_numD : Det splits numD :=
  det_of_comp (fun s => (countVec s).d) fun w => (counts_splits w).1

theorem arrow_splits_numT : Det splits numT :=
  det_of_comp (fun s => (countVec s).t) fun w => (counts_splits w).2

theorem arrow_counts_splitGain : Det counts splitGain :=
  det_of_comp (gainOf) fun _ => rfl

theorem arrow_splits_splitGain : Det splits splitGain :=
  det_of_comp (fun s => gainOf (countVec s)) fun w => by simp only [splits, splitGain, counts, gainOf, (counts_splits w).1, (counts_splits w).2]

theorem arrow_history_views : Det history views :=
  det_of_comp (viewsOf) fun _ => rfl

theorem arrow_views_ratio : Det views ratio :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_views_owner : Det views owner :=
  det_of_comp (fun v => if v.2.1 then .exactThirds 2 1 0 else .none) fun w => by
    change (if decide (ternaryOwnerOfWire w ≠ .none) then _ else _) = ternaryOwnerOfWire w
    rcases centroid_cases w with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem arrow_views_hasD : Det views hasD :=
  det_of_comp (fun v => v.2.2) fun _ => rfl

theorem sep_tail_len : tail ([.T]) = tail ([]) ∧ len ([.T]) ≠ len ([]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_owner : tail ([.T]) = tail ([.D]) ∧ owner ([.T]) ≠ owner ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_ratio : tail ([.D, .B]) = tail ([.B, .D]) ∧ ratio ([.D, .B]) ≠ ratio ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_startsD : tail ([.D, .B]) = tail ([.B, .D]) ∧ startsD ([.D, .B]) ≠ startsD ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_numT : tail ([.T]) = tail ([.D]) ∧ numT ([.T]) ≠ numT ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_hasD : tail ([.T]) = tail ([.D]) ∧ hasD ([.T]) ≠ hasD ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_tail_splitGain : tail ([.T]) = tail ([.D]) ∧ splitGain ([.T]) ≠ splitGain ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_endpoint_tail : endpoint ([.D, .D, .T]) = endpoint ([.D, .T, .D]) ∧ tail ([.D, .D, .T]) ≠ tail ([.D, .T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_endpoint_ratio : endpoint ([.D, .B]) = endpoint ([.B, .D]) ∧ ratio ([.D, .B]) ≠ ratio ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_endpoint_startsD : endpoint ([.D, .B]) = endpoint ([.B, .D]) ∧ startsD ([.D, .B]) ≠ startsD ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_endpoint_splits : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ splits ([.D, .T]) ≠ splits ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_owner : len ([.T]) = len ([.D]) ∧ owner ([.T]) ≠ owner ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_numT : len ([.T]) = len ([.D]) ∧ numT ([.T]) ≠ numT ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_hasD : len ([.T]) = len ([.D]) ∧ hasD ([.T]) ≠ hasD ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_splitGain : len ([.T]) = len ([.D]) ∧ splitGain ([.T]) ≠ splitGain ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_tail : centroid ([.D]) = centroid ([.D, .T]) ∧ tail ([.D]) ≠ tail ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_len : centroid ([.D]) = centroid ([.D, .T]) ∧ len ([.D]) ≠ len ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_startsD : centroid ([.D]) = centroid ([.R]) ∧ startsD ([.D]) ≠ startsD ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_numT : centroid ([.D]) = centroid ([.D, .T]) ∧ numT ([.D]) ≠ numT ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_hasD : centroid ([.D]) = centroid ([.R]) ∧ hasD ([.D]) ≠ hasD ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_centroid_splitGain : centroid ([.D]) = centroid ([.R]) ∧ splitGain ([.D]) ≠ splitGain ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_ratio_owner : ratio ([.B, .D]) = ratio ([.T]) ∧ owner ([.B, .D]) ≠ owner ([.T]) :=
  ⟨by decide, by decide⟩

theorem sep_head_tail : head ([.D, .B]) = head ([.D]) ∧ tail ([.D, .B]) ≠ tail ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_head_len : head ([.D, .B]) = head ([.D]) ∧ len ([.D, .B]) ≠ len ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_head_owner : head ([.T]) = head ([.T, .D]) ∧ owner ([.T]) ≠ owner ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_head_ratio : head ([.T]) = head ([.T, .D]) ∧ ratio ([.T]) ≠ ratio ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_head_numT : head ([.D, .B]) = head ([.D, .T]) ∧ numT ([.D, .B]) ≠ numT ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_head_hasD : head ([.T]) = head ([.T, .D]) ∧ hasD ([.T]) ≠ hasD ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_head_splitGain : head ([.D, .B]) = head ([.D, .T]) ∧ splitGain ([.D, .B]) ≠ splitGain ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_startsD_head : startsD ([.B, .D]) = startsD ([.T]) ∧ head ([.B, .D]) ≠ head ([.T]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_numT : numD ([.T]) = numD ([.R]) ∧ numT ([.T]) ≠ numT ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_splitGain : numD ([.T]) = numD ([.R]) ∧ splitGain ([.T]) ≠ splitGain ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_hasD : numT ([.D, .B]) = numT ([.R]) ∧ hasD ([.D, .B]) ≠ hasD ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_splitGain : numT ([.D, .B]) = numT ([.R]) ∧ splitGain ([.D, .B]) ≠ splitGain ([.R]) :=
  ⟨by decide, by decide⟩

theorem sep_splits_tail : splits ([.D, .B]) = splits ([.D]) ∧ tail ([.D, .B]) ≠ tail ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_splits_len : splits ([.D, .B]) = splits ([.D]) ∧ len ([.D, .B]) ≠ len ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_splits_owner : splits ([.T]) = splits ([.T, .B]) ∧ owner ([.T]) ≠ owner ([.T, .B]) :=
  ⟨by decide, by decide⟩

theorem sep_splits_ratio : splits ([.D, .B]) = splits ([.B, .D]) ∧ ratio ([.D, .B]) ≠ ratio ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_splits_startsD : splits ([.D, .B]) = splits ([.B, .D]) ∧ startsD ([.D, .B]) ≠ startsD ([.B, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_splitGain_numT : splitGain ([.T]) = splitGain ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_splitGain_hasD : splitGain ([.T]) = splitGain ([.D, .D]) ∧ hasD ([.T]) ≠ hasD ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_tail : views ([.D, .B]) = views ([.D]) ∧ tail ([.D, .B]) ≠ tail ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_len : views ([.D, .B]) = views ([.D]) ∧ len ([.D, .B]) ≠ len ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_centroid : views ([.D, .B]) = views ([.D]) ∧ centroid ([.D, .B]) ≠ centroid ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_startsD : views ([.D, .B]) = views ([.T, .D]) ∧ startsD ([.D, .B]) ≠ startsD ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_numD : views ([.D, .B]) = views ([.D, .D]) ∧ numD ([.D, .B]) ≠ numD ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_views_numT : views ([.D, .B]) = views ([.D, .T]) ∧ numT ([.D, .B]) ≠ numT ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_views_splitGain : views ([.D, .B]) = views ([.D, .T]) ∧ splitGain ([.D, .B]) ≠ splitGain ([.D, .T]) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 18) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views].getD i (node history)

def edges : List (Fin 18 × Fin 18) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 7), (7, 8), (7, 9), (5, 8), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 17), (17, 9), (17, 8), (17, 14)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_trajectory, arrow_trajectory_history, arrow_history_bits, arrow_bits_history, arrow_trajectory_tail, arrow_trajectory_endpoint, arrow_endpoint_counts, arrow_counts_endpoint, arrow_counts_len, arrow_history_centroid, arrow_centroid_owner, arrow_centroid_ratio, arrow_counts_owner, arrow_history_head, arrow_head_startsD, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_numD, arrow_splits_numT, arrow_counts_splitGain, arrow_splits_splitGain, arrow_history_views, arrow_views_ratio, arrow_views_owner, arrow_views_hasD⟩

def seps : List (Sep (Hist) 18) := [
  ⟨3, 6, [.T], []⟩,
  ⟨3, 8, [.T], [.D]⟩,
  ⟨3, 9, [.D, .B], [.B, .D]⟩,
  ⟨3, 11, [.D, .B], [.B, .D]⟩,
  ⟨3, 13, [.T], [.D]⟩,
  ⟨3, 14, [.T], [.D]⟩,
  ⟨3, 16, [.T], [.D]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 9, [.D, .B], [.B, .D]⟩,
  ⟨4, 11, [.D, .B], [.B, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨6, 8, [.T], [.D]⟩,
  ⟨6, 13, [.T], [.D]⟩,
  ⟨6, 14, [.T], [.D]⟩,
  ⟨6, 16, [.T], [.D]⟩,
  ⟨7, 3, [.D], [.D, .T]⟩,
  ⟨7, 6, [.D], [.D, .T]⟩,
  ⟨7, 11, [.D], [.R]⟩,
  ⟨7, 13, [.D], [.D, .T]⟩,
  ⟨7, 14, [.D], [.R]⟩,
  ⟨7, 16, [.D], [.R]⟩,
  ⟨9, 8, [.B, .D], [.T]⟩,
  ⟨10, 3, [.D, .B], [.D]⟩,
  ⟨10, 6, [.D, .B], [.D]⟩,
  ⟨10, 8, [.T], [.T, .D]⟩,
  ⟨10, 9, [.T], [.T, .D]⟩,
  ⟨10, 13, [.D, .B], [.D, .T]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨10, 16, [.D, .B], [.D, .T]⟩,
  ⟨11, 10, [.B, .D], [.T]⟩,
  ⟨12, 13, [.T], [.R]⟩,
  ⟨12, 16, [.T], [.R]⟩,
  ⟨13, 14, [.D, .B], [.R]⟩,
  ⟨13, 16, [.D, .B], [.R]⟩,
  ⟨15, 3, [.D, .B], [.D]⟩,
  ⟨15, 6, [.D, .B], [.D]⟩,
  ⟨15, 8, [.T], [.T, .B]⟩,
  ⟨15, 9, [.D, .B], [.B, .D]⟩,
  ⟨15, 11, [.D, .B], [.B, .D]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D, .B], [.D]⟩,
  ⟨17, 6, [.D, .B], [.D]⟩,
  ⟨17, 7, [.D, .B], [.D]⟩,
  ⟨17, 11, [.D, .B], [.T, .D]⟩,
  ⟨17, 12, [.D, .B], [.D, .D]⟩,
  ⟨17, 13, [.D, .B], [.D, .T]⟩,
  ⟨17, 16, [.D, .B], [.D, .T]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_tail_len, sep_tail_owner, sep_tail_ratio, sep_tail_startsD, sep_tail_numT, sep_tail_hasD, sep_tail_splitGain, sep_endpoint_tail, sep_endpoint_ratio, sep_endpoint_startsD, sep_endpoint_splits, sep_len_owner, sep_len_numT, sep_len_hasD, sep_len_splitGain, sep_centroid_tail, sep_centroid_len, sep_centroid_startsD, sep_centroid_numT, sep_centroid_hasD, sep_centroid_splitGain, sep_ratio_owner, sep_head_tail, sep_head_len, sep_head_owner, sep_head_ratio, sep_head_numT, sep_head_hasD, sep_head_splitGain, sep_startsD_head, sep_numD_numT, sep_numD_splitGain, sep_numT_hasD, sep_numT_splitGain, sep_splits_tail, sep_splits_len, sep_splits_owner, sep_splits_ratio, sep_splits_startsD, sep_splitGain_numT, sep_splitGain_hasD, sep_views_tail, sep_views_len, sep_views_centroid, sep_views_startsD, sep_views_numD, sep_views_numT, sep_views_splitGain⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false],
  [false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true]]

def hops : List (List (Fin 18)) := [
  [0, 1, 2, 1, 1, 1, 1, 7, 7, 7, 10, 10, 15, 15, 17, 15, 15, 17],
  [0, 1, 0, 3, 4, 4, 4, 0, 4, 0, 0, 0, 4, 4, 0, 0, 4, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 5, 5, 4, 5, 4, 4, 4, 5, 5, 5, 4, 5, 4],
  [5, 5, 5, 5, 4, 5, 6, 5, 8, 5, 5, 5, 12, 13, 12, 5, 16, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10, 10, 10],
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 12, 12, 12],
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
  [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 12, 13, 12, 15, 16, 15],
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16],
  [17, 17, 17, 17, 17, 17, 17, 17, 8, 9, 17, 17, 17, 17, 14, 17, 17, 17]]

def dists : List (List ℕ) := [
  [0, 1, 1, 2, 2, 3, 4, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1],
  [1, 0, 2, 1, 1, 2, 3, 2, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2],
  [1, 2, 0, 3, 3, 4, 5, 2, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 2, 2, 3, 0, 2, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 2, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 3, 5, 4, 5, 4, 6, 1],
  [7, 7, 7, 7, 0, 0, 0, 8, 0, 8, 9, 9, 0, 0, 0, 10, 0, 8],
  [7, 7, 7, 7, 0, 0, 0, 8, 0, 8, 9, 9, 0, 0, 0, 10, 0, 8],
  [7, 7, 7, 7, 11, 11, 0, 8, 11, 8, 9, 9, 13, 12, 13, 10, 14, 8],
  [15, 15, 15, 15, 16, 16, 16, 0, 0, 0, 17, 17, 19, 18, 19, 18, 20, 19],
  [7, 7, 7, 7, 16, 16, 16, 8, 0, 8, 9, 9, 19, 18, 19, 10, 20, 8],
  [15, 15, 15, 15, 16, 16, 16, 21, 21, 0, 17, 17, 19, 18, 19, 18, 20, 19],
  [22, 22, 22, 22, 23, 23, 23, 24, 24, 25, 0, 0, 27, 26, 27, 26, 28, 24],
  [22, 22, 22, 22, 23, 23, 23, 24, 24, 25, 29, 0, 27, 26, 27, 26, 28, 24],
  [7, 7, 7, 7, 30, 30, 35, 8, 36, 8, 9, 9, 0, 30, 0, 10, 31, 8],
  [7, 7, 7, 7, 32, 32, 35, 8, 36, 8, 9, 9, 32, 0, 32, 10, 33, 8],
  [7, 7, 7, 7, 30, 30, 35, 8, 36, 8, 9, 9, 45, 30, 0, 10, 31, 8],
  [34, 34, 34, 34, 35, 35, 35, 36, 36, 37, 38, 38, 0, 0, 0, 0, 0, 36],
  [7, 7, 7, 7, 35, 35, 35, 8, 36, 8, 9, 9, 40, 39, 40, 10, 0, 8],
  [41, 41, 41, 41, 42, 42, 42, 43, 0, 0, 44, 44, 45, 46, 0, 45, 47, 0]]

def matrix (i j : Fin 18) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 18) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


/-! ### Joins on the main domain -/

/-- The trajectory is an upper bound of centroid and owner, but not their join. -/
theorem trajectory_upper_bound : Det trajectory (both centroid owner) :=
  (det_both_iff _ _ _).2 ⟨det_trans arrow_trajectory_history arrow_history_centroid,
    det_trans arrow_trajectory_history (det_trans arrow_history_centroid arrow_centroid_owner)⟩

theorem trajectory_not_join : ¬ IsJoin trajectory centroid owner := fun h =>
  not_det_of_pair (A := both centroid owner) (B := trajectory) [.D] [.R] rfl (by decide) h.2

/-- The join of centroid and owner is the centroid itself. -/
theorem centroid_is_join : IsJoin centroid centroid owner :=
  ⟨(det_both_iff _ _ _).2 ⟨det_refl _, arrow_centroid_owner⟩, det_of_comp Prod.fst fun _ => rfl⟩

/-- Even on gfy's three witness histories alone, the centroid determines the history. -/
theorem centroid_on_witnesses :
    Det (fun i => centroid (ClassicalShadowsBridge.gfyHist i)) ClassicalShadowsBridge.gfyHist := by
  intro i j; revert i j; decide

/-- The join of the three views with the counts still misses the history. -/
theorem counts_views_not_history : ¬ Det (both counts views) history :=
  not_det_of_pair [.D, .T] [.T, .D] (by decide) (by decide)

/-- d + 2t is determined by the pair (numD, numT). -/
theorem numD_numT_gain : Det (both numD numT) splitGain :=
  det_of_comp (fun p => p.1 + 2 * p.2) fun _ => rfl

/-- The views are determined by the pair (centroid, hasD). -/
theorem centroid_hasD_views : Det (both centroid hasD) views :=
  det_of_comp (fun p => viewsFrom p.1 p.2) fun w => by
    change (ratioOf _, decide (ownerOf (dyadicCentroidOfWire w) ≠ .none), _) = _
    rw [ownerOf_eq]; rfl

/-- The counts together with the tail do not give the history back. -/
theorem counts_tail_not_history : ¬ Det (both counts tail) history :=
  not_det_of_pair [.D, .T] [.T, .D] (by decide) (by decide)

end Wire



/-! ## 2. Routing: D/T words -/

namespace Route
open ShortestRouteBridge

def word : Word → Word := id
def path : Word → Σ n, ShortestRouteBridge.Path 1 n := seedEquiv.symm
def counts : Word → ℕ × ℕ := fun w => (nD w, nT w)
def bag : Word → Multiset Split := fun w => (w : Multiset Split)
def numD : Word → ℕ := nD
def numT : Word → ℕ := nT
def len : Word → ℕ := List.length
def gainN : Word → ℕ := gain
def leafN : Word → ℕ := leaves
def canon : Word → Word := fun w => greedy (gain w)
/-- The shortest distance, in its closed form; distN_eq ties it to ShortestRoute.dist. -/
def distN : Word → ℕ := fun w => halfCeil (gain w)
def odd : Word → ℕ := fun w => gain w % 2
def isShortest : Word → Bool := fun w => decide (w.length ≤ halfCeil (gain w))
def routes : Word → ℕ := fun w => (FrontierBIncrement.words (gain w)).length
def chainForest : Word → FanForestKnowsAt.Forest := fun w => Prereg001Graph.chain (FanForestKnowsAt.seeds 1) 0 w
def chainFans : Word → ℕ := fun w => (chainForest w).fans.length
def chainLeaves : Word → ℕ := fun w => FanForestKnowsAt.count (chainForest w)

instance : Nonempty (Σ n, ShortestRouteBridge.Path 1 n) := ⟨⟨1, .nil 1⟩⟩
instance : Nonempty FanForestKnowsAt.Forest := ⟨FanForestKnowsAt.seeds 1⟩

def canonOf (c : ℕ × ℕ) : Word := List.replicate c.2 .T ++ List.replicate c.1 .D

theorem chain_splits' (w : Word) : FanForestKnowsAt.Splits (FanForestKnowsAt.seeds 1) w (chainForest w) :=
  Prereg001Graph.chain_splits w _ 0 (by decide)

theorem chainFans_eq (w : Word) : chainFans w = w.length := by
  have := (Prereg001Graph.Splits.inv (chain_splits' w) (FanForestKnowsAt.wf_seeds 1)).2.2
  simpa [chainFans, FanForestKnowsAt.seeds] using this

theorem chainLeaves_eq (w : Word) : chainLeaves w = leaves w := (chain_splits' w).count_eq

theorem isShortest_eq (w : Word) : decide (nD w ≤ 1) = isShortest w := by
  have := gain_eq w; have := length_eq w
  unfold isShortest halfCeil
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega

theorem distN_eq (w : Word) : ShortestRouteBridge.dist 1 (leaves w) = distN w := Prereg001Graph.dist_leaves w

/-- Read a chain back from its receipts: the first split is at 0, each later one at the
first exit of the previous fan. -/
def readChain (r : ℕ → Option (List ℕ)) : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, v => match r v with
    | some [c, _] => .D :: readChain r k c
    | some [c, _, _] => .T :: readChain r k c
    | _ => []

open Prereg001Graph (live_splitAt_new)

open FanForestKnowsAt in
theorem chain_frame (w : Word) : ∀ (f : Forest) (v u : ℕ), WF f → v ∈ f.live → u ≠ v → u < f.next →
    receipt (Prereg001Graph.chain f v w) u = receipt f u := by
  induction w with
  | nil => intros; rfl
  | cons s w ih =>
    intro f v u hw hv hu hlt
    have hc : f.next ∈ (splitAt f s v).live := live_splitAt_new f s v (i := 0) (by cases s <;> decide)
    rw [Prereg001Graph.chain, ih _ _ u (wf_splitAt hw s hv) hc (by dsimp only [Addr] at *; omega) (by simp only [splitAt]; dsimp only [Addr] at *; omega)]
    simp [receipt, splitAt, lookup, Ne.symm hu]

open FanForestKnowsAt in
theorem readChain_chain (w : Word) : ∀ (f : Forest) (v k : ℕ), WF f → v ∈ f.live → w.length < k →
    readChain (receipt (Prereg001Graph.chain f v w)) k v = w := by
  induction w with
  | nil =>
    intro f v k hw hv hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have : receipt f v = none := lookup_eq_none_iff.2 fun r hr e => hw.src_closed r hr (e ▸ hv)
    simp [Prereg001Graph.chain, readChain, this]
  | cons s w ih =>
    intro f v k hw hv hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hc : f.next ∈ (splitAt f s v).live := live_splitAt_new f s v (i := 0) (by cases s <;> decide)
    have hw' := wf_splitAt hw s hv
    have hlt := hw.live_lt v hv
    have hr : receipt (Prereg001Graph.chain (splitAt f s v) f.next w) v = some (fresh f.next (arity s)) := by
      rw [chain_frame w _ _ v hw' hc (by dsimp only [Addr] at *; omega) (by simp only [splitAt]; dsimp only [Addr] at *; omega)]
      simp [receipt, splitAt, lookup]
    have := ih _ _ k hw' hc (by simp at hk; omega)
    rw [Prereg001Graph.chain, readChain, hr]
    cases s
    · change Split.D :: readChain _ k f.next = _; rw [this]
    · change Split.T :: readChain _ k f.next = _; rw [this]

theorem arrow_word_path : Det word path :=
  det_of_comp (seedEquiv.symm) fun _ => rfl

theorem arrow_path_word : Det path word :=
  det_of_comp (seedEquiv) fun w => seedEquiv.apply_symm_apply w

theorem arrow_word_chainForest : Det word chainForest :=
  det_of_comp (chainForest) fun _ => rfl

theorem arrow_chainForest_word : Det chainForest word :=
  det_of_comp (fun f => readChain (FanForestKnowsAt.receipt f) (f.fans.length + 1) 0) fun w => by
    have h := chainFans_eq w
    change readChain _ (chainFans w + 1) 0 = w
    rw [h]
    exact readChain_chain w _ 0 _ (FanForestKnowsAt.wf_seeds 1) (by decide) (Nat.lt_succ_self _)

theorem arrow_word_counts : Det word counts :=
  det_of_comp (counts) fun _ => rfl

theorem arrow_counts_bag : Det counts bag :=
  det_of_comp (fun c => (canonOf c : Multiset Split)) fun w => Multiset.coe_eq_coe.2 (perm_canonical w).symm

theorem arrow_bag_counts : Det bag counts :=
  det_of_comp (fun m => (m.count .D, m.count .T)) fun w => by
    change ((w : Multiset Split).count .D, (w : Multiset Split).count .T) = _
    rw [Multiset.coe_eq_coe.2 (perm_canonical w)]
    simp [counts, List.count_replicate]

theorem arrow_counts_numD : Det counts numD :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_counts_numT : Det counts numT :=
  det_of_comp (Prod.snd) fun _ => rfl

theorem arrow_counts_len : Det counts len :=
  det_of_comp (fun c => c.1 + c.2) fun w => (length_eq w).symm

theorem arrow_chainForest_chainFans : Det chainForest chainFans :=
  det_of_comp (fun f => f.fans.length) fun _ => rfl

theorem arrow_len_chainFans : Det len chainFans :=
  det_of_comp (id) fun w => (chainFans_eq w).symm

theorem arrow_chainFans_len : Det chainFans len :=
  det_of_comp (id) chainFans_eq

theorem arrow_counts_gainN : Det counts gainN :=
  det_of_comp (fun c => c.1 + 2 * c.2) fun w => (gain_eq w).symm

theorem arrow_gainN_leafN : Det gainN leafN :=
  det_of_comp (fun m => 1 + m) fun _ => rfl

theorem arrow_leafN_gainN : Det leafN gainN :=
  det_of_comp (fun n => n - 1) fun w => Nat.add_sub_cancel_left _ _

theorem arrow_chainForest_chainLeaves : Det chainForest chainLeaves :=
  det_of_comp (FanForestKnowsAt.count) fun _ => rfl

theorem arrow_leafN_chainLeaves : Det leafN chainLeaves :=
  det_of_comp (id) fun w => (chainLeaves_eq w).symm

theorem arrow_chainLeaves_leafN : Det chainLeaves leafN :=
  det_of_comp (id) chainLeaves_eq

theorem arrow_gainN_canon : Det gainN canon :=
  det_of_comp (greedy) fun _ => rfl

theorem arrow_canon_gainN : Det canon gainN :=
  det_of_comp (gain) fun w => gain_greedy _

theorem arrow_gainN_distN : Det gainN distN :=
  det_of_comp (halfCeil) fun _ => rfl

theorem arrow_gainN_odd : Det gainN odd :=
  det_of_comp (fun m => m % 2) fun _ => rfl

theorem arrow_numD_odd : Det numD odd :=
  det_of_comp (fun d => d % 2) FrontierBIncrement.nD_parity

theorem arrow_numD_isShortest : Det numD isShortest :=
  det_of_comp (fun d => decide (d ≤ 1)) fun w => isShortest_eq w

theorem arrow_gainN_routes : Det gainN routes :=
  det_of_comp (fun m => (FrontierBIncrement.words m).length) fun _ => rfl

theorem sep_counts_word : counts ([.T, .D]) = counts ([.D, .T]) ∧ word ([.T, .D]) ≠ word ([.D, .T]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_numT : numD ([.T]) = numD ([]) ∧ numT ([.T]) ≠ numT ([]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_len : numD ([.T]) = numD ([]) ∧ len ([.T]) ≠ len ([]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_distN : numD ([.T]) = numD ([]) ∧ distN ([.T]) ≠ distN ([]) :=
  ⟨by decide, by decide⟩

theorem sep_numD_routes : numD ([.T]) = numD ([]) ∧ routes ([.T]) ≠ routes ([]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_len : numT ([.T]) = numT ([.T, .D]) ∧ len ([.T]) ≠ len ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_distN : numT ([.T]) = numT ([.T, .D]) ∧ distN ([.T]) ≠ distN ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_odd : numT ([.T]) = numT ([.T, .D]) ∧ odd ([.T]) ≠ odd ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_isShortest : numT ([.D, .D]) = numT ([]) ∧ isShortest ([.D, .D]) ≠ isShortest ([]) :=
  ⟨by decide, by decide⟩

theorem sep_numT_routes : numT ([.T]) = numT ([.T, .D]) ∧ routes ([.T]) ≠ routes ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_numT : len ([.D, .D]) = len ([.T, .D]) ∧ numT ([.D, .D]) ≠ numT ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_distN : len ([.D, .D]) = len ([.T, .D]) ∧ distN ([.D, .D]) ≠ distN ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_odd : len ([.D, .D]) = len ([.T, .D]) ∧ odd ([.D, .D]) ≠ odd ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_isShortest : len ([.D, .D]) = len ([.T, .D]) ∧ isShortest ([.D, .D]) ≠ isShortest ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_routes : len ([.D, .D]) = len ([.T, .D]) ∧ routes ([.D, .D]) ≠ routes ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_gainN_numT : gainN ([.T]) = gainN ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_gainN_len : gainN ([.T]) = gainN ([.D, .D]) ∧ len ([.T]) ≠ len ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_gainN_isShortest : gainN ([.T]) = gainN ([.D, .D]) ∧ isShortest ([.T]) ≠ isShortest ([.D, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_distN_odd : distN ([.T]) = distN ([.D]) ∧ odd ([.T]) ≠ odd ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_distN_routes : distN ([.T]) = distN ([.D]) ∧ routes ([.T]) ≠ routes ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_isShortest_odd : isShortest ([.T]) = isShortest ([.T, .D]) ∧ odd ([.T]) ≠ odd ([.T, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_routes_distN : routes ([]) = routes ([.D]) ∧ distN ([]) ≠ distN ([.D]) :=
  ⟨by decide, by decide⟩

theorem sep_routes_odd : routes ([]) = routes ([.D]) ∧ odd ([]) ≠ odd ([.D]) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 17) : Node (Word) :=
  [node word, node path, node chainForest, node counts, node bag, node numD, node numT, node len, node chainFans, node gainN, node leafN, node chainLeaves, node canon, node distN, node odd, node isShortest, node routes].getD i (node word)

def edges : List (Fin 17 × Fin 17) := [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 4), (4, 3), (3, 5), (3, 6), (3, 7), (2, 8), (7, 8), (8, 7), (3, 9), (9, 10), (10, 9), (2, 11), (10, 11), (11, 10), (9, 12), (12, 9), (9, 13), (9, 14), (5, 14), (5, 15), (9, 16)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_word_path, arrow_path_word, arrow_word_chainForest, arrow_chainForest_word, arrow_word_counts, arrow_counts_bag, arrow_bag_counts, arrow_counts_numD, arrow_counts_numT, arrow_counts_len, arrow_chainForest_chainFans, arrow_len_chainFans, arrow_chainFans_len, arrow_counts_gainN, arrow_gainN_leafN, arrow_leafN_gainN, arrow_chainForest_chainLeaves, arrow_leafN_chainLeaves, arrow_chainLeaves_leafN, arrow_gainN_canon, arrow_canon_gainN, arrow_gainN_distN, arrow_gainN_odd, arrow_numD_odd, arrow_numD_isShortest, arrow_gainN_routes⟩

def seps : List (Sep (Word) 17) := [
  ⟨3, 0, [.T, .D], [.D, .T]⟩,
  ⟨5, 6, [.T], []⟩,
  ⟨5, 7, [.T], []⟩,
  ⟨5, 13, [.T], []⟩,
  ⟨5, 16, [.T], []⟩,
  ⟨6, 7, [.T], [.T, .D]⟩,
  ⟨6, 13, [.T], [.T, .D]⟩,
  ⟨6, 14, [.T], [.T, .D]⟩,
  ⟨6, 15, [.D, .D], []⟩,
  ⟨6, 16, [.T], [.T, .D]⟩,
  ⟨7, 6, [.D, .D], [.T, .D]⟩,
  ⟨7, 13, [.D, .D], [.T, .D]⟩,
  ⟨7, 14, [.D, .D], [.T, .D]⟩,
  ⟨7, 15, [.D, .D], [.T, .D]⟩,
  ⟨7, 16, [.D, .D], [.T, .D]⟩,
  ⟨9, 6, [.T], [.D, .D]⟩,
  ⟨9, 7, [.T], [.D, .D]⟩,
  ⟨9, 15, [.T], [.D, .D]⟩,
  ⟨13, 14, [.T], [.D]⟩,
  ⟨13, 16, [.T], [.D]⟩,
  ⟨15, 14, [.T], [.T, .D]⟩,
  ⟨16, 13, [], [.D]⟩,
  ⟨16, 14, [], [.D]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_word, sep_numD_numT, sep_numD_len, sep_numD_distN, sep_numD_routes, sep_numT_len, sep_numT_distN, sep_numT_odd, sep_numT_isShortest, sep_numT_routes, sep_len_numT, sep_len_distN, sep_len_odd, sep_len_isShortest, sep_len_routes, sep_gainN_numT, sep_gainN_len, sep_gainN_isShortest, sep_distN_odd, sep_distN_routes, sep_isShortest_odd, sep_routes_distN, sep_routes_odd⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 17)) := [
  [0, 1, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 8, 8, 0, 11, 11, 0, 0, 0, 0, 0],
  [3, 3, 3, 3, 4, 5, 6, 7, 7, 9, 9, 9, 9, 9, 5, 5, 9],
  [4, 4, 4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 14, 15, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 12, 13, 14, 9, 16],
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 10, 11, 9, 9, 9, 10, 9],
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 11, 10, 10, 10, 11, 10],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 9, 9, 9, 12, 9, 9, 12, 9],
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
  [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15],
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]]

def dists : List (List ℕ) := [
  [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3],
  [1, 0, 2, 2, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4],
  [1, 2, 0, 2, 3, 3, 3, 2, 1, 3, 2, 1, 4, 4, 4, 4, 4],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 2, 3, 2, 2, 2, 2, 2],
  [0, 0, 0, 1, 0, 2, 2, 2, 3, 2, 3, 4, 3, 3, 3, 3, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 2, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 3, 3, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 2, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 0, 1, 2, 2, 3, 3, 3, 3, 3, 0, 0, 4],
  [0, 0, 0, 5, 5, 7, 0, 5, 5, 6, 6, 6, 6, 6, 7, 8, 9],
  [0, 0, 0, 10, 10, 12, 10, 0, 0, 11, 11, 11, 11, 11, 12, 13, 14],
  [0, 0, 0, 10, 10, 12, 10, 0, 0, 11, 11, 11, 11, 11, 12, 13, 14],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 0, 0, 0, 0, 0, 0, 17, 0],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 0, 0, 0, 0, 0, 0, 17, 0],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 0, 0, 0, 0, 0, 0, 17, 0],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 0, 0, 0, 0, 0, 0, 17, 0],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 18, 18, 18, 18, 0, 18, 17, 19],
  [0, 0, 0, 1, 1, 17, 1, 2, 2, 3, 3, 3, 3, 3, 0, 17, 4],
  [0, 0, 0, 1, 1, 20, 1, 2, 2, 3, 3, 3, 3, 3, 20, 0, 4],
  [0, 0, 0, 15, 15, 17, 15, 16, 16, 21, 21, 21, 21, 21, 22, 17, 0]]

def matrix (i j : Fin 17) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 17) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


/-- The pair (gain, length) determines the counts: their join is the count vector. -/
theorem counts_join_gain_len : IsJoin counts gainN len :=
  ⟨(det_both_iff _ _ _).2 ⟨arrow_counts_gainN, arrow_counts_len⟩,
   det_of_comp (fun p => (2 * p.2 - p.1, p.1 - p.2)) fun w => by
    simp only [both, counts, gainN, len, gain_eq, length_eq, Prod.mk.injEq]; omega⟩

theorem counts_join_numD_numT : IsJoin counts numD numT := ⟨det_refl _, det_refl _⟩

end Route


/-! ## 3. The same readouts on shortest words only -/

namespace ShortestRouteOnly
open ShortestRouteBridge
open FrontierMultOne (Shortest shortest_perm_greedy)

abbrev SW := {w : Word // Shortest w}

def mk (w : Word) (h : w.length ≤ halfCeil (gain w)) : SW := ⟨w, h⟩

def word : SW → Word := Subtype.val
def counts : SW → ℕ × ℕ := fun w => (nD w.1, nT w.1)
def leafN : SW → ℕ := fun w => leaves w.1
def len : SW → ℕ := fun w => w.1.length
def distN : SW → ℕ := fun w => halfCeil (gain w.1)
def numT : SW → ℕ := fun w => nT w.1

theorem counts_eq (w : SW) : counts w = (gain w.1 % 2, gain w.1 / 2) := by
  have h1 := gain_eq w.1; have h2 := length_eq w.1; have h3 : w.1.length ≤ halfCeil (gain w.1) := w.2
  unfold halfCeil at h3
  simp only [counts, Prod.mk.injEq]; omega

theorem len_eq (w : SW) : len w = distN w := le_antisymm w.2 (halfCeil_le_length w.1)

theorem arrow_word_counts : Det word counts :=
  det_of_comp (fun w => (nD w, nT w)) fun _ => rfl

theorem arrow_leafN_counts : Det leafN counts :=
  det_of_comp (fun n => ((n - 1) % 2, (n - 1) / 2)) fun w => by rw [counts_eq]; simp [leafN, leaves, run]

theorem arrow_counts_leafN : Det counts leafN :=
  det_of_comp (fun c => 1 + (c.1 + 2 * c.2)) fun w => by simp only [counts, leafN, leaves, run, gain_eq]

theorem arrow_counts_numT : Det counts numT :=
  det_of_comp (Prod.snd) fun _ => rfl

theorem arrow_leafN_distN : Det leafN distN :=
  det_of_comp (fun n => halfCeil (n - 1)) fun w => by simp [leafN, distN, leaves, run]

theorem arrow_distN_len : Det distN len :=
  det_of_comp (id) fun w => (len_eq w).symm

theorem arrow_len_distN : Det len distN :=
  det_of_comp (id) len_eq

theorem sep_counts_word : counts (mk [.T, .D] (by decide)) = counts (mk [.D, .T] (by decide)) ∧ word (mk [.T, .D] (by decide)) ≠ word (mk [.D, .T] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_len_numT : len (mk [.T] (by decide)) = len (mk [.D] (by decide)) ∧ numT (mk [.T] (by decide)) ≠ numT (mk [.D] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_numT_len : numT (mk [.T] (by decide)) = numT (mk [.T, .D] (by decide)) ∧ len (mk [.T] (by decide)) ≠ len (mk [.T, .D] (by decide)) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 6) : Node (SW) :=
  [node word, node counts, node leafN, node len, node distN, node numT].getD i (node word)

def edges : List (Fin 6 × Fin 6) := [(0, 1), (2, 1), (1, 2), (1, 5), (2, 4), (4, 3), (3, 4)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_word_counts, arrow_leafN_counts, arrow_counts_leafN, arrow_counts_numT, arrow_leafN_distN, arrow_distN_len, arrow_len_distN⟩

def seps : List (Sep (SW) 6) := [
  ⟨1, 0, mk [.T, .D] (by decide), mk [.D, .T] (by decide)⟩,
  ⟨3, 5, mk [.T] (by decide), mk [.D] (by decide)⟩,
  ⟨5, 3, mk [.T] (by decide), mk [.T, .D] (by decide)⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_word, sep_len_numT, sep_numT_len⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true],
  [false, true, true, true, true, true],
  [false, true, true, true, true, true],
  [false, false, false, true, true, false],
  [false, false, false, true, true, false],
  [false, false, false, false, false, true]]

def hops : List (List (Fin 6)) := [
  [0, 1, 1, 1, 1, 1],
  [1, 1, 2, 2, 2, 5],
  [2, 1, 2, 4, 4, 1],
  [3, 3, 3, 3, 4, 3],
  [4, 4, 4, 3, 4, 4],
  [5, 5, 5, 5, 5, 5]]

def dists : List (List ℕ) := [
  [0, 1, 2, 4, 3, 2],
  [0, 0, 1, 3, 2, 1],
  [0, 1, 0, 2, 1, 2],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1],
  [0, 1, 1, 0, 0, 1],
  [0, 2, 2, 2, 2, 0]]

def matrix (i j : Fin 6) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 6) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end ShortestRouteOnly


/-! ## 4. Routing with the doubling move X -/

namespace DTX
open ShortestRouteBlockers (Move exec)

abbrev XW := List Move

def word : XW → XW := id
def counts : XW → ℕ × ℕ × ℕ := fun w => (w.count .D, w.count .T, w.count .X)
def len : XW → ℕ := List.length
def value : XW → ℕ := exec 1

theorem len_eq (w : XW) : w.count .D + w.count .T + w.count .X = w.length := by
  induction w with
  | nil => rfl
  | cons m w ih => cases m <;> simp <;> omega

theorem arrow_word_counts : Det word counts :=
  det_of_comp (counts) fun _ => rfl

theorem arrow_word_value : Det word value :=
  det_of_comp (exec 1) fun _ => rfl

theorem arrow_counts_len : Det counts len :=
  det_of_comp (fun c => c.1 + c.2.1 + c.2.2) len_eq

theorem sep_counts_value : counts ([.D, .X]) = counts ([.X, .D]) ∧ value ([.D, .X]) ≠ value ([.X, .D]) :=
  ⟨by decide, by decide⟩

theorem sep_len_counts : len ([.D]) = len ([.T]) ∧ counts ([.D]) ≠ counts ([.T]) :=
  ⟨by decide, by decide⟩

theorem sep_value_len : value ([.X, .D]) = value ([.T]) ∧ len ([.X, .D]) ≠ len ([.T]) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 4) : Node (XW) :=
  [node word, node counts, node len, node value].getD i (node word)

def edges : List (Fin 4 × Fin 4) := [(0, 1), (0, 3), (1, 2)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_word_counts, arrow_word_value, arrow_counts_len⟩

def seps : List (Sep (XW) 4) := [
  ⟨1, 3, [.D, .X], [.X, .D]⟩,
  ⟨2, 1, [.D], [.T]⟩,
  ⟨3, 2, [.X, .D], [.T]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_value, sep_len_counts, sep_value_len⟩

def table : List (List Bool) := [
  [true, true, true, true],
  [false, true, true, false],
  [false, false, true, false],
  [false, false, false, true]]

def hops : List (List (Fin 4)) := [
  [0, 1, 1, 3],
  [1, 1, 2, 1],
  [2, 2, 2, 2],
  [3, 3, 3, 3]]

def dists : List (List ℕ) := [
  [0, 1, 2, 1],
  [0, 0, 1, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0],
  [0, 0, 0, 0],
  [0, 1, 0, 0],
  [2, 2, 2, 0]]

def matrix (i j : Fin 4) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 4) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end DTX



/-! ## 5. The live graph: legal addressed histories from two seeds -/

namespace Graph
open FanForestKnowsAt
open Prereg001Graph (stateKey)

/-- Stored cohorts are consecutive runs of addresses in increasing order. -/
def Canon (f : Forest) : Prop := ∀ r ∈ f.fans, r.2 = fresh (r.2.headD 0) r.2.length

theorem canon_exec (ms : List Move) : ∀ f : Forest, Canon f → Canon (exec f ms) := by
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    intro f h
    rw [exec]
    cases hs : step f m with
    | none => exact ih f h
    | some g =>
      apply ih
      rcases step_cases hs with ⟨s, v, -, -, rfl⟩ | ⟨b, -, -, h2, -⟩ | ⟨v, C, D, -, -, -, rfl⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · cases s <;> rfl
        · exact h r hr
      · intro r hr; exact h r (h2 ▸ hr)
      · intro r hr; exact h r (mem_closeAt_fans.1 hr).1

theorem fresh_ext {a b k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : ∀ c, c ∈ fresh a k ↔ c ∈ fresh b l) : fresh a k = fresh b l := by
  simp only [mem_fresh] at h
  have h1 := (h a).1 (by omega); have h2 := (h b).2 (by omega)
  have h3 := (h (a + k - 1)).1 (by omega); have h4 := (h (b + l - 1)).2 (by omega)
  obtain rfl : a = b := by omega
  obtain rfl : k = l := by omega
  rfl

abbrev Key := Set Addr × (Addr → Option (Set Addr)) × Set (Option Addr × Set Addr)

/-- On reachable forests the literal receipts carry exactly the information of the
set-valued receipts of the state key. -/
theorem receipt_eq_of_key {f g : Forest} (hf : WF f) (hg : WF g) (cf : Canon f) (cg : Canon g)
    (h : (stateKey f).2.1 = (stateKey g).2.1) : receipt f = receipt g := by
  funext v
  have hv := congrFun h v
  simp only [stateKey] at hv
  cases h1 : receipt f v <;> cases h2 : receipt g v <;> rw [h1, h2] at hv <;> simp at hv
  rename_i D E
  have m1 := lookup_eq_some_mem h1; have m2 := lookup_eq_some_mem h2
  have s1 := (hf.fan_shape _ m1).2; have s2 := (hg.fan_shape _ m2).2
  have c1 : D = fresh (D.headD 0) D.length := cf _ m1
  have c2 : E = fresh (E.headD 0) E.length := cg _ m2
  dsimp only at s1 s2
  rw [c1, c2] at hv ⊢
  rw [fresh_ext (by omega) (by omega) fun c => Set.ext_iff.1 hv c]

/-- Leaves below c, read from receipts alone. -/
def belowR (r : Addr → Option (List Addr)) : ℕ → Addr → List Addr
  | 0, _ => []
  | k + 1, c => match r c with
    | none => [c]
    | some D => D.flatMap (belowR r k)

theorem belowR_eq {f : Forest} (hw : WF f) : ∀ k c, (c ∈ f.live ∨ ∃ r ∈ f.fans, r.1 = c) →
    belowR (receipt f) k c = below f k c
  | 0, _, _ => rfl
  | k + 1, c, hc => by
    cases hr : receipt f c with
    | none =>
      have hl : c ∈ f.live := hc.resolve_right fun ⟨r, hm, e⟩ => lookup_eq_none_iff.1 hr r hm e
      simp [belowR, below, hr, mem, hl]
    | some D =>
      have hm := lookup_eq_some_mem hr
      have hl : c ∉ f.live := hw.src_closed _ hm
      simp only [belowR, below, hr, mem, hl, decide_false, Bool.false_eq_true, ite_false]
      exact List.flatMap_congr fun d hd => belowR_eq hw k d (hw.child_present _ hm d hd)

theorem belowR_fuel {f : Forest} (hw : WF f) : ∀ k l c, f.next < c + k → f.next < c + l →
    (c ∈ f.live ∨ ∃ r ∈ f.fans, r.1 = c) → belowR (receipt f) k c = belowR (receipt f) l c
  | 0, _, c, hk, _, hc => by
    exfalso
    rcases hc with hc | ⟨r, hm, rfl⟩
    · have := hw.live_lt c hc; dsimp only [Addr] at *; omega
    · have := hw.src_lt r hm; dsimp only [Addr] at *; omega
  | k + 1, 0, c, _, hl, hc => by
    exfalso
    rcases hc with hc | ⟨r, hm, rfl⟩
    · have := hw.live_lt c hc; dsimp only [Addr] at *; omega
    · have := hw.src_lt r hm; dsimp only [Addr] at *; omega
  | k + 1, l + 1, c, hk, hl, _ => by
    simp only [belowR]
    cases hr : receipt f c with
    | none => rfl
    | some D =>
      have hm := lookup_eq_some_mem hr
      refine List.flatMap_congr fun d hd => ?_
      have := (hw.child_gt _ hm d hd).1
      dsimp only at this
      exact belowR_fuel hw k l d (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
        (hw.child_present _ hm d hd)

/-- A legal history of addressed moves from the two seeds 0 and 1. -/
abbrev LH := {ms : List Move // legal (seeds 2) ms = true}

def mk (ms : List Move) (h : legal (seeds 2) ms = true) : LH := ⟨ms, h⟩

def st (h : LH) : Forest := exec (seeds 2) h.1

theorem st_wf (h : LH) : WF (st h) := wf_exec (wf_seeds 2) _
theorem st_reach (h : LH) : FrontierMultOne.Reachable 2 (st h) := ⟨_, rfl⟩
theorem st_canon (h : LH) : Canon (st h) := canon_exec _ _ fun _ hr => by simp [seeds] at hr

instance : Nonempty Forest := ⟨seeds 0⟩

def history : LH → List Move := Subtype.val
def bare : LH → List ShortestRouteBridge.Op := fun h => h.1.map Move.kind
def forest : LH → Forest := st
def alloc : LH → ℕ := fun h => (st h).next
def key : LH → Key := fun h => stateKey (st h)
def receipts : LH → Addr → Option (Set Addr) := fun h => (stateKey (st h)).2.1
def live : LH → Set Addr := fun h => (stateKey (st h)).1
def bonds : LH → Set (Option Addr × Set Addr) := fun h => (stateKey (st h)).2.2
def leafN : LH → ℕ := fun h => count (st h)
def port0 : LH → ℕ := fun h => portCount (st h) 0
def diff : LH → ℤ := fun h => signed (st h) 0 1
def sign : LH → ℤ := fun h => ComparatorModel.laneSign (st h) 0 1
def verdict : LH → Bool := fun h => ComparatorModel.laneVerdict (st h) 0 1
def guard : LH → Bool := fun h => enabled (st h) 0 [2, 3]

/-- The leaves read off the set-valued receipts. -/
def liveOf (R : Addr → Option (Set Addr)) : Set Addr :=
  {c | (c < 2 ∨ ∃ v D, R v = some D ∧ c ∈ D) ∧ R c = none}

theorem liveOf_eq (h : LH) : liveOf (receipts h) = live h := by
  ext c
  change _ ↔ c ∈ (st h).live
  rw [FrontierBUnique.live_iff_of_receipts (st_reach h)]
  simp only [liveOf, receipts, stateKey, Set.mem_ofPred_eq, Option.map_eq_none_iff,
    Option.map_eq_some_iff, FrontierBUnique.IsChild]
  refine and_congr_left fun _ => or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨v, _, ⟨D, hD, rfl⟩, hc⟩
    exact ⟨_, lookup_eq_some_mem hD, hc⟩
  · rintro ⟨⟨v, D⟩, hm, hc⟩
    exact ⟨v, _, ⟨D, (receipt_iff_mem (st_wf h).one_receipt).2 hm, rfl⟩, hc⟩

theorem leafN_eq (h : LH) : (live h).ncard = leafN h := by
  change ({c | c ∈ (st h).live} : Set Addr).ncard = (st h).live.length
  rw [show ({c | c ∈ (st h).live} : Set Addr) = ↑(st h).live.toFinset by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup (st_wf h).live_nodup]

theorem receipt_congr {x y : LH} (e : receipts x = receipts y) : receipt (st x) = receipt (st y) :=
  receipt_eq_of_key (st_wf x) (st_wf y) (st_canon x) (st_canon y) e

theorem seed_present (h : LH) {c : ℕ} (hc : c < 2) : c ∈ (st h).live ∨ ∃ r ∈ (st h).fans, r.1 = c :=
  ((FrontierBUnique.rooted_exec (wf_seeds 2) (FrontierBUnique.rooted_seeds 2) h.1).1 c).2 (Or.inl hc)

theorem port_congr {x y : LH} (e : receipts x = receipts y) {c : ℕ} (hc : c < 2) :
    portCount (st x) c = portCount (st y) c := by
  unfold portCount
  rw [← belowR_eq (st_wf x) _ _ (seed_present x hc), ← belowR_eq (st_wf y) _ _ (seed_present y hc),
    belowR_fuel (st_wf x) _ ((st x).next + (st y).next + 1) c (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (seed_present x hc),
    belowR_fuel (st_wf y) _ ((st x).next + (st y).next + 1) c (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (seed_present y hc), receipt_congr e]

/-- The guard read off the state key. -/
def guardOf (K : Key) : Prop :=
  ∃ D, K.2.1 0 = some D ∧ (∀ c, c ∈ [2, 3] ↔ c ∈ D) ∧ (∀ c ∈ D, c ∈ K.1) ∧
    ∀ b ∈ K.2.2, b.1 = some 0 ∨ ∀ c ∈ D, c ∉ b.2

theorem guardOf_iff (f : Forest) : guardOf (stateKey f) ↔ enabled f 0 [2, 3] = true := by
  rw [enabled_iff]
  simp only [guardOf, stateKey, Option.map_eq_some_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, h1, h2, h3⟩
    exact ⟨D, hD, h1, h2, fun b hb => h3 _ ⟨b, hb, rfl⟩⟩
  · rintro ⟨D, hD, h1, h2, h3⟩
    refine ⟨_, ⟨D, hD, rfl⟩, h1, h2, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact h3 b hb

theorem verdict_eq (h : LH) : verdict h = decide (diff h ≤ 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ComparatorModel.laneVerdict_iff _ _ _

theorem sign_eq (h : LH) : sign h = (diff h).sign := ComparatorModel.laneSign_eq _ _ _

theorem sign_nonpos (z : ℤ) : decide (z.sign ≤ 0) = decide (z ≤ 0) := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h, h.le]
  · rfl
  · simp [Int.sign_eq_one_of_pos h, not_le.2 h]

/-! Decidable checks used for the separating pairs. -/

def recSame (f g : Forest) : Bool :=
  (List.range (max f.next g.next)).all fun c => decide (receipt f c = receipt g c)

theorem rec_eq {x y : LH} (h : recSame (st x) (st y) = true) : receipts x = receipts y := by
  have : receipt (st x) = receipt (st y) := funext fun c => by
    by_cases hc : c < max (st x).next (st y).next
    · simpa [recSame] using List.all_eq_true.1 h c (List.mem_range.2 hc)
    · have a := congrArg Prod.snd (FrontierMultOne.fanData_beyond (st_wf x) (c := c) (by dsimp only [Addr] at *; omega))
      have b := congrArg Prod.snd (FrontierMultOne.fanData_beyond (st_wf y) (c := c) (by dsimp only [Addr] at *; omega))
      exact a.trans b.symm
  simp only [receipts, stateKey, this]

theorem rec_ne {x y : LH} (h : recSame (st x) (st y) = false) : receipts x ≠ receipts y := fun e => by
  simp [recSame, receipt_congr e] at h

theorem live_eq {x y : LH} (h : sameSet (st x).live (st y).live = true) : live x = live y :=
  Set.ext (sameSet_iff.1 h)

theorem live_ne {x y : LH} (h : sameSet (st x).live (st y).live = false) : live x ≠ live y := fun e => by
  have : sameSet (st x).live (st y).live = true := sameSet_iff.2 fun c => Set.ext_iff.1 e c
  simp [h] at this

def bondsSame (f g : Forest) : Bool :=
  f.bonds.all (fun b => g.bonds.any (sameBond b)) && g.bonds.all (fun b => f.bonds.any (sameBond b))

theorem bonds_sub {f g : Forest} (h : f.bonds.all (fun b => g.bonds.any (sameBond b)) = true) :
    (stateKey f).2.2 ⊆ (stateKey g).2.2 := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨b', hb', e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h b hb)
  simp only [sameBond, Bool.and_eq_true, decide_eq_true_eq, sameSet_iff] at e
  exact ⟨b', hb', Prod.ext e.1 (Set.ext e.2)⟩

theorem bonds_eq {x y : LH} (h : bondsSame (st x) (st y) = true) : bonds x = bonds y := by
  simp only [bondsSame, Bool.and_eq_true] at h
  exact Set.Subset.antisymm (bonds_sub h.1) (bonds_sub h.2)

theorem bonds_sup {f g : Forest} (h : (stateKey f).2.2 ⊆ (stateKey g).2.2) :
    f.bonds.all (fun b => g.bonds.any (sameBond b)) = true := by
  refine List.all_eq_true.2 fun b hb => ?_
  obtain ⟨b', hb', e⟩ := h ⟨b, hb, rfl⟩
  refine List.any_eq_true.2 ⟨b', hb', ?_⟩
  simp only [sameBond, Bool.and_eq_true, decide_eq_true_eq, sameSet_iff]
  exact ⟨congrArg Prod.fst e, fun c => Set.ext_iff.1 (congrArg Prod.snd e) c⟩

theorem bonds_ne {x y : LH} (h : bondsSame (st x) (st y) = false) : bonds x ≠ bonds y := fun e => by
  have : bondsSame (st x) (st y) = true := by
    simp only [bondsSame, Bool.and_eq_true]
    exact ⟨bonds_sup e.le, bonds_sup e.ge⟩
  simp [h] at this

theorem key_eq {x y : LH} (h : (sameSet (st x).live (st y).live && recSame (st x) (st y) &&
    bondsSame (st x) (st y)) = true) : key x = key y := by
  simp only [Bool.and_eq_true] at h
  exact Prod.ext (live_eq h.1.1) (Prod.ext (rec_eq h.1.2) (bonds_eq h.2))

/-- Addresses allocated by one accepted move. -/
def cost (o : ShortestRouteBridge.Op) : ℕ := match o with | .D => 2 | .T => 3 | _ => 0

theorem next_exec (ms : List Move) : ∀ f : Forest, legal f ms = true →
    (exec f ms).next = f.next + ((ms.map Move.kind).map cost).sum := by
  induction ms with
  | nil => intro f _; rfl
  | cons m ms ih =>
    intro f h
    simp only [legal] at h
    cases hs : step f m with
    | none => simp [hs] at h
    | some g =>
      rw [hs] at h
      rw [exec, hs, Option.getD_some, ih g h]
      simp only [List.map_cons, List.sum_cons]
      rcases step_cases hs with ⟨s, v, rfl, -, rfl⟩ | ⟨b, rfl, -, -, h3⟩ | ⟨v, C, D, rfl, -, -, rfl⟩
      · cases s <;> simp [splitAt, arity, Move.kind, ShortestRouteBridge.Split.toOp, cost] <;>
          dsimp only [Addr] <;> omega
      · simp [h3, Move.kind, cost]
      · simp [closeAt, Move.kind, cost]

theorem arrow_history_bare : Det history bare :=
  det_of_comp (List.map Move.kind) fun _ => rfl

theorem arrow_history_forest : Det history forest :=
  det_of_comp (exec (seeds 2)) fun _ => rfl

theorem arrow_forest_alloc : Det forest alloc :=
  det_of_comp (Forest.next) fun _ => rfl

theorem arrow_bare_alloc : Det bare alloc :=
  det_of_comp (fun w => 2 + (w.map cost).sum) fun h => (next_exec h.1 _ h.2).symm

theorem arrow_forest_key : Det forest key :=
  det_of_comp (stateKey) fun _ => rfl

theorem arrow_key_receipts : Det key receipts :=
  det_of_comp (fun K => K.2.1) fun _ => rfl

theorem arrow_key_bonds : Det key bonds :=
  det_of_comp (fun K => K.2.2) fun _ => rfl

theorem arrow_key_live : Det key live :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_receipts_live : Det receipts live :=
  det_of_comp (liveOf) liveOf_eq

theorem arrow_live_leafN : Det live leafN :=
  det_of_comp (Set.ncard) leafN_eq

theorem arrow_receipts_port0 : Det receipts port0 := fun x y e => port_congr e (by decide)

theorem arrow_receipts_diff : Det receipts diff := fun x y e => by
    simp only [diff, signed, port_congr e (c := 0) (by decide), port_congr e (c := 1) (by decide)]

theorem arrow_diff_sign : Det diff sign :=
  det_of_comp (Int.sign) fun h => (sign_eq h).symm

theorem arrow_sign_verdict : Det sign verdict :=
  det_of_comp (fun s => decide (s ≤ 0)) fun h => by rw [sign_eq, verdict_eq, sign_nonpos]

theorem arrow_key_guard : Det key guard := fun x y e => by
    rw [Bool.eq_iff_iff]; unfold guard; rw [← guardOf_iff, ← guardOf_iff]
    exact Iff.of_eq (congrArg guardOf e)

theorem sep_bare_bonds : bare (mk [D_ 0, B_ 1 [2]] (by decide)) = bare (mk [D_ 0, B_ 0 [2]] (by decide)) ∧ bonds (mk [D_ 0, B_ 1 [2]] (by decide)) ≠ bonds (mk [D_ 0, B_ 0 [2]] (by decide)) :=
  ⟨by decide, bonds_ne (by decide)⟩

theorem sep_bare_leafN : bare (mk [D_ 0, T_ 1, R_ 0 [2, 3]] (by decide)) = bare (mk [D_ 0, T_ 1, R_ 1 [4, 5, 6]] (by decide)) ∧ leafN (mk [D_ 0, T_ 1, R_ 0 [2, 3]] (by decide)) ≠ leafN (mk [D_ 0, T_ 1, R_ 1 [4, 5, 6]] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_bare_port0 : bare (mk [D_ 0] (by decide)) = bare (mk [D_ 1] (by decide)) ∧ port0 (mk [D_ 0] (by decide)) ≠ port0 (mk [D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_bare_verdict : bare (mk [D_ 0] (by decide)) = bare (mk [D_ 1] (by decide)) ∧ verdict (mk [D_ 0] (by decide)) ≠ verdict (mk [D_ 1] (by decide)) :=
  ⟨by decide, by rw [verdict_eq, verdict_eq]; decide⟩

theorem sep_bare_guard : bare (mk [D_ 0] (by decide)) = bare (mk [D_ 1] (by decide)) ∧ guard (mk [D_ 0] (by decide)) ≠ guard (mk [D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_forest_bare : forest (mk [D_ 0, B_ 1 [2]] (by decide)) = forest (mk [D_ 0, B_ 1 [2], B_ 1 [2]] (by decide)) ∧ bare (mk [D_ 0, B_ 1 [2]] (by decide)) ≠ bare (mk [D_ 0, B_ 1 [2], B_ 1 [2]] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_key_alloc : key (mk [] (by decide)) = key (mk [D_ 0, R_ 0 [2, 3]] (by decide)) ∧ alloc (mk [] (by decide)) ≠ alloc (mk [D_ 0, R_ 0 [2, 3]] (by decide)) :=
  ⟨key_eq (by decide), by decide⟩

theorem sep_receipts_bonds : receipts (mk [D_ 0] (by decide)) = receipts (mk [D_ 0, B_ 1 [2]] (by decide)) ∧ bonds (mk [D_ 0] (by decide)) ≠ bonds (mk [D_ 0, B_ 1 [2]] (by decide)) :=
  ⟨rec_eq (by decide), bonds_ne (by decide)⟩

theorem sep_receipts_guard : receipts (mk [D_ 0] (by decide)) = receipts (mk [D_ 0, B_ 1 [2]] (by decide)) ∧ guard (mk [D_ 0] (by decide)) ≠ guard (mk [D_ 0, B_ 1 [2]] (by decide)) :=
  ⟨rec_eq (by decide), by decide⟩

theorem sep_live_port0 : live (mk [T_ 0, D_ 1] (by decide)) = live (mk [D_ 0, T_ 1] (by decide)) ∧ port0 (mk [T_ 0, D_ 1] (by decide)) ≠ port0 (mk [D_ 0, T_ 1] (by decide)) :=
  ⟨live_eq (by decide), by decide⟩

theorem sep_live_verdict : live (mk [T_ 0, D_ 1] (by decide)) = live (mk [D_ 0, T_ 1] (by decide)) ∧ verdict (mk [T_ 0, D_ 1] (by decide)) ≠ verdict (mk [D_ 0, T_ 1] (by decide)) :=
  ⟨live_eq (by decide), by rw [verdict_eq, verdict_eq]; decide⟩

theorem sep_bonds_leafN : bonds (mk [] (by decide)) = bonds (mk [D_ 0] (by decide)) ∧ leafN (mk [] (by decide)) ≠ leafN (mk [D_ 0] (by decide)) :=
  ⟨bonds_eq (by decide), by decide⟩

theorem sep_bonds_port0 : bonds (mk [] (by decide)) = bonds (mk [D_ 0] (by decide)) ∧ port0 (mk [] (by decide)) ≠ port0 (mk [D_ 0] (by decide)) :=
  ⟨bonds_eq (by decide), by decide⟩

theorem sep_bonds_verdict : bonds (mk [] (by decide)) = bonds (mk [D_ 0] (by decide)) ∧ verdict (mk [] (by decide)) ≠ verdict (mk [D_ 0] (by decide)) :=
  ⟨bonds_eq (by decide), by rw [verdict_eq, verdict_eq]; decide⟩

theorem sep_bonds_guard : bonds (mk [] (by decide)) = bonds (mk [D_ 0] (by decide)) ∧ guard (mk [] (by decide)) ≠ guard (mk [D_ 0] (by decide)) :=
  ⟨bonds_eq (by decide), by decide⟩

theorem sep_leafN_live : leafN (mk [D_ 0] (by decide)) = leafN (mk [D_ 1] (by decide)) ∧ live (mk [D_ 0] (by decide)) ≠ live (mk [D_ 1] (by decide)) :=
  ⟨by decide, live_ne (by decide)⟩

theorem sep_port0_leafN : port0 (mk [] (by decide)) = port0 (mk [D_ 1] (by decide)) ∧ leafN (mk [] (by decide)) ≠ leafN (mk [D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_port0_verdict : port0 (mk [D_ 0] (by decide)) = port0 (mk [D_ 0, D_ 1] (by decide)) ∧ verdict (mk [D_ 0] (by decide)) ≠ verdict (mk [D_ 0, D_ 1] (by decide)) :=
  ⟨by decide, by rw [verdict_eq, verdict_eq]; decide⟩

theorem sep_diff_leafN : diff (mk [] (by decide)) = diff (mk [D_ 0, D_ 1] (by decide)) ∧ leafN (mk [] (by decide)) ≠ leafN (mk [D_ 0, D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_diff_port0 : diff (mk [] (by decide)) = diff (mk [D_ 0, D_ 1] (by decide)) ∧ port0 (mk [] (by decide)) ≠ port0 (mk [D_ 0, D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_sign_diff : sign (mk [D_ 0] (by decide)) = sign (mk [T_ 0] (by decide)) ∧ diff (mk [D_ 0] (by decide)) ≠ diff (mk [T_ 0] (by decide)) :=
  ⟨by rw [sign_eq, sign_eq]; decide, by decide⟩

theorem sep_verdict_sign : verdict (mk [] (by decide)) = verdict (mk [D_ 1] (by decide)) ∧ sign (mk [] (by decide)) ≠ sign (mk [D_ 1] (by decide)) :=
  ⟨by rw [verdict_eq, verdict_eq]; decide, by rw [sign_eq, sign_eq]; decide⟩

theorem sep_guard_bonds : guard (mk [] (by decide)) = guard (mk [D_ 0, B_ 1 [2]] (by decide)) ∧ bonds (mk [] (by decide)) ≠ bonds (mk [D_ 0, B_ 1 [2]] (by decide)) :=
  ⟨by decide, bonds_ne (by decide)⟩

theorem sep_guard_leafN : guard (mk [] (by decide)) = guard (mk [D_ 1] (by decide)) ∧ leafN (mk [] (by decide)) ≠ leafN (mk [D_ 1] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_guard_port0 : guard (mk [] (by decide)) = guard (mk [T_ 0] (by decide)) ∧ port0 (mk [] (by decide)) ≠ port0 (mk [T_ 0] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_guard_verdict : guard (mk [] (by decide)) = guard (mk [T_ 0] (by decide)) ∧ verdict (mk [] (by decide)) ≠ verdict (mk [T_ 0] (by decide)) :=
  ⟨by decide, by rw [verdict_eq, verdict_eq]; decide⟩

def nodes (i : Fin 14) : Node (LH) :=
  [node history, node bare, node forest, node alloc, node key, node receipts, node live, node bonds, node leafN, node port0, node diff, node sign, node verdict, node guard].getD i (node history)

def edges : List (Fin 14 × Fin 14) := [(0, 1), (0, 2), (2, 3), (1, 3), (2, 4), (4, 5), (4, 7), (4, 6), (5, 6), (6, 8), (5, 9), (5, 10), (10, 11), (11, 12), (4, 13)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_bare, arrow_history_forest, arrow_forest_alloc, arrow_bare_alloc, arrow_forest_key, arrow_key_receipts, arrow_key_bonds, arrow_key_live, arrow_receipts_live, arrow_live_leafN, arrow_receipts_port0, arrow_receipts_diff, arrow_diff_sign, arrow_sign_verdict, arrow_key_guard⟩

def seps : List (Sep (LH) 14) := [
  ⟨1, 7, mk [D_ 0, B_ 1 [2]] (by decide), mk [D_ 0, B_ 0 [2]] (by decide)⟩,
  ⟨1, 8, mk [D_ 0, T_ 1, R_ 0 [2, 3]] (by decide), mk [D_ 0, T_ 1, R_ 1 [4, 5, 6]] (by decide)⟩,
  ⟨1, 9, mk [D_ 0] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨1, 12, mk [D_ 0] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨1, 13, mk [D_ 0] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨2, 1, mk [D_ 0, B_ 1 [2]] (by decide), mk [D_ 0, B_ 1 [2], B_ 1 [2]] (by decide)⟩,
  ⟨4, 3, mk [] (by decide), mk [D_ 0, R_ 0 [2, 3]] (by decide)⟩,
  ⟨5, 7, mk [D_ 0] (by decide), mk [D_ 0, B_ 1 [2]] (by decide)⟩,
  ⟨5, 13, mk [D_ 0] (by decide), mk [D_ 0, B_ 1 [2]] (by decide)⟩,
  ⟨6, 9, mk [T_ 0, D_ 1] (by decide), mk [D_ 0, T_ 1] (by decide)⟩,
  ⟨6, 12, mk [T_ 0, D_ 1] (by decide), mk [D_ 0, T_ 1] (by decide)⟩,
  ⟨7, 8, mk [] (by decide), mk [D_ 0] (by decide)⟩,
  ⟨7, 9, mk [] (by decide), mk [D_ 0] (by decide)⟩,
  ⟨7, 12, mk [] (by decide), mk [D_ 0] (by decide)⟩,
  ⟨7, 13, mk [] (by decide), mk [D_ 0] (by decide)⟩,
  ⟨8, 6, mk [D_ 0] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨9, 8, mk [] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨9, 12, mk [D_ 0] (by decide), mk [D_ 0, D_ 1] (by decide)⟩,
  ⟨10, 8, mk [] (by decide), mk [D_ 0, D_ 1] (by decide)⟩,
  ⟨10, 9, mk [] (by decide), mk [D_ 0, D_ 1] (by decide)⟩,
  ⟨11, 10, mk [D_ 0] (by decide), mk [T_ 0] (by decide)⟩,
  ⟨12, 11, mk [] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨13, 7, mk [] (by decide), mk [D_ 0, B_ 1 [2]] (by decide)⟩,
  ⟨13, 8, mk [] (by decide), mk [D_ 1] (by decide)⟩,
  ⟨13, 9, mk [] (by decide), mk [T_ 0] (by decide)⟩,
  ⟨13, 12, mk [] (by decide), mk [T_ 0] (by decide)⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_bare_bonds, sep_bare_leafN, sep_bare_port0, sep_bare_verdict, sep_bare_guard, sep_forest_bare, sep_key_alloc, sep_receipts_bonds, sep_receipts_guard, sep_live_port0, sep_live_verdict, sep_bonds_leafN, sep_bonds_port0, sep_bonds_verdict, sep_bonds_guard, sep_leafN_live, sep_port0_leafN, sep_port0_verdict, sep_diff_leafN, sep_diff_port0, sep_sign_diff, sep_verdict_sign, sep_guard_bonds, sep_guard_leafN, sep_guard_port0, sep_guard_verdict⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, true, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, true, true, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 14)) := [
  [0, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 5, 6, 7, 6, 5, 5, 5, 5, 13],
  [5, 5, 5, 5, 5, 5, 6, 5, 6, 9, 10, 10, 10, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 8, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 10],
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 11],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]]

def dists : List (List ℕ) := [
  [0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 3],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 5, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 1],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 2, 3, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 3, 3, 3, 4],
  [5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 5, 0, 0, 0, 1, 1, 0, 1, 2, 3, 3, 3, 4],
  [5, 5, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5, 5, 6, 6, 7, 0, 0, 7, 0, 0, 0, 0, 0, 8],
  [5, 5, 6, 6, 7, 9, 0, 7, 0, 9, 10, 10, 10, 8],
  [5, 5, 6, 6, 11, 11, 11, 0, 11, 12, 13, 13, 13, 14],
  [5, 5, 6, 6, 7, 9, 15, 7, 0, 9, 10, 10, 10, 8],
  [5, 5, 6, 6, 7, 16, 16, 7, 16, 0, 17, 17, 17, 8],
  [5, 5, 6, 6, 7, 18, 18, 7, 18, 19, 0, 0, 0, 8],
  [5, 5, 6, 6, 7, 18, 18, 7, 18, 19, 20, 0, 0, 8],
  [5, 5, 6, 6, 7, 18, 18, 7, 18, 19, 20, 21, 0, 8],
  [5, 5, 6, 6, 22, 23, 23, 22, 23, 24, 25, 25, 25, 0]]

def matrix (i j : Fin 14) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 14) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


/-- Given the two seeds, the state key is the join of receipts and bonds. -/
theorem key_join : IsJoin key receipts bonds :=
  ⟨(det_both_iff _ _ _).2 ⟨arrow_key_receipts, arrow_key_bonds⟩, fun x y e =>
    Prod.ext (arrow_receipts_live x y (congrArg Prod.fst e)) (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))⟩


end Graph



/-! ## 6. gfy's freeze-order constructions -/

namespace Freeze
open ReadoutHistoryBridge (Weight3 TernaryOwner)

/-- gfy's Construction record (ShadowsSpace001FreezeOrder). -/
structure Con where
  centroid : Weight3
  expo : ℕ
  ternary : TernaryOwner
  counts : ℕ × ℕ × ℕ × ℕ
  deriving DecidableEq

/-- The four constructions named in gfy. -/
def con : Fin 4 → Con
  | 0 => ⟨⟨1, 1, 2, 4⟩, 2, .none, 2, 0, 0, 0⟩
  | 1 => ⟨⟨2, 1, 1, 4⟩, 2, .none, 2, 0, 0, 0⟩
  | 2 => ⟨⟨2, 1, 1, 4⟩, 2, .none, 2, 0, 0, 0⟩
  | 3 => ⟨⟨2, 1, 0, 3⟩, 0, .exactThirds 2 1 0, 0, 1, 0, 0⟩

instance : Nonempty Con := ⟨con 0⟩
instance : Nonempty Weight3 := ⟨⟨0, 0, 0, 0⟩⟩
instance : Nonempty TernaryOwner := ⟨.none⟩

def whole : Fin 4 → Con := con
def centroid : Fin 4 → Weight3 := fun i => (con i).centroid
def owner : Fin 4 → TernaryOwner := fun i => (con i).ternary
def counts : Fin 4 → ℕ × ℕ × ℕ × ℕ := fun i => (con i).counts
def expo : Fin 4 → ℕ := fun i => (con i).expo
def ratio : Fin 4 → Bool := fun i => decide (0 < (centroid i).wb ∧ (centroid i).wa = 2 * (centroid i).wb)

theorem arrow_whole_centroid : Det whole centroid :=
  det_of_comp (Con.centroid) fun _ => rfl

theorem arrow_centroid_whole : Det centroid whole :=
  det_of_comp (fun c => if c = ⟨1, 1, 2, 4⟩ then con 0 else if c = ⟨2, 1, 1, 4⟩ then con 1 else con 3) (by decide)

theorem arrow_centroid_owner : Det centroid owner :=
  det_of_comp (fun c => if c = ⟨2, 1, 0, 3⟩ then .exactThirds 2 1 0 else .none) (by decide)

theorem arrow_centroid_ratio : Det centroid ratio :=
  det_of_comp (fun c => decide (0 < c.wb ∧ c.wa = 2 * c.wb)) fun _ => rfl

theorem arrow_owner_counts : Det owner counts :=
  det_of_comp (fun o => if o = .none then (2, 0, 0, 0) else (0, 1, 0, 0)) (by decide)

theorem arrow_counts_owner : Det counts owner :=
  det_of_comp (fun c => if c.2.1 = 0 then .none else .exactThirds 2 1 0) (by decide)

theorem arrow_owner_expo : Det owner expo :=
  det_of_comp (fun o => if o = .none then 2 else 0) (by decide)

theorem arrow_expo_owner : Det expo owner :=
  det_of_comp (fun e => if e = 2 then .none else .exactThirds 2 1 0) (by decide)

theorem sep_owner_ratio : owner (0) = owner (1) ∧ ratio (0) ≠ ratio (1) :=
  ⟨by decide, by decide⟩

theorem sep_ratio_owner : ratio (1) = ratio (3) ∧ owner (1) ≠ owner (3) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 6) : Node (Fin 4) :=
  [node whole, node centroid, node owner, node counts, node expo, node ratio].getD i (node whole)

def edges : List (Fin 6 × Fin 6) := [(0, 1), (1, 0), (1, 2), (1, 5), (2, 3), (3, 2), (2, 4), (4, 2)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_whole_centroid, arrow_centroid_whole, arrow_centroid_owner, arrow_centroid_ratio, arrow_owner_counts, arrow_counts_owner, arrow_owner_expo, arrow_expo_owner⟩

def seps : List (Sep (Fin 4) 6) := [
  ⟨2, 5, 0, 1⟩,
  ⟨5, 2, 1, 3⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_owner_ratio, sep_ratio_owner⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true],
  [true, true, true, true, true, true],
  [false, false, true, true, true, false],
  [false, false, true, true, true, false],
  [false, false, true, true, true, false],
  [false, false, false, false, false, true]]

def hops : List (List (Fin 6)) := [
  [0, 1, 1, 1, 1, 1],
  [0, 1, 2, 2, 2, 5],
  [2, 2, 2, 3, 4, 2],
  [3, 3, 2, 3, 2, 3],
  [4, 4, 2, 2, 4, 4],
  [5, 5, 5, 5, 5, 5]]

def dists : List (List ℕ) := [
  [0, 1, 2, 3, 3, 2],
  [1, 0, 1, 2, 2, 1],
  [0, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 2, 0],
  [0, 0, 1, 2, 0, 0],
  [0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 0]]

def matrix (i j : Fin 6) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 6) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Freeze


/-! ## 7. gfy's unfinished thirds -/

namespace Thirds
open Prereg001Other.Thirds

instance : Nonempty State := ⟨state 0⟩

def depth : ℕ → ℕ := id
def st : ℕ → State := state
def aN : ℕ → ℕ := fun n => (state n).a
def bN : ℕ → ℕ := fun n => (state n).b
def uN : ℕ → ℕ := fun n => (state n).u
def den : ℕ → ℕ := denom
def ratio : ℕ → Bool := fun n => decide (0 < (state n).b ∧ (state n).a = 2 * (state n).b)

theorem inv (n : ℕ) : (state n).a = 2 * (state n).b ∧ (state n).u = 1 ∧ 3 * (state n).b + 1 = 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [state, step, pow_succ]; omega

theorem den_inj {m n : ℕ} (h : den m = den n) : m = n := Nat.pow_right_injective (by decide : 2 ≤ 4) h

theorem arrow_depth_st : Det depth st :=
  det_of_comp (state) fun _ => rfl

theorem arrow_st_aN : Det st aN :=
  det_of_comp (State.a) fun _ => rfl

theorem arrow_st_bN : Det st bN :=
  det_of_comp (State.b) fun _ => rfl

theorem arrow_st_uN : Det st uN :=
  det_of_comp (State.u) fun _ => rfl

theorem arrow_st_ratio : Det st ratio :=
  det_of_comp (fun s => decide (0 < s.b ∧ s.a = 2 * s.b)) fun _ => rfl

theorem arrow_aN_bN : Det aN bN :=
  det_of_comp (fun a => a / 2) fun n => by have := inv n; simp only [aN, bN]; omega

theorem arrow_bN_aN : Det bN aN :=
  det_of_comp (fun b => 2 * b) fun n => (inv n).1.symm

theorem arrow_bN_den : Det bN den :=
  det_of_comp (fun b => 3 * b + 1) fun n => (inv n).2.2

theorem arrow_den_bN : Det den bN :=
  det_of_comp (fun d => (d - 1) / 3) fun n => by have := inv n; simp only [den, denom, bN]; omega

theorem arrow_den_depth : Det den depth := fun _ _ h => den_inj h

theorem arrow_ratio_uN : Det ratio uN :=
  det_of_comp (fun _ => 1) fun n => (inv n).2.1.symm

theorem sep_uN_ratio : uN (0) = uN (1) ∧ ratio (0) ≠ ratio (1) :=
  ⟨by decide, by decide⟩

theorem sep_ratio_depth : ratio (1) = ratio (2) ∧ depth (1) ≠ depth (2) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 7) : Node (ℕ) :=
  [node depth, node st, node aN, node bN, node uN, node den, node ratio].getD i (node depth)

def edges : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (1, 3), (1, 4), (1, 6), (2, 3), (3, 2), (3, 5), (5, 3), (5, 0), (6, 4)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_depth_st, arrow_st_aN, arrow_st_bN, arrow_st_uN, arrow_st_ratio, arrow_aN_bN, arrow_bN_aN, arrow_bN_den, arrow_den_bN, arrow_den_depth, arrow_ratio_uN⟩

def seps : List (Sep (ℕ) 7) := [
  ⟨4, 6, 0, 1⟩,
  ⟨6, 0, 1, 2⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_uN_ratio, sep_ratio_depth⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true],
  [false, false, false, false, true, false, false],
  [true, true, true, true, true, true, true],
  [false, false, false, false, true, false, true]]

def hops : List (List (Fin 7)) := [
  [0, 1, 1, 1, 1, 1, 1],
  [3, 1, 2, 3, 4, 3, 6],
  [3, 3, 2, 3, 3, 3, 3],
  [5, 5, 2, 3, 5, 5, 5],
  [4, 4, 4, 4, 4, 4, 4],
  [0, 0, 3, 3, 0, 5, 0],
  [6, 6, 6, 6, 4, 6, 6]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 2, 3, 2],
  [3, 0, 1, 1, 1, 2, 1],
  [3, 4, 0, 1, 5, 2, 5],
  [2, 3, 1, 0, 4, 1, 4],
  [0, 0, 0, 0, 0, 0, 0],
  [1, 2, 2, 1, 3, 0, 3],
  [0, 0, 0, 0, 1, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 1, 0]]

def matrix (i j : Fin 7) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 7) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Thirds


/-! ## 8. The two-rail comparator and signed lanes -/

namespace Cmp
open ComparatorModel (verdict verdict_eq exitB runCmp runCmp_exitB)
open FrontierBUnique (laneDiff)

abbrev In := ℕ × ℕ

def inputs : In → In := id
def left : In → ℕ := Prod.fst
def right : In → ℕ := Prod.snd
def total : In → ℕ := fun x => x.1 + x.2
def diff : In → ℤ := laneDiff
def sign : In → ℤ := fun x => (laneDiff x).sign
def railA : In → Bool := fun x => verdict x.1 x.2
def railB : In → Bool := fun x => exitB x.1 x.2 (runCmp x.1 x.2)
def rails : In → Bool × Bool := fun x => (railA x, railB x)

theorem A_eq (x : In) : railA x = decide (diff x ≤ 0) := by
  rw [railA, verdict_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; unfold diff laneDiff; omega
theorem B_eq (x : In) : railB x = !railA x := by
  rw [railB, runCmp_exitB, railA, verdict_eq, ← decide_not, decide_eq_decide]; omega
theorem rails_eq (x : In) : rails x = (railA x, !railA x) := by rw [rails, B_eq]
theorem nonpos (z : ℤ) : decide (z.sign ≤ 0) = decide (z ≤ 0) := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h, h.le]
  · rfl
  · simp [Int.sign_eq_one_of_pos h, not_le.2 h]

theorem arrow_inputs_left : Det inputs left :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_inputs_right : Det inputs right :=
  det_of_comp (Prod.snd) fun _ => rfl

theorem arrow_inputs_total : Det inputs total :=
  det_of_comp (fun x => x.1 + x.2) fun _ => rfl

theorem arrow_inputs_diff : Det inputs diff :=
  det_of_comp (laneDiff) fun _ => rfl

theorem arrow_diff_sign : Det diff sign :=
  det_of_comp (Int.sign) fun _ => rfl

theorem arrow_sign_railA : Det sign railA :=
  det_of_comp (fun s => decide (s ≤ 0)) fun x => by rw [A_eq]; exact nonpos _

theorem arrow_railA_railB : Det railA railB :=
  det_of_comp (not) fun x => (B_eq x).symm

theorem arrow_railB_railA : Det railB railA :=
  det_of_comp (not) fun x => by simp [B_eq]

theorem arrow_railA_rails : Det railA rails :=
  det_of_comp (fun a => (a, !a)) fun x => (rails_eq x).symm

theorem arrow_rails_railA : Det rails railA :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem sep_left_right : left ((1, 1)) = left ((1, 0)) ∧ right ((1, 1)) ≠ right ((1, 0)) :=
  ⟨by decide, by decide⟩

theorem sep_left_total : left ((1, 1)) = left ((1, 0)) ∧ total ((1, 1)) ≠ total ((1, 0)) :=
  ⟨by decide, by decide⟩

theorem sep_left_railA : left ((1, 1)) = left ((1, 0)) ∧ railA ((1, 1)) ≠ railA ((1, 0)) :=
  ⟨by decide, by simp only [rails_eq, B_eq, A_eq]; decide⟩

theorem sep_right_left : right ((0, 0)) = right ((1, 0)) ∧ left ((0, 0)) ≠ left ((1, 0)) :=
  ⟨by decide, by decide⟩

theorem sep_right_total : right ((0, 0)) = right ((1, 0)) ∧ total ((0, 0)) ≠ total ((1, 0)) :=
  ⟨by decide, by decide⟩

theorem sep_right_railA : right ((0, 0)) = right ((1, 0)) ∧ railA ((0, 0)) ≠ railA ((1, 0)) :=
  ⟨by decide, by simp only [rails_eq, B_eq, A_eq]; decide⟩

theorem sep_total_left : total ((1, 0)) = total ((0, 1)) ∧ left ((1, 0)) ≠ left ((0, 1)) :=
  ⟨by decide, by decide⟩

theorem sep_total_right : total ((1, 0)) = total ((0, 1)) ∧ right ((1, 0)) ≠ right ((0, 1)) :=
  ⟨by decide, by decide⟩

theorem sep_total_railA : total ((1, 0)) = total ((0, 1)) ∧ railA ((1, 0)) ≠ railA ((0, 1)) :=
  ⟨by decide, by simp only [rails_eq, B_eq, A_eq]; decide⟩

theorem sep_diff_left : diff ((1, 1)) = diff ((2, 2)) ∧ left ((1, 1)) ≠ left ((2, 2)) :=
  ⟨by decide, by decide⟩

theorem sep_diff_right : diff ((1, 1)) = diff ((2, 2)) ∧ right ((1, 1)) ≠ right ((2, 2)) :=
  ⟨by decide, by decide⟩

theorem sep_diff_total : diff ((1, 1)) = diff ((2, 2)) ∧ total ((1, 1)) ≠ total ((2, 2)) :=
  ⟨by decide, by decide⟩

theorem sep_sign_diff : sign ((1, 0)) = sign ((2, 0)) ∧ diff ((1, 0)) ≠ diff ((2, 0)) :=
  ⟨by decide, by decide⟩

theorem sep_railA_sign : railA ((1, 1)) = railA ((0, 1)) ∧ sign ((1, 1)) ≠ sign ((0, 1)) :=
  ⟨by simp only [rails_eq, B_eq, A_eq]; decide, by decide⟩

def nodes (i : Fin 9) : Node (In) :=
  [node inputs, node left, node right, node total, node diff, node sign, node railA, node railB, node rails].getD i (node inputs)

def edges : List (Fin 9 × Fin 9) := [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 6), (6, 8), (8, 6)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_inputs_left, arrow_inputs_right, arrow_inputs_total, arrow_inputs_diff, arrow_diff_sign, arrow_sign_railA, arrow_railA_railB, arrow_railB_railA, arrow_railA_rails, arrow_rails_railA⟩

def seps : List (Sep (In) 9) := [
  ⟨1, 2, (1, 1), (1, 0)⟩,
  ⟨1, 3, (1, 1), (1, 0)⟩,
  ⟨1, 6, (1, 1), (1, 0)⟩,
  ⟨2, 1, (0, 0), (1, 0)⟩,
  ⟨2, 3, (0, 0), (1, 0)⟩,
  ⟨2, 6, (0, 0), (1, 0)⟩,
  ⟨3, 1, (1, 0), (0, 1)⟩,
  ⟨3, 2, (1, 0), (0, 1)⟩,
  ⟨3, 6, (1, 0), (0, 1)⟩,
  ⟨4, 1, (1, 1), (2, 2)⟩,
  ⟨4, 2, (1, 1), (2, 2)⟩,
  ⟨4, 3, (1, 1), (2, 2)⟩,
  ⟨5, 4, (1, 0), (2, 0)⟩,
  ⟨6, 5, (1, 1), (0, 1)⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_left_right, sep_left_total, sep_left_railA, sep_right_left, sep_right_total, sep_right_railA, sep_total_left, sep_total_right, sep_total_railA, sep_diff_left, sep_diff_right, sep_diff_total, sep_sign_diff, sep_railA_sign⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true],
  [false, true, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false],
  [false, false, false, false, true, true, true, true, true],
  [false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, true, true]]

def hops : List (List (Fin 9)) := [
  [0, 1, 2, 3, 4, 4, 4, 4, 4],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 5, 5, 5, 5],
  [5, 5, 5, 5, 5, 5, 6, 6, 6],
  [6, 6, 6, 6, 6, 6, 6, 7, 8],
  [7, 7, 7, 7, 7, 7, 6, 7, 6],
  [8, 8, 8, 8, 8, 8, 6, 6, 8]]

def dists : List (List ℕ) := [
  [0, 1, 1, 1, 1, 2, 3, 4, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 3],
  [0, 0, 0, 0, 0, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 0, 2],
  [0, 0, 0, 0, 0, 0, 1, 2, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 2, 2, 2, 2],
  [3, 3, 0, 4, 5, 5, 5, 5, 5],
  [6, 6, 7, 0, 8, 8, 8, 8, 8],
  [9, 9, 10, 11, 0, 0, 0, 0, 0],
  [9, 9, 10, 11, 12, 0, 0, 0, 0],
  [9, 9, 10, 11, 12, 13, 0, 0, 0],
  [9, 9, 10, 11, 12, 13, 0, 0, 0],
  [9, 9, 10, 11, 12, 13, 0, 0, 0]]

def matrix (i j : Fin 9) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 9) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


/-- The inputs are the join of total and difference. -/
theorem inputs_join : IsJoin inputs total diff :=
  ⟨(det_both_iff _ _ _).2 ⟨arrow_inputs_total, arrow_inputs_diff⟩,
   fun x y e => FrontierBUnique.lanes_rigid_sum_diff x y trivial trivial e⟩

theorem inputs_join_sides : IsJoin inputs left right := ⟨det_refl _, det_refl _⟩

end Cmp


/-! ## 9. Classical-shadow estimation readouts -/

namespace Records
open ClassicalShadowsBridge

abbrev RS := List Rec

def recs : RS → RS := id
def lanes : RS → Lanes := tally 2
def hitsN : RS → ℕ := fun r => (tally 2 r).pos + (tally 2 r).neg
def val : RS → ℤ := fun r => (tally 2 r).val
def estSum : RS → ℤ := fun r => (r.map (est 2)).sum
def len : RS → ℕ := List.length
def estimate : RS → ℚ := laneEstimate 2

instance : Nonempty Lanes := ⟨⟨0, 0⟩⟩

theorem arrow_recs_lanes : Det recs lanes :=
  det_of_comp (tally 2) fun _ => rfl

theorem arrow_recs_len : Det recs len :=
  det_of_comp (List.length) fun _ => rfl

theorem arrow_recs_estimate : Det recs estimate :=
  det_of_comp (laneEstimate 2) fun _ => rfl

theorem arrow_lanes_hitsN : Det lanes hitsN :=
  det_of_comp (fun l => l.pos + l.neg) fun _ => rfl

theorem arrow_lanes_val : Det lanes val :=
  det_of_comp (Lanes.val) fun _ => rfl

theorem arrow_val_estSum : Det val estSum :=
  det_of_comp (fun z => 3 * z) fun r => (tally_val 2 r).symm

theorem arrow_estSum_val : Det estSum val :=
  det_of_comp (fun z => z / 3) fun r => by simp [estSum, val, tally_val]

theorem sep_lanes_len : lanes ([(2, true)]) = lanes ([(2, true), (0, true)]) ∧ len ([(2, true)]) ≠ len ([(2, true), (0, true)]) :=
  ⟨by decide, by decide⟩

theorem sep_lanes_estimate : lanes ([(2, true)]) = lanes ([(2, true), (0, true)]) ∧ estimate ([(2, true)]) ≠ estimate ([(2, true), (0, true)]) :=
  ⟨by decide, by norm_num [estimate, laneEstimate, tally, lane, Lanes.add, Lanes.val]⟩

theorem sep_hitsN_val : hitsN ([(2, true), (2, false)]) = hitsN ([(2, true), (2, true)]) ∧ val ([(2, true), (2, false)]) ≠ val ([(2, true), (2, true)]) :=
  ⟨by decide, by decide⟩

theorem sep_val_hitsN : val ([(2, true), (2, false)]) = val ([(0, true)]) ∧ hitsN ([(2, true), (2, false)]) ≠ hitsN ([(0, true)]) :=
  ⟨by decide, by decide⟩

theorem sep_len_hitsN : len ([(2, true)]) = len ([(0, true)]) ∧ hitsN ([(2, true)]) ≠ hitsN ([(0, true)]) :=
  ⟨by decide, by decide⟩

theorem sep_len_val : len ([(2, true), (2, false)]) = len ([(2, true), (2, true)]) ∧ val ([(2, true), (2, false)]) ≠ val ([(2, true), (2, true)]) :=
  ⟨by decide, by decide⟩

theorem sep_len_estimate : len ([(2, true), (2, false)]) = len ([(2, true), (2, true)]) ∧ estimate ([(2, true), (2, false)]) ≠ estimate ([(2, true), (2, true)]) :=
  ⟨by decide, by norm_num [estimate, laneEstimate, tally, lane, Lanes.add, Lanes.val]⟩

theorem sep_estimate_hitsN : estimate ([(2, true)]) = estimate ([(2, true), (2, true)]) ∧ hitsN ([(2, true)]) ≠ hitsN ([(2, true), (2, true)]) :=
  ⟨by norm_num [estimate, laneEstimate, tally, lane, Lanes.add, Lanes.val], by decide⟩

theorem sep_estimate_val : estimate ([(2, true)]) = estimate ([(2, true), (2, true)]) ∧ val ([(2, true)]) ≠ val ([(2, true), (2, true)]) :=
  ⟨by norm_num [estimate, laneEstimate, tally, lane, Lanes.add, Lanes.val], by decide⟩

theorem sep_estimate_len : estimate ([(2, true)]) = estimate ([(2, true), (2, true)]) ∧ len ([(2, true)]) ≠ len ([(2, true), (2, true)]) :=
  ⟨by norm_num [estimate, laneEstimate, tally, lane, Lanes.add, Lanes.val], by decide⟩

def nodes (i : Fin 7) : Node (RS) :=
  [node recs, node lanes, node hitsN, node val, node estSum, node len, node estimate].getD i (node recs)

def edges : List (Fin 7 × Fin 7) := [(0, 1), (0, 5), (0, 6), (1, 2), (1, 3), (3, 4), (4, 3)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_recs_lanes, arrow_recs_len, arrow_recs_estimate, arrow_lanes_hitsN, arrow_lanes_val, arrow_val_estSum, arrow_estSum_val⟩

def seps : List (Sep (RS) 7) := [
  ⟨1, 5, [(2, true)], [(2, true), (0, true)]⟩,
  ⟨1, 6, [(2, true)], [(2, true), (0, true)]⟩,
  ⟨2, 3, [(2, true), (2, false)], [(2, true), (2, true)]⟩,
  ⟨3, 2, [(2, true), (2, false)], [(0, true)]⟩,
  ⟨5, 2, [(2, true)], [(0, true)]⟩,
  ⟨5, 3, [(2, true), (2, false)], [(2, true), (2, true)]⟩,
  ⟨5, 6, [(2, true), (2, false)], [(2, true), (2, true)]⟩,
  ⟨6, 2, [(2, true)], [(2, true), (2, true)]⟩,
  ⟨6, 3, [(2, true)], [(2, true), (2, true)]⟩,
  ⟨6, 5, [(2, true)], [(2, true), (2, true)]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_lanes_len, sep_lanes_estimate, sep_hitsN_val, sep_val_hitsN, sep_len_hitsN, sep_len_val, sep_len_estimate, sep_estimate_hitsN, sep_estimate_val, sep_estimate_len⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false],
  [false, false, true, false, false, false, false],
  [false, false, false, true, true, false, false],
  [false, false, false, true, true, false, false],
  [false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true]]

def hops : List (List (Fin 7)) := [
  [0, 1, 1, 1, 1, 5, 6],
  [1, 1, 2, 3, 3, 1, 1],
  [2, 2, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 4, 3, 3],
  [4, 4, 4, 3, 4, 4, 4],
  [5, 5, 5, 5, 5, 5, 5],
  [6, 6, 6, 6, 6, 6, 6]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1],
  [0, 0, 1, 1, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1],
  [0, 2, 0, 2, 2, 0, 1],
  [0, 3, 3, 0, 0, 0, 1],
  [0, 3, 3, 0, 0, 0, 1],
  [4, 4, 4, 5, 5, 0, 6],
  [7, 7, 7, 8, 8, 9, 0]]

def matrix (i j : Fin 7) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 7) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


theorem lanes_join : IsJoin lanes hitsN val :=
  ⟨(det_both_iff _ _ _).2 ⟨arrow_lanes_hitsN, arrow_lanes_val⟩, fun x y e => by
    have h1 : (tally 2 x).pos + (tally 2 x).neg = (tally 2 y).pos + (tally 2 y).neg := congrArg Prod.fst e
    have h2 : (tally 2 x).val = (tally 2 y).val := congrArg Prod.snd e
    unfold Lanes.val at h2
    change tally 2 x = tally 2 y
    cases hx : tally 2 x; cases hy : tally 2 y; rw [hx, hy] at h1 h2; simp only [Lanes.mk.injEq] at *; omega⟩

theorem estimate_of_val_len : Det (both val len) estimate :=
  det_of_comp (fun p => ((3 * p.1 : ℤ) : ℚ) / (p.2 : ℚ)) fun _ => rfl

end Records


namespace Trials
open ClassicalShadowsBridge

def trial : Trial → Trial := id
def state : Trial → Rec := Prod.fst
def seed : Trial → Axis × Bool := Prod.snd
def record : Trial → Rec := seeded observe
def axis : Trial → Axis := fun t => (seeded observe t).1
def estimate : Trial → ℤ := fun t => est 2 (seeded observe t)

theorem arrow_trial_state : Det trial state :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_trial_seed : Det trial seed :=
  det_of_comp (Prod.snd) fun _ => rfl

theorem arrow_trial_record : Det trial record :=
  det_of_comp (seeded observe) fun _ => rfl

theorem arrow_record_axis : Det record axis :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_seed_axis : Det seed axis :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_record_estimate : Det record estimate :=
  det_of_comp (est 2) fun _ => rfl

theorem sep_state_axis : state (((0, true), (0, true))) = state (((0, true), (1, true))) ∧ axis (((0, true), (0, true))) ≠ axis (((0, true), (1, true))) :=
  ⟨by decide, by decide⟩

theorem sep_state_estimate : state (((0, true), (0, true))) = state (((0, true), (2, true))) ∧ estimate (((0, true), (0, true))) ≠ estimate (((0, true), (2, true))) :=
  ⟨by decide, by decide⟩

theorem sep_seed_state : seed (((0, true), (0, true))) = seed (((2, true), (0, true))) ∧ state (((0, true), (0, true))) ≠ state (((2, true), (0, true))) :=
  ⟨by decide, by decide⟩

theorem sep_seed_estimate : seed (((0, true), (2, false))) = seed (((2, true), (2, false))) ∧ estimate (((0, true), (2, false))) ≠ estimate (((2, true), (2, false))) :=
  ⟨by decide, by decide⟩

theorem sep_record_state : record (((0, true), (0, true))) = record (((2, true), (0, true))) ∧ state (((0, true), (0, true))) ≠ state (((2, true), (0, true))) :=
  ⟨by decide, by decide⟩

theorem sep_record_seed : record (((0, true), (0, true))) = record (((0, true), (0, false))) ∧ seed (((0, true), (0, true))) ≠ seed (((0, true), (0, false))) :=
  ⟨by decide, by decide⟩

theorem sep_estimate_axis : estimate (((0, true), (0, true))) = estimate (((0, true), (1, true))) ∧ axis (((0, true), (0, true))) ≠ axis (((0, true), (1, true))) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 6) : Node (Trial) :=
  [node trial, node state, node seed, node record, node axis, node estimate].getD i (node trial)

def edges : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3), (3, 4), (2, 4), (3, 5)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_trial_state, arrow_trial_seed, arrow_trial_record, arrow_record_axis, arrow_seed_axis, arrow_record_estimate⟩

def seps : List (Sep (Trial) 6) := [
  ⟨1, 4, ((0, true), (0, true)), ((0, true), (1, true))⟩,
  ⟨1, 5, ((0, true), (0, true)), ((0, true), (2, true))⟩,
  ⟨2, 1, ((0, true), (0, true)), ((2, true), (0, true))⟩,
  ⟨2, 5, ((0, true), (2, false)), ((2, true), (2, false))⟩,
  ⟨3, 1, ((0, true), (0, true)), ((2, true), (0, true))⟩,
  ⟨3, 2, ((0, true), (0, true)), ((0, true), (0, false))⟩,
  ⟨5, 4, ((0, true), (0, true)), ((0, true), (1, true))⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_state_axis, sep_state_estimate, sep_seed_state, sep_seed_estimate, sep_record_state, sep_record_seed, sep_estimate_axis⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true],
  [false, true, false, false, false, false],
  [false, false, true, false, true, false],
  [false, false, false, true, true, true],
  [false, false, false, false, true, false],
  [false, false, false, false, false, true]]

def hops : List (List (Fin 6)) := [
  [0, 1, 2, 3, 2, 3],
  [1, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 4, 2],
  [3, 3, 3, 3, 4, 5],
  [4, 4, 4, 4, 4, 4],
  [5, 5, 5, 5, 5, 5]]

def dists : List (List ℕ) := [
  [0, 1, 1, 1, 2, 2],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1],
  [2, 2, 0, 3, 0, 3],
  [4, 4, 5, 0, 0, 0],
  [2, 2, 5, 3, 0, 3],
  [4, 4, 5, 6, 6, 0]]

def matrix (i j : Fin 6) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 6) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

theorem trial_join : IsJoin trial state seed := ⟨det_refl _, det_refl _⟩

end Trials


/-! ## 10. Cost models -/

namespace Cost
open CostModelSeparation

def work : List Pair → List Pair := id
def view : List Pair → Finset Pair := distinctView
def shared : List Pair → ℕ := sharedCost
def len : List Pair → ℕ := List.length
def routed : List Pair → ℕ := routedCost

theorem arrow_work_view : Det work view :=
  det_of_comp (distinctView) fun _ => rfl

theorem arrow_work_len : Det work len :=
  det_of_comp (List.length) fun _ => rfl

theorem arrow_work_routed : Det work routed :=
  det_of_comp (routedCost) fun _ => rfl

theorem arrow_view_shared : Det view shared :=
  det_of_comp (Finset.card) fun w => by rw [shared, sharedCost_eq_distinct, distinct_eq_card]; rfl

theorem sep_view_len : view ([0]) = view ([0, 0]) ∧ len ([0]) ≠ len ([0, 0]) :=
  ⟨by decide, by decide⟩

theorem sep_view_routed : view ([0]) = view ([0, 0]) ∧ routed ([0]) ≠ routed ([0, 0]) :=
  ⟨by decide, by decide⟩

theorem sep_shared_view : shared ([0]) = shared ([1]) ∧ view ([0]) ≠ view ([1]) :=
  ⟨by decide, by decide⟩

theorem sep_len_shared : len ([0, 0]) = len ([0, 1]) ∧ shared ([0, 0]) ≠ shared ([0, 1]) :=
  ⟨by decide, by decide⟩

theorem sep_len_routed : len ([0, 0]) = len ([0, 1]) ∧ routed ([0, 0]) ≠ routed ([0, 1]) :=
  ⟨by decide, by decide⟩

theorem sep_routed_shared : routed ([0, 1]) = routed ([0, 0, 0]) ∧ shared ([0, 1]) ≠ shared ([0, 0, 0]) :=
  ⟨by decide, by decide⟩

theorem sep_routed_len : routed ([0, 1]) = routed ([0, 0, 0]) ∧ len ([0, 1]) ≠ len ([0, 0, 0]) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 5) : Node (List Pair) :=
  [node work, node view, node shared, node len, node routed].getD i (node work)

def edges : List (Fin 5 × Fin 5) := [(0, 1), (0, 3), (0, 4), (1, 2)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_work_view, arrow_work_len, arrow_work_routed, arrow_view_shared⟩

def seps : List (Sep (List Pair) 5) := [
  ⟨1, 3, [0], [0, 0]⟩,
  ⟨1, 4, [0], [0, 0]⟩,
  ⟨2, 1, [0], [1]⟩,
  ⟨3, 2, [0, 0], [0, 1]⟩,
  ⟨3, 4, [0, 0], [0, 1]⟩,
  ⟨4, 2, [0, 1], [0, 0, 0]⟩,
  ⟨4, 3, [0, 1], [0, 0, 0]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_view_len, sep_view_routed, sep_shared_view, sep_len_shared, sep_len_routed, sep_routed_shared, sep_routed_len⟩

def table : List (List Bool) := [
  [true, true, true, true, true],
  [false, true, true, false, false],
  [false, false, true, false, false],
  [false, false, false, true, false],
  [false, false, false, false, true]]

def hops : List (List (Fin 5)) := [
  [0, 1, 1, 3, 4],
  [1, 1, 2, 1, 1],
  [2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4]]

def dists : List (List ℕ) := [
  [0, 1, 2, 1, 1],
  [0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1],
  [0, 2, 0, 0, 1],
  [3, 3, 3, 0, 4],
  [5, 5, 5, 6, 0]]

def matrix (i j : Fin 5) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 5) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Cost



/-! ## 11. gln's shadow flags of a forest -/

namespace Shadows
open FanForestKnowsAt AssumedShadow
open GaussianFoundations.Nullstellensatz (shadowOf)

/-- Forests reachable from one seed inside the window of 10 addresses. -/
abbrev WF10 := {f : Forest // FrontierMultOne.Reachable 1 f ∧ f.next ≤ 10}

def mk (ms : List Move) (h : (exec (seeds 1) ms).next ≤ 10) : WF10 := ⟨exec (seeds 1) ms, ⟨ms, rfl⟩, h⟩

theorem wf (x : WF10) : WF x.1 := by
  obtain ⟨f, ⟨ms, rfl⟩, -⟩ := x; exact wf_exec (wf_seeds 1) ms

instance : Nonempty Forest := ⟨seeds 0⟩
noncomputable instance : Nonempty (GaussianFoundations.Flag (Slots 10)) := ⟨shadowOf Coarse (liveIn (seeds 1))⟩
instance : Nonempty (Slots 10) := ⟨⊥⟩

def forest : WF10 → Forest := Subtype.val
def receipts : WF10 → Fin 10 → Option (List Addr) := fun x i => receipt x.1 i
def live : WF10 → Slots 10 := fun x => liveSlots 10 x.1
noncomputable def full : WF10 → GaussianFoundations.Flag (Slots 10) := fun x => shadowOf (fun _ => True) (liveIn x.1)
noncomputable def coarse : WF10 → GaussianFoundations.Flag (Slots 10) := fun x => shadowOf Coarse (liveIn x.1)
def leafN : WF10 → ℕ := fun x => count x.1

theorem live_ext {x y : WF10} (h : ∀ c, c ∈ x.1.live ↔ c ∈ y.1.live) : live x = live y := by
  simp only [live, liveSlots, h]

theorem coarse_iff (x y : WF10) : coarse x = coarse y ↔ leafN x = leafN y :=
  coarse_shadow_iff_count (wf x) (wf y) (by norm_num) x.2.2 y.2.2

theorem live_ne {x y : WF10} (h : (live x).set ≠ (live y).set) : live x ≠ live y := fun e => h (congrArg _ e)

theorem arrow_forest_receipts : Det forest receipts :=
  det_of_comp (fun f i => receipt f i) fun _ => rfl

theorem arrow_receipts_live : Det receipts live := fun x y e => live_ext fun c => by
    have := congrFun (FrontierBUnique.receipts_rigid_below 1 10 x.1 y.1 x.2 y.2 fun i hi => congrFun e ⟨i, hi⟩) c
    simpa [FrontierMultOne.fanData, mem] using congrArg Prod.fst this

theorem arrow_live_full : Det live full :=
  det_of_comp (GaussianFoundations.Flag.ind) fun x => (full_shadow x.1).shadowOf_eq.symm

theorem arrow_full_live : Det full live :=
  det_of_comp (fun E => E 1) fun x => full_shadow_recovers x.1

theorem arrow_full_leafN : Det full leafN :=
  det_of_comp (fun E => ⌊E.mean⌋₊) fun x => by rw [full, full_shadow_mean (wf x) x.2.2, Nat.floor_natCast]; rfl

theorem arrow_leafN_coarse : Det leafN coarse := fun x y e => (coarse_iff x y).2 e

theorem arrow_coarse_leafN : Det coarse leafN :=
  det_of_comp (fun E => ⌊E.mean⌋₊) fun x => by
    have h := coarse_shadow (liveIn_bot (N := 10) x.1) (by rw [rk_top_slots]; norm_num)
    rw [coarse, h.shadowOf_eq, h.mean, liveIn_top, rk_liveSlots (wf x) x.2.2, Nat.floor_natCast]; rfl

theorem sep_receipts_forest : receipts (mk [] (by decide)) = receipts (mk [D_ 0, R_ 0 [1, 2]] (by decide)) ∧ forest (mk [] (by decide)) ≠ forest (mk [D_ 0, R_ 0 [1, 2]] (by decide)) :=
  ⟨by decide, by decide⟩

theorem sep_live_receipts : live (mk [D_ 0, T_ 1, D_ 2] (by decide)) = live (mk [D_ 0, D_ 1, T_ 2] (by decide)) ∧ receipts (mk [D_ 0, T_ 1, D_ 2] (by decide)) ≠ receipts (mk [D_ 0, D_ 1, T_ 2] (by decide)) :=
  ⟨live_ext (sameSet_iff.1 (by decide)), by decide⟩

theorem sep_coarse_live : coarse (mk [D_ 0, T_ 1, T_ 2] (by decide)) = coarse (mk [T_ 0, D_ 1, D_ 2, D_ 3] (by decide)) ∧ live (mk [D_ 0, T_ 1, T_ 2] (by decide)) ≠ live (mk [T_ 0, D_ 1, D_ 2, D_ 3] (by decide)) :=
  ⟨(coarse_iff _ _).2 rfl, live_ne (by decide)⟩

noncomputable def nodes (i : Fin 6) : Node (WF10) :=
  [node forest, node receipts, node live, node full, node coarse, node leafN].getD i (node forest)

def edges : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 2), (3, 5), (5, 4), (4, 5)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_forest_receipts, arrow_receipts_live, arrow_live_full, arrow_full_live, arrow_full_leafN, arrow_leafN_coarse, arrow_coarse_leafN⟩

noncomputable def seps : List (Sep (WF10) 6) := [
  ⟨1, 0, mk [] (by decide), mk [D_ 0, R_ 0 [1, 2]] (by decide)⟩,
  ⟨2, 1, mk [D_ 0, T_ 1, D_ 2] (by decide), mk [D_ 0, D_ 1, T_ 2] (by decide)⟩,
  ⟨4, 2, mk [D_ 0, T_ 1, T_ 2] (by decide), mk [T_ 0, D_ 1, D_ 2, D_ 3] (by decide)⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_receipts_forest, sep_live_receipts, sep_coarse_live⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true],
  [false, true, true, true, true, true],
  [false, false, true, true, true, true],
  [false, false, true, true, true, true],
  [false, false, false, false, true, true],
  [false, false, false, false, true, true]]

def hops : List (List (Fin 6)) := [
  [0, 1, 1, 1, 1, 1],
  [1, 1, 2, 2, 2, 2],
  [2, 2, 2, 3, 3, 3],
  [3, 3, 2, 3, 5, 5],
  [4, 4, 4, 4, 4, 5],
  [5, 5, 5, 5, 4, 5]]

def dists : List (List ℕ) := [
  [0, 1, 2, 3, 5, 4],
  [0, 0, 1, 2, 4, 3],
  [0, 0, 0, 1, 3, 2],
  [0, 0, 1, 0, 2, 1],
  [0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 1, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0],
  [0, 1, 2, 2, 0, 0],
  [0, 1, 2, 2, 0, 0]]

def matrix (i j : Fin 6) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 6) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Shadows



/-! ## 12. Parses of the wire grammar -/

namespace Parse
open AssumedCircuit ReadoutHistoryBridge

abbrev VE := {e : Expr // ValidE e}

def lit (b : List Bool) : Operand := .lit b
def bin (o : Op) (a b : List Bool) : VE := ⟨.app (.legacy o) [lit a, lit b], by simp [lit, ValidE, ValidL, ValidO, Tag.arity]⟩
def un (b : List Bool) : VE := ⟨.app (.esc true false false false false) [lit b], by simp [lit, ValidE, ValidL, ValidO, Tag.arity]⟩

instance : Nonempty Expr := ⟨.app (.legacy .D) []⟩
instance : Nonempty Tag := ⟨.legacy .D⟩

def tagOf : Expr → Tag | .app g _ => g

def tree : VE → Expr := Subtype.val
def word : VE → W := fun e => encE e.1
def trajectory : VE → List BaryPoint := fun e => forwardTrajectory (encE e.1)
def tag : VE → Tag := fun e => tagOf e.1
def arity : VE → ℕ := fun e => (tagOf e.1).arity
def len : VE → ℕ := fun e => (encE e.1).length
def value : VE → ℚ := fun e => lowerE ratInterp e.1

theorem arrow_tree_word : Det tree word :=
  det_of_comp (encE) fun _ => rfl

theorem arrow_word_tree : Det word tree := fun x y h => unique_parse_E ⟨x.2, rfl⟩ ⟨y.2, h.symm⟩

theorem arrow_word_trajectory : Det word trajectory :=
  det_of_comp (forwardTrajectory) fun _ => rfl

theorem arrow_trajectory_word : Det trajectory word :=
  det_of_comp (fun t => (invertTrajectory t).getD []) fun e => by simp [trajectory, word, invert_trajectory_exact]

theorem arrow_tree_tag : Det tree tag :=
  det_of_comp (tagOf) fun _ => rfl

theorem arrow_tag_arity : Det tag arity :=
  det_of_comp (Tag.arity) fun _ => rfl

theorem arrow_word_len : Det word len :=
  det_of_comp (List.length) fun _ => rfl

theorem arrow_tree_value : Det tree value :=
  det_of_comp (lowerE ratInterp) fun _ => rfl

theorem sep_tag_value : tag (bin .D [true] []) = tag (bin .D [] []) ∧ value (bin .D [true] []) ≠ value (bin .D [] []) :=
  ⟨by decide, by norm_num [value, bin, un, lit, lowerE, lowerL, lowerO, ratInterp, legacyVal, blockVal]⟩

theorem sep_tag_len : tag (bin .D [true] []) = tag (bin .D [false, false] []) ∧ len (bin .D [true] []) ≠ len (bin .D [false, false] []) :=
  ⟨by decide, by decide⟩

theorem sep_arity_tag : arity (bin .D [true] []) = arity (bin .T [] []) ∧ tag (bin .D [true] []) ≠ tag (bin .T [] []) :=
  ⟨by decide, by decide⟩

theorem sep_len_arity : len (bin .D [true, true, true] []) = len (un []) ∧ arity (bin .D [true, true, true] []) ≠ arity (un []) :=
  ⟨by decide, by decide⟩

theorem sep_len_value : len (bin .D [true] []) = len (bin .B [] [true]) ∧ value (bin .D [true] []) ≠ value (bin .B [] [true]) :=
  ⟨by decide, by norm_num [value, bin, un, lit, lowerE, lowerL, lowerO, ratInterp, legacyVal, blockVal]⟩

theorem sep_value_arity : value (bin .T [] []) = value (un []) ∧ arity (bin .T [] []) ≠ arity (un []) :=
  ⟨by norm_num [value, bin, un, lit, lowerE, lowerL, lowerO, ratInterp, legacyVal, blockVal], by decide⟩

theorem sep_value_len : value (bin .D [true] []) = value (bin .D [false, false] []) ∧ len (bin .D [true] []) ≠ len (bin .D [false, false] []) :=
  ⟨by norm_num [value, bin, un, lit, lowerE, lowerL, lowerO, ratInterp, legacyVal, blockVal], by decide⟩

def nodes (i : Fin 7) : Node (VE) :=
  [node tree, node word, node trajectory, node tag, node arity, node len, node value].getD i (node tree)

def edges : List (Fin 7 × Fin 7) := [(0, 1), (1, 0), (1, 2), (2, 1), (0, 3), (3, 4), (1, 5), (0, 6)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_tree_word, arrow_word_tree, arrow_word_trajectory, arrow_trajectory_word, arrow_tree_tag, arrow_tag_arity, arrow_word_len, arrow_tree_value⟩

def seps : List (Sep (VE) 7) := [
  ⟨3, 6, bin .D [true] [], bin .D [] []⟩,
  ⟨3, 5, bin .D [true] [], bin .D [false, false] []⟩,
  ⟨4, 3, bin .D [true] [], bin .T [] []⟩,
  ⟨5, 4, bin .D [true, true, true] [], un []⟩,
  ⟨5, 6, bin .D [true] [], bin .B [] [true]⟩,
  ⟨6, 4, bin .T [] [], un []⟩,
  ⟨6, 5, bin .D [true] [], bin .D [false, false] []⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_tag_value, sep_tag_len, sep_arity_tag, sep_len_arity, sep_len_value, sep_value_arity, sep_value_len⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false],
  [false, false, false, false, true, false, false],
  [false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true]]

def hops : List (List (Fin 7)) := [
  [0, 1, 1, 3, 3, 1, 6],
  [0, 1, 2, 0, 0, 5, 0],
  [1, 1, 2, 1, 1, 1, 1],
  [3, 3, 3, 3, 4, 3, 3],
  [4, 4, 4, 4, 4, 4, 4],
  [5, 5, 5, 5, 5, 5, 5],
  [6, 6, 6, 6, 6, 6, 6]]

def dists : List (List ℕ) := [
  [0, 1, 2, 1, 2, 2, 1],
  [1, 0, 1, 2, 3, 1, 2],
  [2, 1, 0, 3, 4, 2, 3],
  [0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 2, 0, 1, 0],
  [3, 3, 3, 3, 3, 0, 4],
  [5, 5, 5, 5, 5, 6, 0]]

def matrix (i j : Fin 7) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 7) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Parse


/-! ## 13. Donor plans -/

namespace Donor
open AssumedProduct (Plan)
open Prereg001Graph (receiptShape RTree extract extract_receiptShape)

instance : Nonempty Plan := ⟨.unit⟩
instance : Nonempty RTree := ⟨.node 0 []⟩

def plan : Plan → Plan := id
def shape : Plan → RTree := receiptShape
def size : Plan → ℕ := Plan.size
def events : Plan → ℕ := Plan.events
def short : Plan → ℕ := fun p => Prereg001Other.shortLen p.size

theorem arrow_plan_shape : Det plan shape :=
  det_of_comp (receiptShape) fun _ => rfl

theorem arrow_shape_plan : Det shape plan :=
  det_of_comp (extract) extract_receiptShape

theorem arrow_plan_size : Det plan size :=
  det_of_comp (Plan.size) fun _ => rfl

theorem arrow_plan_events : Det plan events :=
  det_of_comp (Plan.events) fun _ => rfl

theorem arrow_size_short : Det size short :=
  det_of_comp (Prereg001Other.shortLen) fun _ => rfl

theorem sep_size_events : size (Plan.ter) = size (Prereg001Graph.planDD) ∧ events (Plan.ter) ≠ events (Prereg001Graph.planDD) :=
  ⟨by decide, by decide⟩

theorem sep_events_short : events (Prereg001Graph.planDD) = events (Plan.three Plan.ter .unit .unit) ∧ short (Prereg001Graph.planDD) ≠ short (Plan.three Plan.ter .unit .unit) :=
  ⟨by decide, by decide⟩

theorem sep_short_size : short (Plan.ter) = short (Plan.bin) ∧ size (Plan.ter) ≠ size (Plan.bin) :=
  ⟨by decide, by decide⟩

def nodes (i : Fin 5) : Node (Plan) :=
  [node plan, node shape, node size, node events, node short].getD i (node plan)

def edges : List (Fin 5 × Fin 5) := [(0, 1), (1, 0), (0, 2), (0, 3), (2, 4)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_plan_shape, arrow_shape_plan, arrow_plan_size, arrow_plan_events, arrow_size_short⟩

def seps : List (Sep (Plan) 5) := [
  ⟨2, 3, Plan.ter, Prereg001Graph.planDD⟩,
  ⟨3, 4, Prereg001Graph.planDD, Plan.three Plan.ter .unit .unit⟩,
  ⟨4, 2, Plan.ter, Plan.bin⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_size_events, sep_events_short, sep_short_size⟩

def table : List (List Bool) := [
  [true, true, true, true, true],
  [true, true, true, true, true],
  [false, false, true, false, true],
  [false, false, false, true, false],
  [false, false, false, false, true]]

def hops : List (List (Fin 5)) := [
  [0, 1, 2, 3, 2],
  [0, 1, 0, 0, 0],
  [2, 2, 2, 2, 4],
  [3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4]]

def dists : List (List ℕ) := [
  [0, 1, 1, 1, 2],
  [1, 0, 2, 2, 3],
  [0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [1, 1, 1, 0, 1],
  [0, 0, 2, 0, 0]]

def matrix (i j : Fin 5) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 5) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Donor


/-! ## 14. Expression trees and gln's power sums -/

namespace Poly
open FrontierBUnique.Expr
open PadicSections.G.FunctionFieldLanglands.GenericPurity (ps ps_inj)

abbrev E := FrontierBUnique.Expr
instance : Nonempty E := ⟨x⟩

def tree : E → E := id
def polyN : E → Multiset Mono := poly
def rootsN : E → Multiset ℚ := roots
noncomputable def psums : E → ℕ → ℚ := fun e => ps (roots e)
def probes : E → ℕ → ℚ := probe
def probe0 : E → ℚ := fun e => probe e 0
def probe1 : E → ℚ := fun e => probe e 1
def fix : E → ℚ := fixture
def leafN : E → ℕ := leaves

def e3x : E := add (add x x) x
def e2y : E := add y y
def exy : E := mul x y

theorem probes_eq (e : E) : probes e = psums e := funext (probe_eq_ps e)
theorem p0 (e : E) : probe0 e = (Multiset.card (poly e) : ℚ) := by
  simp [probe0, probe_eq_ps, ps, roots]

theorem arrow_tree_polyN : Det tree polyN :=
  det_of_comp (poly) fun _ => rfl

theorem arrow_tree_leafN : Det tree leafN :=
  det_of_comp (leaves) fun _ => rfl

theorem arrow_polyN_rootsN : Det polyN rootsN :=
  det_of_comp (Multiset.map root) fun _ => rfl

theorem arrow_rootsN_polyN : Det rootsN polyN := fun _ _ h => roots_inj h

theorem arrow_rootsN_psums : Det rootsN psums :=
  det_of_comp (ps) fun _ => rfl

theorem arrow_psums_rootsN : Det psums rootsN := fun e f h => ps_inj (zero_notMem_roots e) (zero_notMem_roots f) 0 fun n _ => congrFun h n

theorem arrow_psums_probes : Det psums probes :=
  det_of_comp (id) fun e => (probes_eq e).symm

theorem arrow_probes_psums : Det probes psums :=
  det_of_comp (id) probes_eq

theorem arrow_probes_probe0 : Det probes probe0 :=
  det_of_comp (fun p => p 0) fun _ => rfl

theorem arrow_probes_probe1 : Det probes probe1 :=
  det_of_comp (fun p => p 1) fun _ => rfl

theorem arrow_polyN_fix : Det polyN fix :=
  det_of_comp (fun m => (m.map (monoEval (1 / 3) (1 / 2) 2)).sum) fun e => (eval_eq_poly _ _ _ e).symm

theorem sep_polyN_leafN : polyN (f₀) = polyN (f₁) ∧ leafN (f₀) ≠ leafN (f₁) :=
  ⟨fixture_same.1, by decide⟩

theorem sep_probe0_probe1 : probe0 (x) = probe0 (y) ∧ probe1 (x) ≠ probe1 (y) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_probe0_fix : probe0 (x) = probe0 (y) ∧ fix (x) ≠ fix (y) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_probe1_probe0 : probe1 (exy) = probe1 (e2y) ∧ probe0 (exy) ≠ probe0 (e2y) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_probe1_fix : probe1 (exy) = probe1 (e2y) ∧ fix (exy) ≠ fix (e2y) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_fix_probe0 : fix (f₀) = fix (f₂) ∧ probe0 (f₀) ≠ probe0 (f₂) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_fix_probe1 : fix (f₀) = fix (f₂) ∧ probe1 (f₀) ≠ probe1 (f₂) :=
  ⟨by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂], by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_leafN_probe0 : leafN (exy) = leafN (e2y) ∧ probe0 (exy) ≠ probe0 (e2y) :=
  ⟨by decide, by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_leafN_probe1 : leafN (x) = leafN (y) ∧ probe1 (x) ≠ probe1 (y) :=
  ⟨by decide, by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

theorem sep_leafN_fix : leafN (x) = leafN (y) ∧ fix (x) ≠ fix (y) :=
  ⟨by decide, by norm_num [probe0, probe1, fix, probe, fixture, eval, e3x, e2y, exy, f₀, f₁, f₂]⟩

noncomputable def nodes (i : Fin 9) : Node (E) :=
  [node tree, node polyN, node rootsN, node psums, node probes, node probe0, node probe1, node fix, node leafN].getD i (node tree)

def edges : List (Fin 9 × Fin 9) := [(0, 1), (0, 8), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (4, 6), (1, 7)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_tree_polyN, arrow_tree_leafN, arrow_polyN_rootsN, arrow_rootsN_polyN, arrow_rootsN_psums, arrow_psums_rootsN, arrow_psums_probes, arrow_probes_psums, arrow_probes_probe0, arrow_probes_probe1, arrow_polyN_fix⟩

noncomputable def seps : List (Sep (E) 9) := [
  ⟨1, 8, f₀, f₁⟩,
  ⟨5, 6, x, y⟩,
  ⟨5, 7, x, y⟩,
  ⟨6, 5, exy, e2y⟩,
  ⟨6, 7, exy, e2y⟩,
  ⟨7, 5, f₀, f₂⟩,
  ⟨7, 6, f₀, f₂⟩,
  ⟨8, 5, exy, e2y⟩,
  ⟨8, 6, x, y⟩,
  ⟨8, 7, x, y⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_polyN_leafN, sep_probe0_probe1, sep_probe0_fix, sep_probe1_probe0, sep_probe1_fix, sep_fix_probe0, sep_fix_probe1, sep_leafN_probe0, sep_leafN_probe1, sep_leafN_fix⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, true, true, true, false],
  [false, true, true, true, true, true, true, true, false],
  [false, true, true, true, true, true, true, true, false],
  [false, true, true, true, true, true, true, true, false],
  [false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 9)) := [
  [0, 1, 1, 1, 1, 1, 1, 1, 8],
  [1, 1, 2, 2, 2, 2, 2, 7, 1],
  [2, 1, 2, 3, 3, 3, 3, 1, 2],
  [3, 2, 2, 3, 4, 4, 4, 2, 3],
  [4, 3, 3, 3, 4, 5, 6, 3, 4],
  [5, 5, 5, 5, 5, 5, 5, 5, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 8, 8]]

def dists : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 5, 2, 1],
  [0, 0, 1, 2, 3, 4, 4, 1, 0],
  [0, 1, 0, 1, 2, 3, 3, 2, 0],
  [0, 2, 1, 0, 1, 2, 2, 3, 0],
  [0, 3, 2, 1, 0, 1, 1, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 0, 1, 2, 0],
  [0, 3, 3, 3, 3, 3, 0, 4, 0],
  [0, 5, 5, 5, 5, 5, 6, 0, 0],
  [7, 7, 7, 7, 7, 7, 8, 9, 0]]

def matrix (i j : Fin 9) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 9) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Poly


/-! ## 15. Two-parameter spectra -/

namespace Spectra
open FontaineMazurTheory.Local.Parameters.Symmetric (character)
open FrontierBIncrement (total total_eq_character)

abbrev AB := ℂ × ℂ

def pair : AB → AB := id
def spec : AB → Multiset ℂ := fun p => {p.1, p.2}
def tr : AB → ℂ := fun p => p.1 + p.2
def dt : AB → ℂ := fun p => p.1 * p.2
def td : AB → ℂ × ℂ := fun p => (tr p, dt p)
def chars : AB → ℕ → ℂ := fun p => character (tr p) (dt p)
def totals : AB → ℕ → ℂ := fun p => total (tr p) (-dt p)
def h2 : AB → ℂ := fun p => character (tr p) (dt p) 2

theorem h2_eq (p : AB) : h2 p = tr p * tr p - dt p := by simp [h2, character]

theorem spec_eq {p q : AB} (h : td p = td q) : spec p = spec q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [td, tr, dt, Prod.mk.injEq] at h
  have : (a - c) * (a - d) = 0 := by linear_combination a * h.1 - h.2
  rcases mul_eq_zero.1 this with e | e
  · obtain rfl : a = c := sub_eq_zero.1 e
    obtain rfl : b = d := add_left_cancel h.1
    rfl
  · obtain rfl : a = d := sub_eq_zero.1 e
    obtain rfl : b = c := by linear_combination h.1
    exact Multiset.pair_comm _ _

theorem td_of_chars {p q : AB} (h : chars p = chars q) : td p = td q := by
  have h1 : tr p = tr q := congrFun h 1
  have h2' : h2 p = h2 q := congrFun h 2
  rw [h2_eq, h2_eq, h1] at h2'
  exact Prod.ext h1 (sub_right_injective h2')

theorem arrow_pair_spec : Det pair spec :=
  det_of_comp (spec) fun _ => rfl

theorem arrow_spec_tr : Det spec tr :=
  det_of_comp (Multiset.sum) fun p => by simp [spec, tr]

theorem arrow_spec_dt : Det spec dt :=
  det_of_comp (Multiset.prod) fun p => by simp [spec, dt]

theorem arrow_spec_td : Det spec td :=
  det_of_comp (fun m => (m.sum, m.prod)) fun p => by simp [spec, td, tr, dt]

theorem arrow_td_spec : Det td spec := fun _ _ h => spec_eq h

theorem arrow_td_chars : Det td chars :=
  det_of_comp (fun t => character t.1 t.2) fun _ => rfl

theorem arrow_chars_td : Det chars td := fun _ _ h => td_of_chars h

theorem arrow_chars_totals : Det chars totals :=
  det_of_comp (id) fun p => funext fun m => FrontierBIncrement.character_eq_total _ _ m

theorem arrow_totals_chars : Det totals chars :=
  det_of_comp (id) fun p => funext fun m => (FrontierBIncrement.character_eq_total _ _ m).symm

theorem arrow_chars_h2 : Det chars h2 :=
  det_of_comp (fun c => c 2) fun _ => rfl

theorem sep_spec_pair : spec ((0, 1)) = spec ((1, 0)) ∧ pair ((0, 1)) ≠ pair ((1, 0)) :=
  ⟨spec_eq (by norm_num [td, tr, dt]), by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_tr_dt : tr ((0, 2)) = tr ((1, 1)) ∧ dt ((0, 2)) ≠ dt ((1, 1)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_tr_h2 : tr ((0, 2)) = tr ((1, 1)) ∧ h2 ((0, 2)) ≠ h2 ((1, 1)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_dt_tr : dt ((0, 1)) = dt ((0, 2)) ∧ tr ((0, 1)) ≠ tr ((0, 2)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_dt_h2 : dt ((0, 1)) = dt ((0, 2)) ∧ h2 ((0, 1)) ≠ h2 ((0, 2)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_h2_tr : h2 ((2, 0)) = h2 ((2, -2)) ∧ tr ((2, 0)) ≠ tr ((2, -2)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

theorem sep_h2_dt : h2 ((2, 0)) = h2 ((2, -2)) ∧ dt ((2, 0)) ≠ dt ((2, -2)) :=
  ⟨by norm_num [pair, tr, dt, td, h2_eq], by norm_num [pair, tr, dt, td, h2_eq]⟩

noncomputable def nodes (i : Fin 8) : Node (AB) :=
  [node pair, node spec, node tr, node dt, node td, node chars, node totals, node h2].getD i (node pair)

def edges : List (Fin 8 × Fin 8) := [(0, 1), (1, 2), (1, 3), (1, 4), (4, 1), (4, 5), (5, 4), (5, 6), (6, 5), (5, 7)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_pair_spec, arrow_spec_tr, arrow_spec_dt, arrow_spec_td, arrow_td_spec, arrow_td_chars, arrow_chars_td, arrow_chars_totals, arrow_totals_chars, arrow_chars_h2⟩

noncomputable def seps : List (Sep (AB) 8) := [
  ⟨1, 0, (0, 1), (1, 0)⟩,
  ⟨2, 3, (0, 2), (1, 1)⟩,
  ⟨2, 7, (0, 2), (1, 1)⟩,
  ⟨3, 2, (0, 1), (0, 2)⟩,
  ⟨3, 7, (0, 1), (0, 2)⟩,
  ⟨7, 2, (2, 0), (2, -2)⟩,
  ⟨7, 3, (2, 0), (2, -2)⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_spec_pair, sep_tr_dt, sep_tr_h2, sep_dt_tr, sep_dt_h2, sep_h2_tr, sep_h2_dt⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true],
  [false, true, true, true, true, true, true, true],
  [false, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false],
  [false, true, true, true, true, true, true, true],
  [false, true, true, true, true, true, true, true],
  [false, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 8)) := [
  [0, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 3, 4, 4, 4, 4],
  [2, 2, 2, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3],
  [4, 1, 1, 1, 4, 5, 5, 5],
  [5, 4, 4, 4, 4, 5, 6, 7],
  [6, 5, 5, 5, 5, 5, 6, 5],
  [7, 7, 7, 7, 7, 7, 7, 7]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 2, 3, 4, 4],
  [0, 0, 1, 1, 1, 2, 3, 3],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 2, 0, 1, 2, 2],
  [0, 2, 3, 3, 1, 0, 1, 1],
  [0, 3, 4, 4, 2, 1, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 1, 2],
  [0, 3, 3, 0, 3, 3, 3, 4],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 5, 5, 6, 5, 5, 5, 0]]

def matrix (i j : Fin 8) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 8) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end Spectra


/-! ## 16. Encodings between domains

An encoding is an explicit map e : H → H' together with a proved agreement between a node
of H and a node of H' read through e. Through an encoding, arrows of H' pull back to H
(det_restrict) and non-arrows seen in H push forward to H' (not_det_of_restrict). Nothing
else transfers. -/

namespace Encoding

/-- Letter-for-letter translation between the two copies of gfy's alphabet. -/
def toWire : ShortestRouteBridge.Op → ReadoutHistoryBridge.Op
  | .D => .D | .T => .T | .B => .B | .R => .R

def ofWire : ReadoutHistoryBridge.Op → ShortestRouteBridge.Op
  | .D => .D | .T => .T | .B => .B | .R => .R

theorem ofWire_toWire (o : ShortestRouteBridge.Op) : ofWire (toWire o) = o := by cases o <;> rfl
theorem toWire_ofWire (o : ReadoutHistoryBridge.Op) : toWire (ofWire o) = o := by cases o <;> rfl

/-! E1. Routing words inside wire histories. -/

def routeToWire (w : ShortestRouteBridge.Word) : Wire.Hist := w.map fun s => toWire s.toOp

theorem routeToWire_inj : Function.Injective routeToWire := by
  apply List.map_injective_iff.2
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem route_counts (w : ShortestRouteBridge.Word) :
    Wire.counts (routeToWire w) = ⟨(Route.counts w).1, (Route.counts w).2, 0, 0⟩ := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change ReadoutHistoryBridge.Vec4.add _ (Wire.counts (routeToWire w)) = _
    rw [ih]
    cases s <;> simp [Route.counts, ShortestRouteBridge.nD, ShortestRouteBridge.nT, toWire,
      ShortestRouteBridge.Split.toOp, ReadoutHistoryBridge.Vec4.add, ReadoutHistoryBridge.Vec4.basis] <;> ring

theorem route_gain (w : ShortestRouteBridge.Word) : Wire.splitGain (routeToWire w) = Route.gainN w := by
  change Wire.gainOf (Wire.counts _) = _
  rw [route_counts]
  simp [Wire.gainOf, Route.counts, Route.gainN, ShortestRouteBridge.gain_eq]

theorem route_splits (w : ShortestRouteBridge.Word) : Wire.splits (routeToWire w) = routeToWire w := by
  simp only [Wire.splits, Wire.splitsOf, List.filter_eq_self, routeToWire, List.mem_map]
  rintro _ ⟨s, -, rfl⟩; cases s <;> rfl

/-! E2. The shortest-word restriction. -/

/-- An arrow created by restriction: on all words the leaf count does not determine the
counts; on shortest words it does. -/
theorem restriction_creates_arrow :
    ¬ Det Route.leafN Route.counts ∧ Det ShortestRouteOnly.leafN ShortestRouteOnly.counts :=
  ⟨not_det_of_pair [.T] [.D, .D] rfl (by decide), ShortestRouteOnly.arrow_leafN_counts⟩

/-! E3. D/T words inside D/T/X words. -/

def routeToDTX (w : ShortestRouteBridge.Word) : DTX.XW :=
  w.map fun s => match s with | .D => .D | .T => .T

theorem dtx_exec (w : ShortestRouteBridge.Word) (a : ℕ) :
    ShortestRouteBlockers.exec a (routeToDTX w) = ShortestRouteBridge.run a w := by
  induction w generalizing a with
  | nil => rfl
  | cons s w ih =>
    change ShortestRouteBlockers.exec _ (routeToDTX w) = _
    rw [ih]
    cases s <;> simp [ShortestRouteBlockers.Move.app, ShortestRouteBridge.run, ShortestRouteBridge.gain,
      ShortestRouteBridge.Split.gain] <;> omega

theorem route_dtx_value (w : ShortestRouteBridge.Word) : DTX.value (routeToDTX w) = Route.leafN w :=
  dtx_exec w 1

/-! E4. Addressed histories to bare wire histories. -/

def graphToWire (h : Graph.LH) : Wire.Hist := (Graph.bare h).map toWire

theorem graph_wire_same : Same (graphToWire) Graph.bare := by
  refine ⟨fun x y e => ?_, det_of_comp (List.map toWire) fun _ => rfl⟩
  have := congrArg (List.map ofWire) e
  simpa [graphToWire, Function.comp_def, ofWire_toWire] using this

/-- The allocator of a legal history is read off the count vector of its bare word. -/
theorem graph_alloc_of_counts (h : Graph.LH) :
    (Graph.alloc h : ℤ) = 2 + 2 * (Wire.counts (graphToWire h)).d + 3 * (Wire.counts (graphToWire h)).t := by
  rw [show Graph.alloc h = 2 + ((Graph.bare h).map Graph.cost).sum from Graph.next_exec h.1 _ h.2]
  have key : ∀ w : List ShortestRouteBridge.Op, ((w.map Graph.cost).sum : ℤ) =
      2 * (ReadoutHistoryBridge.countVec (w.map toWire)).d + 3 * (ReadoutHistoryBridge.countVec (w.map toWire)).t := by
    intro w
    induction w with
    | nil => rfl
    | cons o w ih =>
      cases o <;> simp [Graph.cost, toWire, ReadoutHistoryBridge.countVec, ReadoutHistoryBridge.Vec4.add,
        ReadoutHistoryBridge.Vec4.basis] at ih ⊢ <;> linarith
  have := key (Graph.bare h)
  simp only [Wire.counts, graphToWire]; rw [Nat.cast_add, this]; push_cast; ring

/-! E5. Live graph to comparator inputs. -/

def graphToCmp (h : Graph.LH) : Cmp.In :=
  (FanForestKnowsAt.portCount (Graph.st h) 0, FanForestKnowsAt.portCount (Graph.st h) 1)

theorem graph_cmp (h : Graph.LH) :
    Cmp.diff (graphToCmp h) = Graph.diff h ∧ Cmp.sign (graphToCmp h) = Graph.sign h ∧
      Cmp.railA (graphToCmp h) = Graph.verdict h ∧ Cmp.left (graphToCmp h) = Graph.port0 h :=
  ⟨rfl, (Graph.sign_eq h).symm, rfl, rfl⟩

/-! E6. Measurement records to signed lanes and to routing words. -/

def recordsToCmp (r : Records.RS) : Cmp.In := ((Records.lanes r).pos, (Records.lanes r).neg)

theorem records_cmp (r : Records.RS) :
    Cmp.diff (recordsToCmp r) = Records.val r ∧ Cmp.total (recordsToCmp r) = Records.hitsN r := ⟨rfl, rfl⟩

def recordsToRoute (r : Records.RS) : ShortestRouteBridge.Word × ShortestRouteBridge.Word :=
  (List.replicate (Records.lanes r).pos .D, List.replicate (Records.lanes r).neg .D)

theorem records_route (r : Records.RS) :
    (Route.leafN (recordsToRoute r).1 : ℤ) - Route.leafN (recordsToRoute r).2 = Records.val r :=
  ClassicalShadowsBridge.tally_eq_gain 2 r

/-! E7. Trials and the law of records. -/

open ClassicalShadowsBridge in
/-- Summed over the six seeds, the per-record estimates give six times the state's ±1
component (2 * est a s = 6 * ±1). -/
theorem trials_sum (s : Rec) (a : Axis) :
    ∑ c : Axis × Bool, est a (Trials.record (s, c)) = 2 * est a s := by
  revert s a; decide

open ClassicalShadowsBridge in
theorem law_determines_state : Det (fun r : Rec => prob (eig r)) (id : Rec → Rec) :=
  (det_iff_seenBy _ _).2 law_knows_state

/-! E8. Wire histories through the randomized view channel. -/

open ClassicalShadowsBridge in
theorem views_channel : Same (viewChan gfyViews) Wire.views := by
  have key : ∀ u v : Wire.Hist, viewChan gfyViews u = viewChan gfyViews v ↔ ∀ a, gfyViews a u = gfyViews a v := by
    intro u v
    refine ⟨fun h a => ?_, fun h => funext fun r => by simp only [viewChan, h]⟩
    by_contra hne
    have := congrFun h (a, gfyViews a u)
    simp [viewChan, Ne.symm hne] at this
  refine ⟨fun u v h => ?_, fun u v h => (key u v).2 fun a => ?_⟩
  · have := (key u v).1 h
    simp only [Wire.views, Wire.viewsOf, this]
  · simp only [Wire.views, Wire.viewsOf, Prod.mk.injEq] at h
    fin_cases a
    exacts [h.1, h.2.1, h.2.2]

/-! E9. Parses inside wire histories. -/

theorem parse_wire (e : Parse.VE) :
    Wire.trajectory (Parse.word e) = Parse.trajectory e ∧ Wire.len (Parse.word e) = Parse.len e := ⟨rfl, rfl⟩

/-! E10. Donor plans and routing. -/

theorem donor_short (p : AssumedProduct.Plan) :
    Donor.short p = ShortestRouteBridge.dist 1 (Donor.size p) := by
  unfold Donor.short Donor.size
  rw [ShortestRouteBridge.dist_eq (a := 1) p.size_pos]; rfl

/-! E11. Routing counts and gln's character. -/

theorem route_character (w : ShortestRouteBridge.Word) :
    (Route.routes w : ℤ) = FontaineMazurTheory.Local.Parameters.Symmetric.character 1 (-1) (Route.gainN w) :=
  FrontierBIncrement.card_words _

open AutomorphicGLn.Statement (Place powerSums) in
/-- gln's complete homogeneous polynomial at a place, evaluated on the spectrum, is the
character sequence. -/
theorem spectra_complete {k : Type} [Field k] (v : Place k) (p : Spectra.AB) (m : ℕ) :
    MvPolynomial.aeval (powerSums fun _ => Spectra.spec p) (AutomorphicGLn.Family.Orthogonal.complete v m) =
      Spectra.chars p m :=
  FrontierBIncrement.complete_eq_character v p.1 p.2 m

/-! E12. Signed lanes as gln sign characters. -/

theorem lanes_chars (x : Cmp.In) :
    (AssumedProduct.laneChars x).card = Cmp.total x ∧
      SymmetricPowerDeduction.detSign ((AssumedProduct.laneChars x).map (·, 0)) = Cmp.right x :=
  ⟨by simp [AssumedProduct.laneChars, Cmp.total], AssumedProduct.detSign_laneChars x⟩

/-! E13. Every arrow, on a finite family, through gln's KnowsAt. -/

theorem arrow_knowsAt {H S O P : Type} [Fintype S] {A : H → O} {B : H → P} (e : S → H) (h : Det A B) :
    FanForestKnowsAt.SeenBy (A ∘ e) (B ∘ e) := (det_iff_seenBy _ _).1 (det_restrict e h)

theorem wire_knowsAt :
    FanForestKnowsAt.SeenBy (Wire.counts ∘ ClassicalShadowsBridge.gfyHist)
      (Wire.owner ∘ ClassicalShadowsBridge.gfyHist) := arrow_knowsAt _ Wire.arrow_counts_owner

open ClassicalShadowsBridge in
theorem trials_sum_determines_state :
    Det (fun s : Rec => fun a : Axis => ∑ c : Axis × Bool, est a (Trials.record (s, c))) (id : Rec → Rec) := by
  intro s t h
  simp only [trials_sum] at h
  revert h; revert s t; decide

end Encoding

end DeterminationMap
