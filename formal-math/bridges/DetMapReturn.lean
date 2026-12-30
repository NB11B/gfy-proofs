import DetMapProbe

/-!
# Return (R) in the determination map

Gives R the treatment DetMapCoupling and DetMapProbe gave B: survey its meanings, define the
competing ones, compare the map cell by cell, probe what R contributes beyond the letter counts,
and prove rewrite rules that preserve the chain.

## Survey of R (sources)
* Paper rev. 04, abstract (shadow.txt lines 27-28): "R closes a recorded fan only when its own
  children are terminal and no other owner still holds them."
* Paper §01 (lines 76-77): R "Close the actual terminal fan and release its owned bonds if the
  guard holds." Lines 80-85: guard ∀b, ωb = v ∨ Sb ∩ Cv = ∅; "The action deletes the child cohort
  and the owner's bonds, restoring the source as a leaf."
* Paper §02 (line 130): "Return the recorded fans in reverse construction order."
* Paper §03 (lines 181-186): the root return is refused while its children are not terminal; R(v)
  carries the full stored cohort.
* Paper §04 (lines 222-234): a refused return is "Refused with no change"; "R reads both the
  receipt and the remaining dependencies."
* Paper §05 (line 290): "R acts on the receipts, not on the ratio."
* Paper §08 (lines 416-433): in the wire grammar R is also a syntax marker (RN N fractions,
  RR escape); line 425: BR names a quotient recipe, not a live B-then-R instruction.
* Paper §10 (lines 521-523): in a nested chain only the innermost fan is terminal; removing it
  makes the next one terminal.
* Paper §A.5 (lines 843-852): a bare word omits addresses; DRDRRRR has 54 addressed runs.
* gfy-proofs README.md line 20: R "Close a recorded fan and release its bonds (only if terminal
  and unheld)".
* gfy-proofs ShadowsSpace001Coupling.lean lines 21-22, 40: R is a letter whose basis vector is
  (0,0,0,1); the trajectory only counts it. Same in dtbr_real_gap_v2/coupling_bridge_all_depths.lean
  lines 61-62, 82 and dtbr_real_gap_v3/ShadowsSpace001Unified.lean lines 145-146, 164.
* gfy-proofs ShadowsSpace001Thirds.lean lines 17, 24: "Return" used for reaching an exact value.
* Our FanForestKnowsAt.lean lines 203-207, 266-275: addressed guarded Return, refused = none.
* Our DetMapGeneral.lean lines 244-253: R closes the innermost live fan unless held; refused R
  changes nothing. DetMapCoupling.lean lines 67-75: R pops the innermost live fan of any kind.

So on the chain reading the sources agree: R closes the innermost (most recent) terminal fan,
is refused on a held fan or with no live fan, and a refused R changes nothing. The alternatives
below are counterfactuals chosen by Grok Bot to test the questions, not readings found in a source.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DetMapReturn

open ReadoutHistoryBridge
open DeterminationMap (Det Same IsJoin both det_of_comp det_refl det_trans not_det_of_pair
  det_both_iff det_restrict Node node Sep cell check_sound)
open DetMapGeneral (Fan)

/-! ## 1. Semantics of R -/

/-- Which live fan an R addresses. inner: the innermost (most recent) fan, the paper's reading
on a chain (§10). outer: the outermost (oldest) fan. Grok Bot's counterfactual. -/
inductive Target where
  | inner | outer
  deriving DecidableEq, Repr

/-- What an R does to a held innermost fan. refuse: nothing (paper §04). release: the hold is
lifted and the fan stays. Grok Bot's counterfactual. -/
inductive HeldR where
  | refuse | release
  deriving DecidableEq, Repr

/-- What a refused R does to the readout. noop: nothing (paper §04). invalid: the word has no
readout. Grok Bot's counterfactual for the readout. -/
inductive Refusal where
  | noop | invalid
  deriving DecidableEq, Repr

/-- A semantics of R on the chain. -/
structure Sem where
  target : Target
  heldR : HeldR
  refusal : Refusal
  deriving DecidableEq, Repr

/-- The paper's chain reading, as in DetMapGeneral. -/
def paper : Sem := ⟨.inner, .refuse, .noop⟩
/-- Oldest-first Return. -/
def oldest : Sem := ⟨.outer, .refuse, .noop⟩
/-- R on a held fan lifts the hold. -/
def releasing : Sem := ⟨.inner, .release, .noop⟩
/-- A refused R makes the word invalid. -/
def strict : Sem := ⟨.inner, .refuse, .invalid⟩

/-- One move. none means refused. -/
def stepS? (s : Sem) (st : List Fan) : Op → Option (List Fan)
  | .D => some (⟨false, false⟩ :: st)
  | .T => some (⟨true, false⟩ :: st)
  | .B => match st with
    | [] => some []
    | f :: r => some (⟨f.tern, true⟩ :: r)
  | .R => match s.target with
    | .inner => match st with
      | ⟨_, false⟩ :: r => some r
      | ⟨t, true⟩ :: r => match s.heldR with
        | .refuse => none
        | .release => some (⟨t, false⟩ :: r)
      | [] => none
    | .outer => match st.getLast? with
      | some ⟨_, false⟩ => if st.length = 1 then some [] else none
      | _ => none

/-- A refused move changes nothing. -/
def stepS (s : Sem) (st : List Fan) (o : Op) : List Fan := (stepS? s st o).getD st

def runFromS (s : Sem) (st : List Fan) (w : List Op) : List Fan := w.foldl (stepS s) st

def runS (s : Sem) (w : List Op) : List Fan := runFromS s [] w

/-- Whether no move of the word is refused. -/
def legalFromS (s : Sem) : List Fan → List Op → Bool
  | _, [] => true
  | st, o :: w => match stepS? s st o with
    | some st' => legalFromS s st' w
    | none => false

def legalS (s : Sem) (w : List Op) : Bool := legalFromS s [] w

/-- The live chain from the root down; true is a ternary fan. -/
def chainS (s : Sem) (w : List Op) : List Bool := (runS s w).reverse.map Fan.tern

/-- The chain readout under a refusal policy: none marks an invalid word. -/
def chainSem (s : Sem) (w : List Op) : Option (List Bool) :=
  match s.refusal with
  | .noop => some (chainS s w)
  | .invalid => if legalS s w then some (chainS s w) else none

def centroidSem (s : Sem) (w : List Op) : Option Weight3 :=
  (chainSem s w).map DetMapGeneral.centroidOfChain

def ownerSem (s : Sem) (w : List Op) : Option TernaryOwner :=
  (chainSem s w).map DetMapGeneral.ownerOfChain

def ratioSem (s : Sem) (w : List Op) : Option Bool :=
  (centroidSem s w).map DeterminationMap.Wire.ratioOf

def viewsSem (s : Sem) (w : List Op) : Option (Bool × Bool × Bool) :=
  match chainSem s w with
  | none => none
  | some ch => some (DeterminationMap.Wire.ratioOf (DetMapGeneral.centroidOfChain ch),
      (DetMapGeneral.ownerOfChain ch ≠ .none), ClassicalShadowsBridge.gfyViews 2 w)

/-- R ignored: the chain is the D and T letters in order. This is the reading on which R moves
no mass. Grok Bot's counterfactual; gfy's trajectory counts R but never executes it. -/
def chainIgn (w : List Op) : List Bool := w.filterMap fun o =>
  match o with
  | .D => some false
  | .T => some true
  | _ => none

def centroidIgn (w : List Op) : Weight3 := DetMapGeneral.centroidOfChain (chainIgn w)
def ownerIgn (w : List Op) : TernaryOwner := DetMapGeneral.ownerOfChain (chainIgn w)
def ratioIgn (w : List Op) : Bool := DeterminationMap.Wire.ratioOf (centroidIgn w)
def viewsIgn (w : List Op) : Bool × Bool × Bool :=
  (ratioIgn w, decide (ownerIgn w ≠ .none), ClassicalShadowsBridge.gfyViews 2 w)

/-! ### Agreement with DetMapGeneral -/

theorem stepS_paper (st : List Fan) (o : Op) : stepS? paper st o = DetMapGeneral.step? st o := by
  cases o <;> try rfl
  cases st with
  | nil => rfl
  | cons f r => obtain ⟨t, h⟩ := f; cases h <;> rfl

theorem step_paper (st : List Fan) (o : Op) : stepS paper st o = DetMapGeneral.step st o := by
  simp [stepS, DetMapGeneral.step, stepS_paper]

theorem runS_paper (w : List Op) : runS paper w = DetMapGeneral.run w := by
  simp only [runS, runFromS, DetMapGeneral.run]
  have : stepS paper = DetMapGeneral.step := by
    funext st o; exact step_paper st o
  rw [this]

theorem chainS_paper (w : List Op) : chainS paper w = DetMapGeneral.chainOf w := by
  simp [chainS, DetMapGeneral.chainOf, runS_paper]

theorem legalFromS_paper (st : List Fan) (w : List Op) :
    legalFromS paper st w = DetMapGeneral.legalFrom st w := by
  induction w generalizing st with
  | nil => rfl
  | cons o w ih =>
    simp only [legalFromS, DetMapGeneral.legalFrom, stepS_paper]
    cases h : DetMapGeneral.step? st o <;> simp [ih]

theorem legalS_paper (w : List Op) : legalS paper w = DetMapGeneral.legal w :=
  legalFromS_paper [] w

theorem chainSem_paper (w : List Op) : chainSem paper w = some (DetMapGeneral.chainOf w) := by
  rw [chainSem]
  exact congrArg some (chainS_paper w)

theorem centroidSem_paper (w : List Op) : centroidSem paper w = some (DetMapGeneral.centroidG w) := by
  simp [centroidSem, chainSem_paper, DetMapGeneral.centroidG]

theorem ownerSem_paper (w : List Op) : ownerSem paper w = some (DetMapGeneral.ownerG w) := by
  simp [ownerSem, chainSem_paper, DetMapGeneral.ownerG]

/-! ### Where the meanings differ -/

/-- Oldest-first differs from the paper on [D, D, R] and [D, T, R]. -/
theorem oldest_differs :
    chainS oldest [.D, .D, .R] = [false, false] ∧ chainS paper [.D, .D, .R] = [false] ∧
    ownerSem oldest [.D, .T, .R] = some (.exactThirds 2 1 0) ∧
    ownerSem paper [.D, .T, .R] = some .none := by
  decide +kernel

/-- Releasing differs from the paper on [T, B, R, R]. -/
theorem releasing_differs :
    chainS releasing [.T, .B, .R, .R] = [] ∧ chainS paper [.T, .B, .R, .R] = [true] ∧
    legalS releasing [.T, .B, .R] = true ∧ legalS paper [.T, .B, .R] = false := by
  decide +kernel

/-- Ignoring R differs from the paper on [T, R]. -/
theorem ignore_differs : chainIgn [.T, .R] = [true] ∧ chainS paper [.T, .R] = [] := by
  decide +kernel

/-- Without B, releasing agrees with the paper. -/
theorem stepS_releasing_noB (st : List Fan) (o : Op) (ho : o ≠ .B)
    (hst : ∀ f ∈ st, f.held = false) :
    stepS releasing st o = stepS paper st o ∧ ∀ f ∈ stepS releasing st o, f.held = false := by
  cases o with
  | B => exact absurd rfl ho
  | D =>
    refine ⟨rfl, ?_⟩
    intro f hf
    simp only [stepS, stepS?, releasing, Option.getD_some, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rfl
    · exact hst f hf
  | T =>
    refine ⟨rfl, ?_⟩
    intro f hf
    simp only [stepS, stepS?, releasing, Option.getD_some, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rfl
    · exact hst f hf
  | R =>
    cases st with
    | nil => exact ⟨rfl, by simp [stepS, stepS?, releasing]⟩
    | cons g r =>
      have hg : g.held = false := hst g (by simp)
      obtain ⟨t, h⟩ := g
      simp only at hg
      subst hg
      refine ⟨rfl, ?_⟩
      intro f hf
      apply hst f
      simp only [stepS, stepS?, releasing, Option.getD_some] at hf
      exact List.mem_cons_of_mem _ hf

theorem runFromS_releasing_noB (w : List Op) (hw : .B ∉ w) (st : List Fan)
    (hst : ∀ f ∈ st, f.held = false) :
    runFromS releasing st w = runFromS paper st w := by
  induction w generalizing st with
  | nil => rfl
  | cons o w ih =>
    have ho : o ≠ .B := fun h => hw (by simp [h])
    have hw' : .B ∉ w := fun h => hw (by simp [h])
    obtain ⟨he, hh⟩ := stepS_releasing_noB st o ho hst
    simp only [runFromS, List.foldl_cons] at ih ⊢
    rw [ih hw' _ hh, he]

theorem chainS_releasing_noB (w : List Op) (hw : .B ∉ w) : chainS releasing w = chainS paper w := by
  simp [chainS, runS, runFromS_releasing_noB w hw [] (by simp)]

/-- Oldest-first never closes a fan that has a fan inside it: with two or more live fans an R is
refused. So on a chain the paper's terminality rule (§03, §10) leaves oldest-first only the
depth-one case. -/
theorem oldest_R_refused_of_deep (st : List Fan) (h : 2 ≤ st.length) :
    stepS? oldest st .R = none := by
  simp only [stepS?, oldest]
  cases hl : st.getLast? with
  | none => rfl
  | some f =>
    obtain ⟨t, b⟩ := f
    cases b
    · simp only
      have : st.length ≠ 1 := by omega
      simp [this]
    · rfl

/-- Innermost is terminal on a chain, and it is the only terminal fan when the chain is deep. -/
theorem inner_R_enabled_iff (st : List Fan) :
    (stepS? paper st .R).isSome = true ↔ ∃ t r, st = ⟨t, false⟩ :: r := by
  cases st with
  | nil => simp [stepS?, paper]
  | cons f r => obtain ⟨t, h⟩ := f; cases h <;> simp [stepS?, paper]



/-! ## 2. Rewrite rules for R (paper semantics) -/

/-- The paper state: the stack of live fans with their holds, innermost first. -/
def stateP (w : List Op) : List Fan := DetMapGeneral.run w

theorem stateP_append (w v : List Op) :
    stateP (w ++ v) = v.foldl DetMapGeneral.step (stateP w) := by
  simp [stateP, DetMapGeneral.run, List.foldl_append]

theorem chainOf_stateP (w : List Op) : DetMapGeneral.chainOf w = (stateP w).reverse.map Fan.tern := rfl

/-- Two words with the same state have the same chain, centroid and owner. -/
theorem same_state_same_readouts {u v : List Op} (h : stateP u = stateP v) :
    DetMapGeneral.chainOf u = DetMapGeneral.chainOf v ∧
    DetMapGeneral.centroidG u = DetMapGeneral.centroidG v ∧
    DetMapGeneral.ownerG u = DetMapGeneral.ownerG v := by
  have hc : DetMapGeneral.chainOf u = DetMapGeneral.chainOf v := by
    rw [chainOf_stateP, chainOf_stateP, h]
  exact ⟨hc, by simp [DetMapGeneral.centroidG, hc], by simp [DetMapGeneral.ownerG, hc]⟩

/-- A refused R changes nothing (§04). -/
theorem refused_R_noop (st : List Fan) (h : DetMapGeneral.step? st .R = none) :
    DetMapGeneral.step st .R = st := by
  simp [DetMapGeneral.step, h]

/-- R is refused exactly when there is no live fan or the innermost fan is held. -/
theorem R_refused_iff (st : List Fan) :
    DetMapGeneral.step? st .R = none ↔ st = [] ∨ ∃ t r, st = ⟨t, true⟩ :: r := by
  cases st with
  | nil => simp [DetMapGeneral.step?]
  | cons f r => obtain ⟨t, h⟩ := f; cases h <;> simp [DetMapGeneral.step?]

/-- Rule 1. A refused R can be deleted anywhere, in any context. -/
theorem delete_refused_R (x y : List Op) (h : DetMapGeneral.step? (stateP x) .R = none) :
    stateP (x ++ .R :: y) = stateP (x ++ y) := by
  rw [stateP_append, stateP_append]
  simp only [List.foldl_cons]
  rw [refused_R_noop _ h]

/-- Rule 2. An R with no live fan before it can be deleted. -/
theorem delete_R_no_fan (x y : List Op) (h : stateP x = []) :
    stateP (x ++ .R :: y) = stateP (x ++ y) :=
  delete_refused_R x y (by rw [h]; rfl)

/-- Rule 3. An R whose innermost fan is held can be deleted. -/
theorem delete_R_held (x y : List Op) (t : Bool) (r : List Fan)
    (h : stateP x = ⟨t, true⟩ :: r) :
    stateP (x ++ .R :: y) = stateP (x ++ y) :=
  delete_refused_R x y (by rw [h]; rfl)

/-- Rule 4. A leading R can be deleted. -/
theorem delete_leading_R (y : List Op) : stateP (.R :: y) = stateP y :=
  delete_R_no_fan [] y rfl

/-- Rule 5. A split immediately followed by R cancels, anywhere. -/
theorem cancel_split_R (x y : List Op) (o : Op) (h : o = .D ∨ o = .T) :
    stateP (x ++ o :: .R :: y) = stateP (x ++ y) := by
  rw [stateP_append, stateP_append]
  rcases h with rfl | rfl <;> simp [List.foldl_cons, DetMapGeneral.step, DetMapGeneral.step?]

/-- Rule 6. R right after B is refused, anywhere: B R may be replaced by B. -/
theorem delete_R_after_B (x y : List Op) : stateP (x ++ .B :: .R :: y) = stateP (x ++ .B :: y) := by
  rw [stateP_append, stateP_append]
  cases hs : stateP x with
  | nil => simp [List.foldl_cons, DetMapGeneral.step, DetMapGeneral.step?]
  | cons f r =>
    obtain ⟨t, h⟩ := f
    simp [List.foldl_cons, DetMapGeneral.step, DetMapGeneral.step?]

/-- Rule 7. R R may be replaced by R when the first R is refused. -/
theorem delete_R_before_R (x y : List Op) (h : DetMapGeneral.step? (stateP x) .R = none) :
    stateP (x ++ .R :: .R :: y) = stateP (x ++ .R :: y) :=
  delete_refused_R x (.R :: y) h

/-- Rule 8. R and B swap when the R is refused. -/
theorem swap_R_B_of_refused (x y : List Op) (h : DetMapGeneral.step? (stateP x) .R = none) :
    stateP (x ++ .R :: .B :: y) = stateP (x ++ .B :: .R :: y) := by
  simp only [stateP_append]
  simp only [List.foldl_cons]
  rw [refused_R_noop _ h]
  cases hs : stateP x with
  | nil => simp [DetMapGeneral.step, DetMapGeneral.step?]
  | cons f r =>
    obtain ⟨t, b⟩ := f
    have hb : b = true := by
      rw [hs] at h
      cases b
      · simp [DetMapGeneral.step?] at h
      · rfl
    subst hb
    simp [DetMapGeneral.step, DetMapGeneral.step?]

/-- R and D do not commute: [R, D] and [D, R] have different states. -/
theorem R_D_not_commute : stateP [.R, .D] ≠ stateP [.D, .R] := by decide +kernel

/-- R and T do not commute. -/
theorem R_T_not_commute : stateP [.R, .T] ≠ stateP [.T, .R] := by decide +kernel

/-- R and B do not swap when the R succeeds: [D, R, B] and [D, B, R]. -/
theorem R_B_not_commute : stateP [.D, .R, .B] ≠ stateP [.D, .B, .R] := by decide +kernel

/-- Under oldest-first, a split followed by R does not cancel: [D, D, R] is not [D]. -/
theorem oldest_split_R_not_cancel : chainS oldest [.D, .D, .R] ≠ chainS oldest [.D] := by
  decide +kernel


/-! ## 3. Probes that read R -/

/-- Number of R letters. -/
def numR (w : List Op) : ℕ := w.count .R

/-- Positions of the R letters. -/
def rPositionsFrom : List Op → ℕ → List ℕ
  | [], _ => []
  | o :: r, i => if o = .R then i :: rPositionsFrom r (i + 1) else rPositionsFrom r (i + 1)

def rPositions (w : List Op) : List ℕ := rPositionsFrom w 0

/-- The word with its R letters removed (the R-free projection). -/
def dropR (w : List Op) : List Op := w.filter fun o => decide (o ≠ .R)

/-- What happened at one R. -/
inductive REvent where
  | closedD | closedT | refusedEmpty | refusedHeld | refusedNotTerminal
  deriving DecidableEq, Repr

/-- The R events of a word under a semantics, in order. -/
def traceFrom (s : Sem) : List Fan → List Op → List REvent
  | _, [] => []
  | st, o :: w =>
    match o with
    | .R =>
      let ev := match stepS? s st .R with
        | some _ =>
          let top := match s.target with
            | .inner => st.head?
            | .outer => st.getLast?
          match top with
          | some f => if f.tern then REvent.closedT else REvent.closedD
          | none => REvent.refusedEmpty
        | none =>
          if st = [] then REvent.refusedEmpty
          else if s.target = .outer ∧ 2 ≤ st.length then REvent.refusedNotTerminal
          else REvent.refusedHeld
      ev :: traceFrom s (stepS s st o) w
    | _ => traceFrom s (stepS s st o) w

def trace (s : Sem) (w : List Op) : List REvent := traceFrom s [] w

/-- The letter closed by each successful R, in order. -/
def closedKinds (s : Sem) (w : List Op) : List Bool :=
  (trace s w).filterMap fun e => match e with
    | .closedD => some false
    | .closedT => some true
    | _ => none

/-- Number of T fans closed by successful R moves. -/
def closedT (s : Sem) (w : List Op) : ℕ := (closedKinds s w).count true

/-- Number of D fans closed by successful R moves. -/
def closedD (s : Sem) (w : List Op) : ℕ := (closedKinds s w).count false

/-- Status of each R: whether it succeeded. -/
def rStatus (s : Sem) (w : List Op) : List Bool :=
  (trace s w).map fun e => match e with
    | .closedD | .closedT => true
    | _ => false

/-- Number of live fans just before each R. -/
def depthAtRFrom : List Fan → List Op → List ℕ
  | _, [] => []
  | st, o :: w =>
    match o with
    | .R => st.length :: depthAtRFrom (DetMapGeneral.step st o) w
    | _ => depthAtRFrom (DetMapGeneral.step st o) w

def depthAtR (w : List Op) : List ℕ := depthAtRFrom [] w

/-- The live chain written as letters: the word reduced by deleting refused R's and cancelling
each successful R with the split it closes. Equal to the chain (proved below). -/
def heldReduce (w : List Op) : List Bool := DetMapGeneral.chainOf w


/-! ### Counting closed fans (paper semantics) -/

/-- Live T fans in a stack. -/
def liveT (st : List Fan) : ℕ := st.countP Fan.tern

/-- Live D fans in a stack. -/
def liveD (st : List Fan) : ℕ := st.countP fun f => !f.tern

theorem liveT_cons (f : Fan) (st : List Fan) :
    liveT (f :: st) = liveT st + (if f.tern then 1 else 0) := by
  simp [liveT, List.countP_cons]

theorem liveD_cons (f : Fan) (st : List Fan) :
    liveD (f :: st) = liveD st + (if f.tern then 0 else 1) := by
  cases f with
  | mk t h => cases t <;> simp [liveD, List.countP_cons]

theorem count_cons_eq (o : Op) (w : List Op) (a : Op) :
    (o :: w).count a = w.count a + if o = a then 1 else 0 := by
  rw [List.count_cons]
  by_cases h : o = a
  · subst h; cases o <;> rfl
  · have hb : (o == a) = false := by cases o <;> cases a <;> first | rfl | exact absurd rfl h
    simp [h, hb]

/-- T fans closed by successful R moves, from a given stack, paper semantics. -/
def closedTFrom : List Fan → List Op → ℕ
  | _, [] => 0
  | st, o :: w =>
    (match o, st with
      | .R, ⟨true, false⟩ :: _ => 1
      | _, _ => 0) + closedTFrom (DetMapGeneral.step st o) w

/-- D fans closed by successful R moves, from a given stack, paper semantics. -/
def closedDFrom : List Fan → List Op → ℕ
  | _, [] => 0
  | st, o :: w =>
    (match o, st with
      | .R, ⟨false, false⟩ :: _ => 1
      | _, _ => 0) + closedDFrom (DetMapGeneral.step st o) w

/-- Number of T fans closed by successful R moves. -/
def nClosedT (w : List Op) : ℕ := closedTFrom [] w

/-- Number of D fans closed by successful R moves. -/
def nClosedD (w : List Op) : ℕ := closedDFrom [] w

theorem paper_step_B_live (st : List Fan) :
    liveT (DetMapGeneral.step st .B) = liveT st ∧ liveD (DetMapGeneral.step st .B) = liveD st := by
  cases st with
  | nil => exact ⟨rfl, rfl⟩
  | cons f r => obtain ⟨t, h⟩ := f; exact ⟨rfl, rfl⟩

/-- Balance: live fans of each kind plus fans of that kind closed by R equals the letters of that
kind plus the fans live at the start. -/
theorem balance (w : List Op) (st : List Fan) :
    liveT (w.foldl DetMapGeneral.step st) + closedTFrom st w = liveT st + w.count .T ∧
    liveD (w.foldl DetMapGeneral.step st) + closedDFrom st w = liveD st + w.count .D := by
  induction w generalizing st with
  | nil => simp [closedTFrom, closedDFrom]
  | cons o w ih =>
    simp only [List.foldl_cons, count_cons_eq]
    cases o with
    | D =>
      obtain ⟨h1, h2⟩ := ih (DetMapGeneral.step st .D)
      have e : DetMapGeneral.step st .D = ⟨false, false⟩ :: st := rfl
      simp only [closedTFrom, closedDFrom, e] at *
      simp only [liveT_cons, liveD_cons] at *
      simp at *
      omega
    | T =>
      obtain ⟨h1, h2⟩ := ih (DetMapGeneral.step st .T)
      have e : DetMapGeneral.step st .T = ⟨true, false⟩ :: st := rfl
      simp only [closedTFrom, closedDFrom, e] at *
      simp only [liveT_cons, liveD_cons] at *
      simp at *
      omega
    | B =>
      obtain ⟨h1, h2⟩ := ih (DetMapGeneral.step st .B)
      obtain ⟨b1, b2⟩ := paper_step_B_live st
      simp only [closedTFrom, closedDFrom] at *
      simp at *
      omega
    | R =>
      cases st with
      | nil =>
        obtain ⟨h1, h2⟩ := ih []
        have e : DetMapGeneral.step [] .R = [] := rfl
        simp only [closedTFrom, closedDFrom, e] at *
        simp at *
        omega
      | cons f r =>
        obtain ⟨t, h⟩ := f
        cases h with
        | true =>
          obtain ⟨h1, h2⟩ := ih (⟨t, true⟩ :: r)
          have e : DetMapGeneral.step (⟨t, true⟩ :: r) .R = ⟨t, true⟩ :: r := rfl
          simp only [closedTFrom, closedDFrom, e] at *
          simp at *
          omega
        | false =>
          obtain ⟨h1, h2⟩ := ih r
          have e : DetMapGeneral.step (⟨t, false⟩ :: r) .R = r := rfl
          cases t
          · simp only [closedTFrom, closedDFrom, e] at *
            simp only [liveT_cons, liveD_cons] at *
            simp at *
            omega
          · simp only [closedTFrom, closedDFrom, e] at *
            simp only [liveT_cons, liveD_cons] at *
            simp at *
            omega

theorem count_map_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.map p).count true = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem count_map_not_countP (l : List Fan) :
    (l.map Fan.tern).count false = l.countP (fun f => !f.tern) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : a.tern <;> simp [h, ih]

theorem liveT_chain (st : List Fan) : (st.reverse.map Fan.tern).count true = liveT st := by
  rw [List.map_reverse, List.count_reverse, count_map_countP]; rfl

theorem liveD_chain (st : List Fan) : (st.reverse.map Fan.tern).count false = liveD st := by
  rw [List.map_reverse, List.count_reverse, count_map_not_countP]; rfl

/-- Live T fans = T letters − T fans closed by R. -/
theorem liveT_eq (w : List Op) :
    (DetMapGeneral.chainOf w).count true + nClosedT w = w.count .T := by
  have := (balance w []).1
  simp only [liveT, List.countP_nil, Nat.zero_add] at this
  rw [← this]
  congr 1
  exact liveT_chain _

/-- Live D fans = D letters − D fans closed by R. -/
theorem liveD_eq (w : List Op) :
    (DetMapGeneral.chainOf w).count false + nClosedD w = w.count .D := by
  have := (balance w []).2
  simp only [liveD, List.countP_nil, Nat.zero_add] at this
  rw [← this]
  congr 1
  exact liveD_chain _

/-- The owner is exact thirds exactly when some live T remains. -/
theorem ownerG_ne_none_iff (w : List Op) : DetMapGeneral.ownerG w ≠ .none ↔ 0 < (DetMapGeneral.chainOf w).count true := by
  rw [ne_eq, DetMapGeneral.ownerG_eq_none_iff, not_not]
  exact List.count_pos_iff.symm

/-- counts together with the number of T fans closed by R determine the owner. -/
theorem counts_closedT_det_owner :
    Det (both DeterminationMap.Wire.counts nClosedT) DetMapGeneral.ownerG := by
  intro x y h
  simp only [both, Prod.mk.injEq] at h
  obtain ⟨hc, ht⟩ := h
  have hx := liveT_eq x
  have hy := liveT_eq y
  have hT : x.count .T = y.count .T := by
    have := congrArg Vec4.t hc
    rw [DeterminationMap.Wire.counts, DetMapProbe.countVec_t, DetMapProbe.countVec_t] at this; exact_mod_cast this
  have : (DetMapGeneral.chainOf x).count true = (DetMapGeneral.chainOf y).count true := by omega
  by_cases hx0 : DetMapGeneral.ownerG x = .none
  · have hx' : (DetMapGeneral.chainOf x).count true = 0 := by
      by_contra hne
      exact (ownerG_ne_none_iff x).2 (Nat.pos_of_ne_zero hne) hx0
    have hy0 : DetMapGeneral.ownerG y = .none := by
      rw [DetMapGeneral.ownerG_eq_none_iff]
      have : (DetMapGeneral.chainOf y).count true = 0 := by omega
      simpa [List.count_eq_zero] using this
    rw [hx0, hy0]
  · have hy0 : DetMapGeneral.ownerG y ≠ .none := by
      intro hy0
      apply hx0
      have hy' : (DetMapGeneral.chainOf y).count true = 0 := by
        by_contra hne
        exact (ownerG_ne_none_iff y).2 (Nat.pos_of_ne_zero hne) hy0
      rw [DetMapGeneral.ownerG_eq_none_iff]
      have : (DetMapGeneral.chainOf x).count true = 0 := by omega
      simpa [List.count_eq_zero] using this
    have ex : DetMapGeneral.ownerG x = .exactThirds 2 1 0 := by
      have := DetMapGeneral.ownerG_eq_none_iff x
      simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq] at hx0 ⊢
      split_ifs at hx0 ⊢ <;> simp_all
    have ey : DetMapGeneral.ownerG y = .exactThirds 2 1 0 := by
      simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq] at hy0 ⊢
      split_ifs at hy0 ⊢ <;> simp_all
    rw [ex, ey]



/-! ### Agreement of the closed-fan counts with the event trace -/

theorem stepS_paper' (st : List Fan) (o : Op) : stepS paper st o = DetMapGeneral.step st o :=
  step_paper st o

def kindsOf (l : List REvent) : List Bool :=
  l.filterMap fun e => match e with
    | .closedT => some true
    | .closedD => some false
    | _ => none

theorem closedKinds_eq (s : Sem) (w : List Op) : closedKinds s w = kindsOf (trace s w) := by
  simp [closedKinds, kindsOf]
  congr 1
  funext e
  cases e <;> rfl

theorem closedTFrom_trace (w : List Op) (st : List Fan) :
    (kindsOf (traceFrom paper st w)).count true = closedTFrom st w := by
  induction w generalizing st with
  | nil => rfl
  | cons o w ih =>
    cases o with
    | R =>
      cases st with
      | nil =>
        have e : traceFrom paper [] (.R :: w) = .refusedEmpty :: traceFrom paper [] w := by
          simp [traceFrom, stepS?, stepS, paper]
        rw [e]
        simp only [kindsOf, List.filterMap_cons, closedTFrom]
        simpa [kindsOf, DetMapGeneral.step, DetMapGeneral.step?] using ih []
      | cons f r =>
        obtain ⟨t, h⟩ := f
        cases h with
        | true =>
          have e : traceFrom paper (⟨t, true⟩ :: r) (.R :: w) =
              .refusedHeld :: traceFrom paper (⟨t, true⟩ :: r) w := by
            simp [traceFrom, stepS?, stepS, paper]
          rw [e]
          simp only [kindsOf, List.filterMap_cons, closedTFrom]
          simpa [kindsOf, DetMapGeneral.step, DetMapGeneral.step?] using ih _
        | false =>
          have e : traceFrom paper (⟨t, false⟩ :: r) (.R :: w) =
              (if t then REvent.closedT else REvent.closedD) :: traceFrom paper r w := by
            cases t <;> simp [traceFrom, stepS?, stepS, paper]
          rw [e]
          have hs : DetMapGeneral.step (⟨t, false⟩ :: r) .R = r := rfl
          cases t
          · simp only [Bool.false_eq_true, ite_false, kindsOf, List.filterMap_cons, closedTFrom, hs]
            simpa [kindsOf] using ih r
          · simp only [ite_true, kindsOf, List.filterMap_cons, closedTFrom, hs]
            have := ih r
            simp only [kindsOf] at this
            simp [List.count_cons]
            omega
    | D =>
      simp only [traceFrom, closedTFrom, stepS_paper']
      simpa using ih _
    | T =>
      simp only [traceFrom, closedTFrom, stepS_paper']
      simpa using ih _
    | B =>
      simp only [traceFrom, closedTFrom, stepS_paper']
      simpa using ih _

theorem closedT_paper_eq (w : List Op) : closedT paper w = nClosedT w := by
  rw [closedT, closedKinds_eq]
  exact closedTFrom_trace w []

/-! ### What the probes determine -/

/-- The owner is a function of the number of live T fans. -/
theorem owner_of_liveT {x y : List Op}
    (h : (DetMapGeneral.chainOf x).count true = (DetMapGeneral.chainOf y).count true) :
    DetMapGeneral.ownerG x = DetMapGeneral.ownerG y := by
  by_cases hx0 : DetMapGeneral.ownerG x = .none
  · have hx' : (DetMapGeneral.chainOf x).count true = 0 := by
      by_contra hne
      exact (ownerG_ne_none_iff x).2 (Nat.pos_of_ne_zero hne) hx0
    have hy0 : DetMapGeneral.ownerG y = .none := by
      rw [DetMapGeneral.ownerG_eq_none_iff]
      have : (DetMapGeneral.chainOf y).count true = 0 := by omega
      simpa [List.count_eq_zero] using this
    rw [hx0, hy0]
  · have hy0 : DetMapGeneral.ownerG y ≠ .none := by
      intro hy0
      apply hx0
      have hy' : (DetMapGeneral.chainOf y).count true = 0 := by
        by_contra hne
        exact (ownerG_ne_none_iff y).2 (Nat.pos_of_ne_zero hne) hy0
      rw [DetMapGeneral.ownerG_eq_none_iff]
      have : (DetMapGeneral.chainOf x).count true = 0 := by omega
      simpa [List.count_eq_zero] using this
    have ex : DetMapGeneral.ownerG x = .exactThirds 2 1 0 := by
      simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq] at hx0 ⊢
      split_ifs at hx0 ⊢ <;> simp_all
    have ey : DetMapGeneral.ownerG y = .exactThirds 2 1 0 := by
      simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq] at hy0 ⊢
      split_ifs at hy0 ⊢ <;> simp_all
    rw [ex, ey]

theorem counts_numT (x y : List Op) (hc : DeterminationMap.Wire.counts x = DeterminationMap.Wire.counts y) :
    x.count .T = y.count .T := by
  have := congrArg Vec4.t hc
  rw [DeterminationMap.Wire.counts, DetMapProbe.countVec_t, DetMapProbe.countVec_t] at this
  exact_mod_cast this

/-- counts together with the number of T fans closed by R determine the owner. -/
theorem counts_nClosedT_det_owner :
    Det (both DeterminationMap.Wire.counts nClosedT) DetMapGeneral.ownerG := by
  intro x y h
  simp only [both, Prod.mk.injEq] at h
  obtain ⟨hc, ht⟩ := h
  have hx := liveT_eq x
  have hy := liveT_eq y
  have hT := counts_numT x y hc
  apply owner_of_liveT
  omega

/-- The number of T fans closed by R alone does not determine the owner: [] and [T]. -/
theorem nClosedT_not_det_owner : ¬ Det nClosedT DetMapGeneral.ownerG :=
  not_det_of_pair [] [.T] (by decide +kernel) (by decide +kernel)

/-- counts alone do not determine the owner: [T, D, R] and [D, T, R]. -/
theorem counts_not_det_owner' : ¬ Det DeterminationMap.Wire.counts DetMapGeneral.ownerG :=
  not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide) (by decide +kernel)

/-- The owner determines the number of live T fans only up to... the owner does not determine
nClosedT: [T] and [T, T]. -/
theorem owner_not_det_nClosedT : ¬ Det DetMapGeneral.ownerG nClosedT :=
  not_det_of_pair [.T, .R] [.T, .T, .R, .R] (by decide +kernel) (by decide +kernel)

/-- Removing the R letters loses the information: counts and dropR do not determine the owner.
Witnesses [T, R] and [R, T]. -/
theorem counts_dropR_not_det_owner :
    ¬ Det (both DeterminationMap.Wire.counts dropR) DetMapGeneral.ownerG :=
  not_det_of_pair [.T, .R] [.R, .T] (by decide +kernel) (by decide +kernel)

/-- Positions of R do not restore the owner. Witnesses [T, D, R] and [D, T, R]. -/
theorem counts_rPositions_not_det_owner :
    ¬ Det (both DeterminationMap.Wire.counts rPositions) DetMapGeneral.ownerG :=
  not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide +kernel) (by decide +kernel)

/-- Depths before each R do not restore the owner. -/
theorem counts_depthAtR_not_det_owner :
    ¬ Det (both DeterminationMap.Wire.counts depthAtR) DetMapGeneral.ownerG :=
  not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide +kernel) (by decide +kernel)

/-- The success/refusal status of each R does not restore the owner. -/
theorem counts_rStatus_not_det_owner :
    ¬ Det (both DeterminationMap.Wire.counts (rStatus paper)) DetMapGeneral.ownerG :=
  not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide +kernel) (by decide +kernel)

/-- The sequence of letters closed by R restores the owner, but it is more than needed. -/
theorem closedKinds_det_owner_with_counts :
    Det (both DeterminationMap.Wire.counts (closedKinds paper)) DetMapGeneral.ownerG := by
  refine det_trans (B := both DeterminationMap.Wire.counts nClosedT) ?_ counts_nClosedT_det_owner
  intro x y h
  simp only [both, Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  have := congrArg (List.count true) h.2
  simp only [closedKinds_eq, trace] at this
  rw [closedTFrom_trace, closedTFrom_trace] at this
  exact this

/-- The chain determines the owner, and the chain is the reduced word. -/
theorem chain_det_owner : Det DetMapGeneral.chainOf DetMapGeneral.ownerG := by
  intro x y h
  simp [DetMapGeneral.ownerG, h]


/-! ## 4. The map under each semantics of R -/

theorem arrow_chainSem_centroidSem (s : Sem) : Det (chainSem s) (centroidSem s) :=
  fun _ _ h => congrArg (Option.map DetMapGeneral.centroidOfChain) h

theorem arrow_chainSem_ownerSem (s : Sem) : Det (chainSem s) (ownerSem s) :=
  fun _ _ h => congrArg (Option.map DetMapGeneral.ownerOfChain) h

theorem arrow_centroidSem_ownerSem (s : Sem) : Det (centroidSem s) (ownerSem s) := by
  refine det_of_comp (Option.map DetMapGeneral.ownerFromCentroid) fun w => ?_
  simp only [centroidSem, ownerSem, Option.map_map]
  cases chainSem s w with
  | none => rfl
  | some ch => exact congrArg some (DetMapGeneral.ownerFromCentroid_eq ch)

theorem arrow_centroidSem_ratioSem (s : Sem) : Det (centroidSem s) (ratioSem s) :=
  fun _ _ h => congrArg (Option.map DeterminationMap.Wire.ratioOf) h

theorem arrow_history_viewsSem (s : Sem) : Det DeterminationMap.Wire.history (viewsSem s) :=
  fun _ _ h => congrArg (viewsSem s) h

theorem viewsSem_eq (s : Sem) (w : List Op) :
    viewsSem s w = match centroidSem s w, ownerSem s w with
      | some c, some o => some (DeterminationMap.Wire.ratioOf c, decide (o ≠ .none),
          ClassicalShadowsBridge.gfyViews 2 w)
      | _, _ => none := by
  simp only [viewsSem, centroidSem, ownerSem]
  cases chainSem s w <;> rfl

theorem arrow_viewsSem_ratioSem (s : Sem) : Det (viewsSem s) (ratioSem s) := by
  refine det_of_comp (fun v => v.map fun t => t.1) fun w => ?_
  simp only [viewsSem, ratioSem, centroidSem]
  cases chainSem s w <;> rfl

theorem arrow_viewsSem_ownerSem (s : Sem) : Det (viewsSem s) (ownerSem s) := by
  refine det_of_comp (fun v => v.map fun t => DetMapGeneral.ownerOfFlag t.2.1) fun w => ?_
  simp only [viewsSem, ownerSem]
  cases hc : chainSem s w with
  | none => rfl
  | some ch =>
    simp only [Option.map_some, Option.some.injEq]
    simp only [DetMapGeneral.ownerOfFlag, DetMapGeneral.ownerOfChain_eq]
    cases ch.contains true <;> rfl

theorem arrow_viewsSem_hasD (s : Sem) (hs : s.refusal = .noop) :
    Det (viewsSem s) DeterminationMap.Wire.hasD := by
  refine det_of_comp (fun v => (v.map fun t => t.2.2).getD false) fun w => ?_
  simp only [viewsSem, chainSem, hs]
  rfl

/-- Under the invalid policy, all illegal words get the same views value `none`, whatever their
D count, so views no longer determines hasD. Witnesses [R] and [R, D]. -/
theorem strict_views_not_det_hasD : ¬ Det (viewsSem strict) DeterminationMap.Wire.hasD :=
  not_det_of_pair [.R] [.R, .D] (by decide +kernel) (by decide +kernel)

theorem noop_views_det_hasD : Det (viewsSem paper) DeterminationMap.Wire.hasD :=
  arrow_viewsSem_hasD paper rfl

/-! ### Ignoring R -/

theorem chainIgn_eq_splits (w : List Op) :
    chainIgn w = (DeterminationMap.Wire.splits w).map fun o => decide (o = .T) := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    have ih' := ih
    unfold chainIgn DeterminationMap.Wire.splits DeterminationMap.Wire.splitsOf at ih'
    cases o <;> simp [chainIgn, DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf, ih']

theorem arrow_splits_chainIgn : Det DeterminationMap.Wire.splits chainIgn := by
  intro x y h
  rw [chainIgn_eq_splits, chainIgn_eq_splits, h]

theorem arrow_chainIgn_splits : Det chainIgn DeterminationMap.Wire.splits := by
  refine det_of_comp (List.filterMap fun b => some (if b then Op.T else Op.D)) fun w => ?_
  rw [chainIgn_eq_splits]
  induction w with
  | nil => rfl
  | cons o w ih =>
    cases o <;> simp [DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf] at ih ⊢ <;> simp [ih]

theorem arrow_chainIgn_centroidIgn : Det chainIgn centroidIgn :=
  fun _ _ h => congrArg DetMapGeneral.centroidOfChain h

theorem arrow_centroidIgn_ownerIgn : Det centroidIgn ownerIgn := by
  refine det_of_comp DetMapGeneral.ownerFromCentroid fun w => ?_
  exact (DetMapGeneral.ownerFromCentroid_eq (chainIgn w))

theorem arrow_centroidIgn_ratioIgn : Det centroidIgn ratioIgn :=
  fun _ _ h => congrArg DeterminationMap.Wire.ratioOf h

theorem arrow_viewsIgn_ratioIgn : Det viewsIgn ratioIgn := fun _ _ h => congrArg Prod.fst h

theorem arrow_viewsIgn_ownerIgn : Det viewsIgn ownerIgn := by
  refine det_of_comp (fun v => DetMapGeneral.ownerOfFlag v.2.1) fun w => ?_
  simp only [viewsIgn, ownerIgn, DetMapGeneral.ownerOfFlag, DetMapGeneral.ownerOfChain_eq]
  cases (chainIgn w).contains true <;> simp

theorem arrow_viewsIgn_hasD : Det viewsIgn DeterminationMap.Wire.hasD :=
  fun _ _ h => congrArg (fun v => v.2.2) h

theorem arrow_history_chainIgn : Det DeterminationMap.Wire.history chainIgn :=
  det_trans DeterminationMap.Wire.arrow_history_splits arrow_splits_chainIgn

theorem arrow_history_viewsIgn : Det DeterminationMap.Wire.history viewsIgn :=
  fun _ _ h => congrArg viewsIgn h

/-- Ignoring R, the splits determine the owner: the order lost by counts only matters through R. -/
theorem splits_det_ownerIgn : Det DeterminationMap.Wire.splits ownerIgn :=
  det_trans arrow_splits_chainIgn (det_trans arrow_chainIgn_centroidIgn arrow_centroidIgn_ownerIgn)

/-- Ignoring R, counts determine the owner. -/
theorem mem_chainIgn (w : List Op) : true ∈ chainIgn w ↔ .T ∈ w := by
  induction w with
  | nil => simp [chainIgn]
  | cons o w ih =>
    cases o
    · simpa [chainIgn] using ih
    · simp [chainIgn]
    · simpa [chainIgn] using ih
    · simpa [chainIgn] using ih

theorem counts_det_ownerIgn : Det DeterminationMap.Wire.counts ownerIgn := by
  intro x y h
  have hx : .T ∈ x ↔ true ∈ chainIgn x := (mem_chainIgn x).symm
  have hy : .T ∈ y ↔ true ∈ chainIgn y := (mem_chainIgn y).symm
  have hpos : ∀ l : List Op, .T ∈ l ↔ l.count .T ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      by_cases ho : o = .T
      · subst ho
        constructor
        · intro _; rw [List.count_cons]; simp; intro; rfl
        · intro _; simp
      · have hc : (o :: l).count .T = l.count .T := by
          rw [List.count_cons]
          have hb : (o == Op.T) = false := by cases o <;> first | rfl | exact absurd rfl ho
          simp [hb]
        rw [hc]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h.symm ho
          · exact ih.1 h
        · intro h; exact Or.inr (ih.2 h)
  have hT : (.T ∈ x) ↔ (.T ∈ y) := by
    have hcx := DetMapProbe.countVec_t x
    have hcy := DetMapProbe.countVec_t y
    have := congrArg Vec4.t h
    simp only [DeterminationMap.Wire.counts] at this
    rw [hcx, hcy] at this
    have hnat : x.count .T = y.count .T := by exact_mod_cast this
    rw [hpos, hpos, hnat]
  simp only [ownerIgn, DetMapGeneral.ownerOfChain_eq]
  by_cases hxT : true ∈ chainIgn x
  · have hyT : true ∈ chainIgn y := hy.1 (hT.1 (hx.2 hxT))
    simp [hxT, hyT]
  · have hyT : true ∉ chainIgn y := fun hyT => hxT (hx.1 (hT.2 (hy.2 hyT)))
    simp [hxT, hyT]


theorem arrow_history_chainSem (s : Sem) : Det DeterminationMap.Wire.history (chainSem s) :=
  fun _ _ h => congrArg (chainSem s) h

theorem count_T_mem (l : List Op) : .T ∈ l ↔ l.count .T ≠ 0 := by
  induction l with
  | nil => simp
  | cons o l ih =>
    by_cases ho : o = .T
    · subst ho
      constructor
      · intro _; rw [List.count_cons]; simp; intro; rfl
      · intro _; simp
    · have hc : (o :: l).count .T = l.count .T := by
        rw [List.count_cons]
        have hb : (o == Op.T) = false := by cases o <;> first | rfl | exact absurd rfl ho
        simp [hb]
      rw [hc]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact absurd h.symm ho
        · exact ih.1 h
      · intro h; exact Or.inr (ih.2 h)

theorem ownerIgn_eq_of_mem {x y : List Op} (h : (.T ∈ x) ↔ (.T ∈ y)) : ownerIgn x = ownerIgn y := by
  have hx := mem_chainIgn x
  have hy := mem_chainIgn y
  simp only [ownerIgn, DetMapGeneral.ownerOfChain_eq]
  by_cases hxT : true ∈ chainIgn x
  · have hyT : true ∈ chainIgn y := hy.2 (h.1 (hx.1 hxT))
    simp [hxT, hyT]
  · have hyT : true ∉ chainIgn y := fun hyT => hxT (hx.2 (h.2 (hy.1 hyT)))
    simp [hxT, hyT]

theorem arrow_numT_ownerIgn : Det DeterminationMap.Wire.numT ownerIgn := by
  intro x y h
  have ht : x.count .T = y.count .T := by
    have hcx := DetMapProbe.countVec_t x
    have hcy := DetMapProbe.countVec_t y
    simp only [DeterminationMap.Wire.numT] at h
    rw [hcx, hcy] at h
    exact_mod_cast h
  apply ownerIgn_eq_of_mem
  rw [count_T_mem, count_T_mem, ht]



theorem count_D_zero_iff (l : List Op) : l.count .D = 0 ↔ .D ∉ l := by
  induction l with
  | nil => simp
  | cons o l ih =>
    by_cases ho : o = .D
    · subst ho
      constructor
      · intro h
        rw [count_cons_eq] at h
        simp at h
      · intro h; exact absurd List.mem_cons_self h
    · have hc : (o :: l).count .D = l.count .D := by
        rw [List.count_cons]
        have hb : (o == Op.D) = false := by cases o <;> first | rfl | exact absurd rfl ho
        simp [hb]
      rw [hc]
      simp only [List.mem_cons, not_or]
      constructor
      · intro h; exact ⟨fun e => ho e.symm, ih.1 h⟩
      · intro h; exact ih.2 h.2

def lmem (o : Op) : List Op → Bool
  | [] => false
  | a :: l => (if a = o then true else false) || lmem o l

theorem lmem_iff (o : Op) (l : List Op) : lmem o l = true ↔ o ∈ l := by
  induction l with
  | nil => simp [lmem]
  | cons a l ih =>
    simp only [lmem, List.mem_cons, Bool.or_eq_true, ih]
    by_cases h : a = o
    · subst h; simp
    · simp [h, Ne.symm h]

theorem hasD_eq_decide (w : List Op) : DeterminationMap.Wire.hasD w = lmem .D w := by
  have hd : (countVec w).d = w.count .D := DetMapProbe.countVec_d w
  simp only [DeterminationMap.Wire.hasD, ClassicalShadowsBridge.gfyViews, hd]
  by_cases hm : .D ∈ w
  · have : w.count .D ≠ 0 := fun h0 => (count_D_zero_iff w).1 h0 hm
    have hp : 0 < (w.count .D : ℤ) := by omega
    rw [decide_eq_true hp]
    exact ((lmem_iff .D w).2 hm).symm
  · have h0 : w.count .D = 0 := (count_D_zero_iff w).2 hm
    have hp : ¬ (0 < (w.count .D : ℤ)) := by omega
    rw [decide_eq_false hp]
    exact (Bool.eq_false_iff.2 (fun hc => hm ((lmem_iff .D w).1 hc))).symm

theorem splits_mem_D (w : List Op) : .D ∈ DeterminationMap.Wire.splits w ↔ .D ∈ w := by
  simp [DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf]

theorem arrow_splits_hasD : Det DeterminationMap.Wire.splits DeterminationMap.Wire.hasD := by
  intro x y h
  rw [hasD_eq_decide, hasD_eq_decide]
  have hxy : (.D ∈ x) ↔ (.D ∈ y) := by rw [← splits_mem_D x, ← splits_mem_D y, h]
  cases hx : lmem .D x <;> cases hy : lmem .D y
  · rfl
  · exfalso
    have hy' : .D ∈ y := (lmem_iff .D y).1 hy
    have hx' : .D ∈ x := hxy.2 hy'
    have := (lmem_iff .D x).2 hx'
    rw [hx] at this
    cases this
  · exfalso
    have hx' : .D ∈ x := (lmem_iff .D x).1 hx
    have hy' : .D ∈ y := hxy.1 hx'
    have := (lmem_iff .D y).2 hy'
    rw [hy] at this
    cases this
  · rfl

theorem arrow_chainIgn_hasD : Det chainIgn DeterminationMap.Wire.hasD :=
  det_trans arrow_chainIgn_splits arrow_splits_hasD

theorem arrow_splits_viewsIgn : Det DeterminationMap.Wire.splits viewsIgn := by
  intro x y h
  have hc := arrow_splits_chainIgn x y h
  have hcen : centroidIgn x = centroidIgn y := congrArg DetMapGeneral.centroidOfChain hc
  have ho : ownerIgn x = ownerIgn y := arrow_centroidIgn_ownerIgn _ _ hcen
  have hd : DeterminationMap.Wire.hasD x = DeterminationMap.Wire.hasD y := arrow_splits_hasD x y h
  simp only [viewsIgn, ratioIgn]
  rw [hcen, ho]
  exact congrArg (fun b => (_, _, b)) hd

theorem arrow_chainIgn_viewsIgn : Det chainIgn viewsIgn :=
  det_trans arrow_chainIgn_splits arrow_splits_viewsIgn


/-! ### Certified maps -/

namespace MapPaper
open DeterminationMap.Wire (Hist)

def history : Hist → List Op := DeterminationMap.Wire.history
def trajectory := DeterminationMap.Wire.trajectory
def bits := DeterminationMap.Wire.bits
def tail := DeterminationMap.Wire.tail
def endpoint := DeterminationMap.Wire.endpoint
def counts := DeterminationMap.Wire.counts
def len := DeterminationMap.Wire.len
def head := DeterminationMap.Wire.head
def startsD := DeterminationMap.Wire.startsD
def numD := DeterminationMap.Wire.numD
def numT := DeterminationMap.Wire.numT
def hasD := DeterminationMap.Wire.hasD
def splits := DeterminationMap.Wire.splits
def splitGain := DeterminationMap.Wire.splitGain
def chain := chainSem paper
def centroid := centroidSem paper
def owner := ownerSem paper
def ratio := ratioSem paper
def views := viewsSem paper

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14)]

def seps : List (Sep (Hist) 19) := [
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨15, 6, [], [.B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨15, 9, [.T], [.T, .R]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨18, 3, [.D], [.D, .B]⟩,
  ⟨18, 6, [], [.B]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨13, 14, [], [.D]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D], [.B, .D]⟩,
  ⟨17, 12, [.D], [.D, .D, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 18, [.T], [.T, .D]⟩,
  ⟨8, 9, [], [.D, .D]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨11, 10, [], [.T]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨13, 16, [], [.D]⟩,
  ⟨15, 3, [.D], [.D, .B]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D], [.D, .B]⟩,
  ⟨17, 6, [], [.B]⟩
]

theorem sep_0 : endpoint [.T, .R] = endpoint [.R, .T] ∧ owner [.T, .R] ≠ owner [.R, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_1 : chain [] = chain [.D, .R] ∧ hasD [] ≠ hasD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_2 : head [.T] = head [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_3 : splits [] = splits [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_4 : endpoint [.D, .T] = endpoint [.T, .D] ∧ startsD [.D, .T] ≠ startsD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_5 : views [.T] = views [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_6 : tail [] = tail [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_7 : splits [.T] = splits [.T, .R] ∧ ratio [.T] ≠ ratio [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_8 : chain [] = chain [.D, .R] ∧ startsD [] ≠ startsD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_9 : endpoint [.D, .D, .T] = endpoint [.D, .T, .D] ∧ tail [.D, .D, .T] ≠ tail [.D, .T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_10 : endpoint [.D, .T] = endpoint [.T, .D] ∧ splits [.D, .T] ≠ splits [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_11 : head [.D] = head [.D, .T] ∧ owner [.D] ≠ owner [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_12 : views [.D] = views [.D, .R] ∧ centroid [.D] ≠ centroid [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_13 : len [.D] = len [.T] ∧ hasD [.D] ≠ hasD [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_14 : views [.T] = views [.T, .T] ∧ splitGain [.T] ≠ splitGain [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_15 : chain [.D] = chain [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_16 : chain [] = chain [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_17 : tail [] = tail [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_18 : endpoint [.D, .T] = endpoint [.T, .D] ∧ ratio [.D, .T] ≠ ratio [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_19 : tail [] = tail [.D] ∧ startsD [] ≠ startsD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_20 : head [.D] = head [.D, .D] ∧ tail [.D] ≠ tail [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_21 : head [.D] = head [.D, .D] ∧ len [.D] ≠ len [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_22 : head [.D] = head [.D, .D] ∧ ratio [.D] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_23 : head [.D] = head [.D, .T] ∧ numT [.D] ≠ numT [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_24 : head [.D] = head [.D, .D] ∧ splitGain [.D] ≠ splitGain [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_25 : numT [] = numT [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_26 : splits [.D] = splits [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_27 : splitGain [.T] = splitGain [.D, .D] ∧ hasD [.T] ≠ hasD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_28 : views [.D] = views [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_29 : views [.D] = views [.D, .D, .D] ∧ numD [.D] ≠ numD [.D, .D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_30 : chain [] = chain [.T, .R] ∧ numT [] ≠ numT [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_31 : chain [] = chain [.D, .R] ∧ splitGain [] ≠ splitGain [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_32 : tail [] = tail [.D] ∧ len [] ≠ len [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_33 : tail [] = tail [.T] ∧ ratio [] ≠ ratio [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_34 : tail [] = tail [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_35 : tail [] = tail [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_36 : len [.D] = len [.T] ∧ numT [.D] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_37 : len [.D] = len [.T] ∧ splitGain [.D] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_38 : centroid [.T] = centroid [.T, .D] ∧ chain [.T] ≠ chain [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_39 : owner [] = owner [.D, .D] ∧ ratio [] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_40 : ratio [.T] = ratio [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_41 : startsD [] = startsD [.T] ∧ head [] ≠ head [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_42 : numD [] = numD [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_43 : numD [] = numD [.T] ∧ splitGain [] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_44 : numT [] = numT [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_45 : splits [.D] = splits [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_46 : splits [.T] = splits [.T, .R] ∧ owner [.T] ≠ owner [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_47 : splitGain [.T] = splitGain [.D, .D] ∧ numT [.T] ≠ numT [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_48 : views [.D] = views [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_49 : views [] = views [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Sep.Holds]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49⟩

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DeterminationMap.Wire.arrow_history_trajectory, DeterminationMap.Wire.arrow_trajectory_history, DeterminationMap.Wire.arrow_history_bits, DeterminationMap.Wire.arrow_bits_history, DeterminationMap.Wire.arrow_trajectory_tail, DeterminationMap.Wire.arrow_trajectory_endpoint, DeterminationMap.Wire.arrow_endpoint_counts, DeterminationMap.Wire.arrow_counts_endpoint, DeterminationMap.Wire.arrow_counts_len, DeterminationMap.Wire.arrow_history_head, DeterminationMap.Wire.arrow_head_startsD, DeterminationMap.Wire.arrow_counts_numD, DeterminationMap.Wire.arrow_counts_numT, DeterminationMap.Wire.arrow_numD_hasD, DeterminationMap.Wire.arrow_history_splits, DeterminationMap.Wire.arrow_splits_numD, DeterminationMap.Wire.arrow_splits_numT, DeterminationMap.Wire.arrow_counts_splitGain, DeterminationMap.Wire.arrow_splits_splitGain, arrow_history_chainSem paper, arrow_chainSem_centroidSem paper, arrow_centroidSem_ownerSem paper, arrow_centroidSem_ratioSem paper, arrow_history_viewsSem paper, arrow_viewsSem_ratioSem paper, arrow_viewsSem_ownerSem paper, arrow_viewsSem_hasD paper rfl⟩

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]
]

def hops : List (List (Fin 19)) := [
[0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6, 6, 6, 0, 6, 6, 32, 17, 17, 33, 19, 19, 6, 34, 6, 6, 35, 6, 17],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 13, 13, 0, 0, 0, 18, 4, 4, 13, 36, 13, 10, 37, 0, 0],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 38],
  [1, 1, 1, 15, 1, 1, 16, 12, 0, 39, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [1, 1, 1, 15, 1, 1, 16, 12, 40, 0, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 0, 0, 2, 23, 2, 2, 24, 2, 11],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 41, 0, 2, 23, 2, 2, 24, 2, 11],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 0, 42, 0, 10, 43, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 25, 0, 25, 10, 44, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 29, 5, 0, 5, 14, 0, 0],
  [3, 3, 3, 45, 3, 3, 3, 7, 46, 7, 26, 26, 0, 0, 0, 0, 0, 7, 7],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 27, 47, 27, 10, 0, 0, 0],
  [5, 5, 5, 48, 5, 5, 49, 12, 0, 0, 28, 28, 29, 5, 0, 5, 14, 0, 12],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 0]
]

def matrix (i j : Fin 19) : Bool := cell table false i j

theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

end MapPaper

namespace MapOldest
open DeterminationMap.Wire (Hist)

def history : Hist → List Op := DeterminationMap.Wire.history
def trajectory := DeterminationMap.Wire.trajectory
def bits := DeterminationMap.Wire.bits
def tail := DeterminationMap.Wire.tail
def endpoint := DeterminationMap.Wire.endpoint
def counts := DeterminationMap.Wire.counts
def len := DeterminationMap.Wire.len
def head := DeterminationMap.Wire.head
def startsD := DeterminationMap.Wire.startsD
def numD := DeterminationMap.Wire.numD
def numT := DeterminationMap.Wire.numT
def hasD := DeterminationMap.Wire.hasD
def splits := DeterminationMap.Wire.splits
def splitGain := DeterminationMap.Wire.splitGain
def chain := chainSem oldest
def centroid := centroidSem oldest
def owner := ownerSem oldest
def ratio := ratioSem oldest
def views := viewsSem oldest

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14)]

def seps : List (Sep (Hist) 19) := [
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨15, 6, [], [.B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨15, 9, [.T], [.T, .R]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨18, 3, [.D], [.D, .B]⟩,
  ⟨18, 6, [], [.B]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨13, 14, [], [.D]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D], [.B, .D]⟩,
  ⟨17, 12, [.D], [.D, .D, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 18, [.T], [.T, .D]⟩,
  ⟨8, 9, [], [.D, .D]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨11, 10, [], [.T]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨13, 16, [], [.D]⟩,
  ⟨15, 3, [.D], [.D, .B]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D], [.D, .B]⟩,
  ⟨17, 6, [], [.B]⟩
]

theorem sep_0 : endpoint [.T, .R] = endpoint [.R, .T] ∧ owner [.T, .R] ≠ owner [.R, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_1 : chain [] = chain [.D, .R] ∧ hasD [] ≠ hasD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_2 : head [.T] = head [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_3 : splits [] = splits [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_4 : endpoint [.D, .T] = endpoint [.T, .D] ∧ startsD [.D, .T] ≠ startsD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_5 : views [.T] = views [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_6 : tail [] = tail [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_7 : splits [.T] = splits [.T, .R] ∧ ratio [.T] ≠ ratio [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_8 : chain [] = chain [.D, .R] ∧ startsD [] ≠ startsD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_9 : endpoint [.D, .D, .T] = endpoint [.D, .T, .D] ∧ tail [.D, .D, .T] ≠ tail [.D, .T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_10 : endpoint [.D, .T] = endpoint [.T, .D] ∧ splits [.D, .T] ≠ splits [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_11 : head [.D] = head [.D, .T] ∧ owner [.D] ≠ owner [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_12 : views [.D] = views [.D, .R] ∧ centroid [.D] ≠ centroid [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_13 : len [.D] = len [.T] ∧ hasD [.D] ≠ hasD [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_14 : views [.T] = views [.T, .T] ∧ splitGain [.T] ≠ splitGain [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_15 : chain [.D] = chain [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_16 : chain [] = chain [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_17 : tail [] = tail [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_18 : endpoint [.D, .T] = endpoint [.T, .D] ∧ ratio [.D, .T] ≠ ratio [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_19 : tail [] = tail [.D] ∧ startsD [] ≠ startsD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_20 : head [.D] = head [.D, .D] ∧ tail [.D] ≠ tail [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_21 : head [.D] = head [.D, .D] ∧ len [.D] ≠ len [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_22 : head [.D] = head [.D, .D] ∧ ratio [.D] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_23 : head [.D] = head [.D, .T] ∧ numT [.D] ≠ numT [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_24 : head [.D] = head [.D, .D] ∧ splitGain [.D] ≠ splitGain [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_25 : numT [] = numT [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_26 : splits [.D] = splits [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_27 : splitGain [.T] = splitGain [.D, .D] ∧ hasD [.T] ≠ hasD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_28 : views [.D] = views [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_29 : views [.D] = views [.D, .D, .D] ∧ numD [.D] ≠ numD [.D, .D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_30 : chain [] = chain [.T, .R] ∧ numT [] ≠ numT [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_31 : chain [] = chain [.D, .R] ∧ splitGain [] ≠ splitGain [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_32 : tail [] = tail [.D] ∧ len [] ≠ len [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_33 : tail [] = tail [.T] ∧ ratio [] ≠ ratio [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_34 : tail [] = tail [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_35 : tail [] = tail [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_36 : len [.D] = len [.T] ∧ numT [.D] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_37 : len [.D] = len [.T] ∧ splitGain [.D] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_38 : centroid [.T] = centroid [.T, .D] ∧ chain [.T] ≠ chain [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_39 : owner [] = owner [.D, .D] ∧ ratio [] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_40 : ratio [.T] = ratio [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_41 : startsD [] = startsD [.T] ∧ head [] ≠ head [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_42 : numD [] = numD [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_43 : numD [] = numD [.T] ∧ splitGain [] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_44 : numT [] = numT [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_45 : splits [.D] = splits [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_46 : splits [.T] = splits [.T, .R] ∧ owner [.T] ≠ owner [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_47 : splitGain [.T] = splitGain [.D, .D] ∧ numT [.T] ≠ numT [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_48 : views [.D] = views [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_49 : views [] = views [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Sep.Holds]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49⟩

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DeterminationMap.Wire.arrow_history_trajectory, DeterminationMap.Wire.arrow_trajectory_history, DeterminationMap.Wire.arrow_history_bits, DeterminationMap.Wire.arrow_bits_history, DeterminationMap.Wire.arrow_trajectory_tail, DeterminationMap.Wire.arrow_trajectory_endpoint, DeterminationMap.Wire.arrow_endpoint_counts, DeterminationMap.Wire.arrow_counts_endpoint, DeterminationMap.Wire.arrow_counts_len, DeterminationMap.Wire.arrow_history_head, DeterminationMap.Wire.arrow_head_startsD, DeterminationMap.Wire.arrow_counts_numD, DeterminationMap.Wire.arrow_counts_numT, DeterminationMap.Wire.arrow_numD_hasD, DeterminationMap.Wire.arrow_history_splits, DeterminationMap.Wire.arrow_splits_numD, DeterminationMap.Wire.arrow_splits_numT, DeterminationMap.Wire.arrow_counts_splitGain, DeterminationMap.Wire.arrow_splits_splitGain, arrow_history_chainSem oldest, arrow_chainSem_centroidSem oldest, arrow_centroidSem_ownerSem oldest, arrow_centroidSem_ratioSem oldest, arrow_history_viewsSem oldest, arrow_viewsSem_ratioSem oldest, arrow_viewsSem_ownerSem oldest, arrow_viewsSem_hasD oldest rfl⟩

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]
]

def hops : List (List (Fin 19)) := [
[0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6, 6, 6, 0, 6, 6, 32, 17, 17, 33, 19, 19, 6, 34, 6, 6, 35, 6, 17],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 13, 13, 0, 0, 0, 18, 4, 4, 13, 36, 13, 10, 37, 0, 0],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 38],
  [1, 1, 1, 15, 1, 1, 16, 12, 0, 39, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [1, 1, 1, 15, 1, 1, 16, 12, 40, 0, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 0, 0, 2, 23, 2, 2, 24, 2, 11],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 41, 0, 2, 23, 2, 2, 24, 2, 11],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 0, 42, 0, 10, 43, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 25, 0, 25, 10, 44, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 29, 5, 0, 5, 14, 0, 0],
  [3, 3, 3, 45, 3, 3, 3, 7, 46, 7, 26, 26, 0, 0, 0, 0, 0, 7, 7],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 27, 47, 27, 10, 0, 0, 0],
  [5, 5, 5, 48, 5, 5, 49, 12, 0, 0, 28, 28, 29, 5, 0, 5, 14, 0, 12],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 0]
]

def matrix (i j : Fin 19) : Bool := cell table false i j

theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

end MapOldest

namespace MapReleasing
open DeterminationMap.Wire (Hist)

def history : Hist → List Op := DeterminationMap.Wire.history
def trajectory := DeterminationMap.Wire.trajectory
def bits := DeterminationMap.Wire.bits
def tail := DeterminationMap.Wire.tail
def endpoint := DeterminationMap.Wire.endpoint
def counts := DeterminationMap.Wire.counts
def len := DeterminationMap.Wire.len
def head := DeterminationMap.Wire.head
def startsD := DeterminationMap.Wire.startsD
def numD := DeterminationMap.Wire.numD
def numT := DeterminationMap.Wire.numT
def hasD := DeterminationMap.Wire.hasD
def splits := DeterminationMap.Wire.splits
def splitGain := DeterminationMap.Wire.splitGain
def chain := chainSem releasing
def centroid := centroidSem releasing
def owner := ownerSem releasing
def ratio := ratioSem releasing
def views := viewsSem releasing

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14)]

def seps : List (Sep (Hist) 19) := [
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨15, 6, [], [.B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨15, 9, [.T], [.T, .R]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨18, 3, [.D], [.D, .B]⟩,
  ⟨18, 6, [], [.B]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨13, 14, [], [.D]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D], [.B, .D]⟩,
  ⟨17, 12, [.D], [.D, .D, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 18, [.T], [.T, .D]⟩,
  ⟨8, 9, [], [.D, .D]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨11, 10, [], [.T]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨13, 16, [], [.D]⟩,
  ⟨15, 3, [.D], [.D, .B]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D], [.D, .B]⟩,
  ⟨17, 6, [], [.B]⟩
]

theorem sep_0 : endpoint [.T, .R] = endpoint [.R, .T] ∧ owner [.T, .R] ≠ owner [.R, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_1 : chain [] = chain [.D, .R] ∧ hasD [] ≠ hasD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_2 : head [.T] = head [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_3 : splits [] = splits [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_4 : endpoint [.D, .T] = endpoint [.T, .D] ∧ startsD [.D, .T] ≠ startsD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_5 : views [.T] = views [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_6 : tail [] = tail [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_7 : splits [.T] = splits [.T, .R] ∧ ratio [.T] ≠ ratio [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_8 : chain [] = chain [.D, .R] ∧ startsD [] ≠ startsD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_9 : endpoint [.D, .D, .T] = endpoint [.D, .T, .D] ∧ tail [.D, .D, .T] ≠ tail [.D, .T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_10 : endpoint [.D, .T] = endpoint [.T, .D] ∧ splits [.D, .T] ≠ splits [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_11 : head [.D] = head [.D, .T] ∧ owner [.D] ≠ owner [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_12 : views [.D] = views [.D, .R] ∧ centroid [.D] ≠ centroid [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_13 : len [.D] = len [.T] ∧ hasD [.D] ≠ hasD [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_14 : views [.T] = views [.T, .T] ∧ splitGain [.T] ≠ splitGain [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_15 : chain [.D] = chain [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_16 : chain [] = chain [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_17 : tail [] = tail [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_18 : endpoint [.D, .T] = endpoint [.T, .D] ∧ ratio [.D, .T] ≠ ratio [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_19 : tail [] = tail [.D] ∧ startsD [] ≠ startsD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_20 : head [.D] = head [.D, .D] ∧ tail [.D] ≠ tail [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_21 : head [.D] = head [.D, .D] ∧ len [.D] ≠ len [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_22 : head [.D] = head [.D, .D] ∧ ratio [.D] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_23 : head [.D] = head [.D, .T] ∧ numT [.D] ≠ numT [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_24 : head [.D] = head [.D, .D] ∧ splitGain [.D] ≠ splitGain [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_25 : numT [] = numT [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_26 : splits [.D] = splits [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_27 : splitGain [.T] = splitGain [.D, .D] ∧ hasD [.T] ≠ hasD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_28 : views [.D] = views [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_29 : views [.D] = views [.D, .D, .D] ∧ numD [.D] ≠ numD [.D, .D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_30 : chain [] = chain [.T, .R] ∧ numT [] ≠ numT [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_31 : chain [] = chain [.D, .R] ∧ splitGain [] ≠ splitGain [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_32 : tail [] = tail [.D] ∧ len [] ≠ len [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_33 : tail [] = tail [.T] ∧ ratio [] ≠ ratio [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_34 : tail [] = tail [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_35 : tail [] = tail [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_36 : len [.D] = len [.T] ∧ numT [.D] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_37 : len [.D] = len [.T] ∧ splitGain [.D] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_38 : centroid [.T] = centroid [.T, .D] ∧ chain [.T] ≠ chain [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_39 : owner [] = owner [.D, .D] ∧ ratio [] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_40 : ratio [.T] = ratio [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_41 : startsD [] = startsD [.T] ∧ head [] ≠ head [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_42 : numD [] = numD [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_43 : numD [] = numD [.T] ∧ splitGain [] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_44 : numT [] = numT [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_45 : splits [.D] = splits [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_46 : splits [.T] = splits [.T, .R] ∧ owner [.T] ≠ owner [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_47 : splitGain [.T] = splitGain [.D, .D] ∧ numT [.T] ≠ numT [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_48 : views [.D] = views [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_49 : views [] = views [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Sep.Holds]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49⟩

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DeterminationMap.Wire.arrow_history_trajectory, DeterminationMap.Wire.arrow_trajectory_history, DeterminationMap.Wire.arrow_history_bits, DeterminationMap.Wire.arrow_bits_history, DeterminationMap.Wire.arrow_trajectory_tail, DeterminationMap.Wire.arrow_trajectory_endpoint, DeterminationMap.Wire.arrow_endpoint_counts, DeterminationMap.Wire.arrow_counts_endpoint, DeterminationMap.Wire.arrow_counts_len, DeterminationMap.Wire.arrow_history_head, DeterminationMap.Wire.arrow_head_startsD, DeterminationMap.Wire.arrow_counts_numD, DeterminationMap.Wire.arrow_counts_numT, DeterminationMap.Wire.arrow_numD_hasD, DeterminationMap.Wire.arrow_history_splits, DeterminationMap.Wire.arrow_splits_numD, DeterminationMap.Wire.arrow_splits_numT, DeterminationMap.Wire.arrow_counts_splitGain, DeterminationMap.Wire.arrow_splits_splitGain, arrow_history_chainSem releasing, arrow_chainSem_centroidSem releasing, arrow_centroidSem_ownerSem releasing, arrow_centroidSem_ratioSem releasing, arrow_history_viewsSem releasing, arrow_viewsSem_ratioSem releasing, arrow_viewsSem_ownerSem releasing, arrow_viewsSem_hasD releasing rfl⟩

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]
]

def hops : List (List (Fin 19)) := [
[0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6, 6, 6, 0, 6, 6, 32, 17, 17, 33, 19, 19, 6, 34, 6, 6, 35, 6, 17],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 0, 0, 0, 0, 0, 18, 4, 4, 0, 0, 0, 10, 0, 0, 0],
  [0, 0, 0, 9, 13, 13, 0, 0, 0, 18, 4, 4, 13, 36, 13, 10, 37, 0, 0],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 38],
  [1, 1, 1, 15, 1, 1, 16, 12, 0, 39, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [1, 1, 1, 15, 1, 1, 16, 12, 40, 0, 8, 8, 1, 5, 1, 1, 14, 1, 12],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 0, 0, 2, 23, 2, 2, 24, 2, 11],
  [2, 2, 2, 20, 2, 2, 21, 11, 11, 22, 41, 0, 2, 23, 2, 2, 24, 2, 11],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 0, 42, 0, 10, 43, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 25, 0, 25, 10, 44, 0, 0],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 29, 5, 0, 5, 14, 0, 0],
  [3, 3, 3, 45, 3, 3, 3, 7, 46, 7, 26, 26, 0, 0, 0, 0, 0, 7, 7],
  [0, 0, 0, 9, 3, 3, 3, 0, 0, 7, 4, 4, 27, 47, 27, 10, 0, 0, 0],
  [5, 5, 5, 48, 5, 5, 49, 12, 0, 0, 28, 28, 29, 5, 0, 5, 14, 0, 12],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 0]
]

def matrix (i j : Fin 19) : Bool := cell table false i j

theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

end MapReleasing

namespace MapStrict
open DeterminationMap.Wire (Hist)

def history : Hist → List Op := DeterminationMap.Wire.history
def trajectory := DeterminationMap.Wire.trajectory
def bits := DeterminationMap.Wire.bits
def tail := DeterminationMap.Wire.tail
def endpoint := DeterminationMap.Wire.endpoint
def counts := DeterminationMap.Wire.counts
def len := DeterminationMap.Wire.len
def head := DeterminationMap.Wire.head
def startsD := DeterminationMap.Wire.startsD
def numD := DeterminationMap.Wire.numD
def numT := DeterminationMap.Wire.numT
def hasD := DeterminationMap.Wire.hasD
def splits := DeterminationMap.Wire.splits
def splitGain := DeterminationMap.Wire.splitGain
def chain := chainSem strict
def centroid := centroidSem strict
def owner := ownerSem strict
def ratio := ratioSem strict
def views := viewsSem strict

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8)]

def seps : List (Sep (Hist) 19) := [
  ⟨4, 8, [.D, .R], [.R, .D]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨15, 6, [], [.B]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨15, 9, [], [.R]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨18, 3, [.D], [.D, .B]⟩,
  ⟨18, 6, [], [.B]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨18, 17, [], [.D, .R]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨13, 14, [], [.D]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D], [.B, .D]⟩,
  ⟨17, 14, [.R], [.R, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 18, [.T], [.T, .D]⟩,
  ⟨8, 9, [], [.D, .D]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨11, 10, [], [.T]⟩,
  ⟨13, 16, [], [.D]⟩,
  ⟨14, 12, [.D], [.D, .D]⟩,
  ⟨15, 3, [.D], [.D, .B]⟩,
  ⟨15, 8, [], [.R]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D], [.D, .B]⟩,
  ⟨17, 6, [], [.B]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩
]

theorem sep_0 : endpoint [.D, .R] = endpoint [.R, .D] ∧ owner [.D, .R] ≠ owner [.R, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_1 : chain [] = chain [.D, .R] ∧ hasD [] ≠ hasD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_2 : splits [] = splits [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_3 : head [.T] = head [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_4 : endpoint [.D, .T] = endpoint [.T, .D] ∧ startsD [.D, .T] ≠ startsD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_5 : views [.D] = views [.D, .R] ∧ centroid [.D] ≠ centroid [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_6 : tail [] = tail [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_7 : head [.D] = head [.D, .T] ∧ owner [.D] ≠ owner [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_8 : splits [] = splits [.R] ∧ ratio [] ≠ ratio [.R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_9 : chain [] = chain [.D, .R] ∧ startsD [] ≠ startsD [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_10 : endpoint [.D, .D, .T] = endpoint [.D, .T, .D] ∧ tail [.D, .D, .T] ≠ tail [.D, .T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_11 : endpoint [.D, .T] = endpoint [.T, .D] ∧ splits [.D, .T] ≠ splits [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_12 : views [.T] = views [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_13 : tail [] = tail [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_14 : len [.D] = len [.T] ∧ hasD [.D] ≠ hasD [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_15 : chain [.D] = chain [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_16 : chain [] = chain [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_17 : chain [] = chain [.D, .R] ∧ splitGain [] ≠ splitGain [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_18 : chain [] = chain [.D, .R] ∧ views [] ≠ views [.D, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_19 : endpoint [.D, .T] = endpoint [.T, .D] ∧ ratio [.D, .T] ≠ ratio [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_20 : tail [] = tail [.D] ∧ startsD [] ≠ startsD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_21 : head [.D] = head [.D, .D] ∧ tail [.D] ≠ tail [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_22 : head [.D] = head [.D, .D] ∧ len [.D] ≠ len [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_23 : head [.D] = head [.D, .D] ∧ ratio [.D] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_24 : head [.D] = head [.D, .T] ∧ numT [.D] ≠ numT [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_25 : head [.D] = head [.D, .D] ∧ splitGain [.D] ≠ splitGain [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_26 : numD [] = numD [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_27 : numD [] = numD [.T] ∧ splitGain [] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_28 : numT [] = numT [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_29 : splits [.D] = splits [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_30 : splitGain [.T] = splitGain [.D, .D] ∧ hasD [.T] ≠ hasD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_31 : views [.D] = views [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_32 : views [.R] = views [.R, .D] ∧ hasD [.R] ≠ hasD [.R, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_33 : chain [] = chain [.T, .R] ∧ numT [] ≠ numT [.T, .R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_34 : tail [] = tail [.D] ∧ len [] ≠ len [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_35 : tail [] = tail [.T] ∧ ratio [] ≠ ratio [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_36 : tail [] = tail [.T] ∧ numT [] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_37 : tail [] = tail [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_38 : len [.D] = len [.T] ∧ numT [.D] ≠ numT [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_39 : len [.D] = len [.T] ∧ splitGain [.D] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_40 : centroid [.T] = centroid [.T, .D] ∧ chain [.T] ≠ chain [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_41 : owner [] = owner [.D, .D] ∧ ratio [] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_42 : ratio [.T] = ratio [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_43 : startsD [] = startsD [.T] ∧ head [] ≠ head [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_44 : numT [] = numT [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_45 : hasD [.D] = hasD [.D, .D] ∧ numD [.D] ≠ numD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_46 : splits [.D] = splits [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_47 : splits [] = splits [.R] ∧ owner [] ≠ owner [.R] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_48 : splitGain [.T] = splitGain [.D, .D] ∧ numT [.T] ≠ numT [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_49 : views [.D] = views [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_50 : views [] = views [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_51 : views [.T] = views [.T, .T] ∧ splitGain [.T] ≠ splitGain [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Sep.Holds]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49, sep_50, sep_51⟩

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DeterminationMap.Wire.arrow_history_trajectory, DeterminationMap.Wire.arrow_trajectory_history, DeterminationMap.Wire.arrow_history_bits, DeterminationMap.Wire.arrow_bits_history, DeterminationMap.Wire.arrow_trajectory_tail, DeterminationMap.Wire.arrow_trajectory_endpoint, DeterminationMap.Wire.arrow_endpoint_counts, DeterminationMap.Wire.arrow_counts_endpoint, DeterminationMap.Wire.arrow_counts_len, DeterminationMap.Wire.arrow_history_head, DeterminationMap.Wire.arrow_head_startsD, DeterminationMap.Wire.arrow_counts_numD, DeterminationMap.Wire.arrow_counts_numT, DeterminationMap.Wire.arrow_numD_hasD, DeterminationMap.Wire.arrow_history_splits, DeterminationMap.Wire.arrow_splits_numD, DeterminationMap.Wire.arrow_splits_numT, DeterminationMap.Wire.arrow_counts_splitGain, DeterminationMap.Wire.arrow_splits_splitGain, arrow_history_chainSem strict, arrow_chainSem_centroidSem strict, arrow_centroidSem_ownerSem strict, arrow_centroidSem_ratioSem strict, arrow_history_viewsSem strict, arrow_viewsSem_ratioSem strict, arrow_viewsSem_ownerSem strict⟩

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]
]

def hops : List (List (Fin 19)) := [
[0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 15, 15, 15, 17, 18],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 3, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 4, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 4, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6, 6, 6, 0, 6, 6, 34, 13, 13, 35, 20, 20, 6, 36, 6, 6, 37, 13, 13],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 19, 4, 4, 0, 0, 0, 11, 0, 0, 0],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 19, 4, 4, 0, 0, 0, 11, 0, 0, 0],
  [0, 0, 0, 10, 14, 14, 0, 0, 0, 19, 4, 4, 14, 38, 14, 11, 39, 0, 0],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 9, 9, 1, 33, 1, 1, 17, 18, 40],
  [1, 1, 1, 15, 1, 1, 16, 5, 0, 41, 9, 9, 1, 12, 1, 1, 17, 18, 5],
  [1, 1, 1, 15, 1, 1, 16, 5, 42, 0, 9, 9, 1, 12, 1, 1, 17, 18, 5],
  [3, 3, 3, 21, 3, 3, 22, 7, 7, 23, 0, 0, 3, 24, 3, 3, 25, 7, 7],
  [3, 3, 3, 21, 3, 3, 22, 7, 7, 23, 43, 0, 3, 24, 3, 3, 25, 7, 7],
  [0, 0, 0, 10, 2, 2, 2, 0, 0, 8, 4, 4, 0, 26, 0, 11, 27, 0, 0],
  [0, 0, 0, 10, 2, 2, 2, 0, 0, 8, 4, 4, 28, 0, 28, 11, 44, 0, 0],
  [0, 0, 0, 10, 2, 2, 2, 0, 0, 8, 4, 4, 45, 26, 0, 11, 27, 0, 0],
  [2, 2, 2, 46, 2, 2, 2, 8, 47, 8, 29, 29, 0, 0, 0, 0, 0, 8, 8],
  [0, 0, 0, 10, 2, 2, 2, 0, 0, 8, 4, 4, 30, 48, 30, 11, 0, 0, 0],
  [5, 5, 5, 49, 12, 12, 50, 5, 0, 0, 31, 31, 32, 12, 32, 12, 51, 0, 5],
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 9, 9, 1, 33, 1, 1, 17, 18, 0]
]

def matrix (i j : Fin 19) : Bool := cell table false i j

theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

end MapStrict

namespace MapIgnore
open DeterminationMap.Wire (Hist)

def history : Hist → List Op := DeterminationMap.Wire.history
def trajectory := DeterminationMap.Wire.trajectory
def bits := DeterminationMap.Wire.bits
def tail := DeterminationMap.Wire.tail
def endpoint := DeterminationMap.Wire.endpoint
def counts := DeterminationMap.Wire.counts
def len := DeterminationMap.Wire.len
def head := DeterminationMap.Wire.head
def startsD := DeterminationMap.Wire.startsD
def numD := DeterminationMap.Wire.numD
def numT := DeterminationMap.Wire.numT
def hasD := DeterminationMap.Wire.hasD
def splits := DeterminationMap.Wire.splits
def splitGain := DeterminationMap.Wire.splitGain
def chain := chainIgn
def centroid := centroidIgn
def owner := ownerIgn
def ratio := ratioIgn
def views := viewsIgn

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroid, node owner, node ratio, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node views, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14), (15, 18), (18, 15), (5, 8), (13, 8), (15, 17), (18, 17)]

def seps : List (Sep (Hist) 19) := [
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨15, 6, [], [.B]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨7, 14, [.T], [.T, .D]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨15, 3, [.D], [.D, .B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨6, 8, [.D], [.T]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨12, 8, [], [.T]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨13, 14, [], [.D]⟩,
  ⟨16, 8, [.T], [.D, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 12, [.D], [.D, .D, .D]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 13, [.T], [.T, .T]⟩,
  ⟨7, 16, [.T], [.T, .D]⟩,
  ⟨11, 10, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨13, 16, [], [.D]⟩,
  ⟨17, 7, [.D], [.D, .D, .D]⟩
]

theorem sep_0 : endpoint [.D, .T] = endpoint [.T, .D] ∧ ratio [.D, .T] ≠ ratio [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_1 : splits [] = splits [.B] ∧ len [] ≠ len [.B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_2 : head [.D] = head [.D, .T] ∧ owner [.D] ≠ owner [.D, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_3 : splits [.D] = splits [.B, .D] ∧ startsD [.D] ≠ startsD [.B, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_4 : centroid [.T] = centroid [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_5 : tail [] = tail [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_6 : splits [.D] = splits [.D, .B] ∧ tail [.D] ≠ tail [.D, .B] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_7 : endpoint [.D, .T] = endpoint [.T, .D] ∧ startsD [.D, .T] ≠ startsD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_8 : views [.T] = views [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_9 : len [.D] = len [.T] ∧ owner [.D] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_10 : head [.T] = head [.T, .D] ∧ hasD [.T] ≠ hasD [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_11 : views [.T] = views [.T, .T] ∧ splitGain [.T] ≠ splitGain [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_12 : endpoint [.D, .D, .T] = endpoint [.D, .T, .D] ∧ tail [.D, .D, .T] ≠ tail [.D, .T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_13 : numD [] = numD [.T] ∧ owner [] ≠ owner [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_14 : tail [] = tail [.D] ∧ startsD [] ≠ startsD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_15 : tail [] = tail [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_16 : len [.D] = len [.T] ∧ hasD [.D] ≠ hasD [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_17 : ratio [.T] = ratio [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_18 : head [.D] = head [.D, .D] ∧ tail [.D] ≠ tail [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_19 : head [.D] = head [.D, .D] ∧ len [.D] ≠ len [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_20 : head [.D] = head [.D, .D] ∧ ratio [.D] ≠ ratio [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_21 : head [.D] = head [.D, .D] ∧ splitGain [.D] ≠ splitGain [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_22 : numT [] = numT [.D] ∧ hasD [] ≠ hasD [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_23 : splitGain [.T] = splitGain [.D, .D] ∧ owner [.T] ≠ owner [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_24 : splitGain [.T] = splitGain [.D, .D] ∧ hasD [.T] ≠ hasD [.D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_25 : views [.D] = views [.D, .D, .D] ∧ numD [.D] ≠ numD [.D, .D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_26 : tail [] = tail [.D] ∧ len [] ≠ len [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_27 : tail [] = tail [.T] ∧ ratio [] ≠ ratio [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_28 : tail [] = tail [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_29 : len [.D] = len [.T] ∧ splitGain [.D] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_30 : centroid [.T] = centroid [.T, .T] ∧ numT [.T] ≠ numT [.T, .T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_31 : centroid [.T] = centroid [.T, .D] ∧ splitGain [.T] ≠ splitGain [.T, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_32 : startsD [] = startsD [.T] ∧ head [] ≠ head [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_33 : numD [] = numD [.T] ∧ splitGain [] ≠ splitGain [.T] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_34 : numT [] = numT [.D] ∧ splitGain [] ≠ splitGain [.D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
theorem sep_35 : views [.D] = views [.D, .D, .D] ∧ centroid [.D] ≠ centroid [.D, .D, .D] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Sep.Holds]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35⟩

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DeterminationMap.Wire.arrow_history_trajectory, DeterminationMap.Wire.arrow_trajectory_history, DeterminationMap.Wire.arrow_history_bits, DeterminationMap.Wire.arrow_bits_history, DeterminationMap.Wire.arrow_trajectory_tail, DeterminationMap.Wire.arrow_trajectory_endpoint, DeterminationMap.Wire.arrow_endpoint_counts, DeterminationMap.Wire.arrow_counts_endpoint, DeterminationMap.Wire.arrow_counts_len, DeterminationMap.Wire.arrow_history_head, DeterminationMap.Wire.arrow_head_startsD, DeterminationMap.Wire.arrow_counts_numD, DeterminationMap.Wire.arrow_counts_numT, DeterminationMap.Wire.arrow_numD_hasD, DeterminationMap.Wire.arrow_history_splits, DeterminationMap.Wire.arrow_splits_numD, DeterminationMap.Wire.arrow_splits_numT, DeterminationMap.Wire.arrow_counts_splitGain, DeterminationMap.Wire.arrow_splits_splitGain, arrow_history_chainIgn, arrow_chainIgn_centroidIgn, arrow_centroidIgn_ownerIgn, arrow_centroidIgn_ratioIgn, arrow_history_viewsIgn, arrow_viewsIgn_ratioIgn, arrow_viewsIgn_ownerIgn, arrow_viewsIgn_hasD, arrow_splits_chainIgn, arrow_chainIgn_splits, counts_det_ownerIgn, arrow_numT_ownerIgn, arrow_splits_viewsIgn, arrow_chainIgn_viewsIgn⟩

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, true, true]
]

def hops : List (List (Fin 19)) := [
[0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 5, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 8, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 18, 13, 17, 0, 0, 12, 13, 12, 0, 16, 17, 18],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 15, 15, 17, 15, 15, 17, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 1, 1, 2, 0, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 2, 2, 1, 2, 1, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5, 5, 5, 0, 5, 5, 26, 5, 5, 27, 14, 14, 15, 5, 15, 5, 28, 5, 5],
  [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 12, 9, 9, 0, 0, 9, 0, 7, 7, 16, 9, 16, 0, 29, 0, 0],
  [1, 1, 1, 6, 1, 1, 1, 0, 0, 0, 3, 3, 4, 30, 4, 4, 31, 4, 4],
  [0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 3, 3, 4, 8, 4, 0, 11, 0, 0],
  [1, 1, 1, 6, 1, 1, 1, 17, 17, 0, 3, 3, 4, 8, 4, 4, 11, 4, 4],
  [2, 2, 2, 18, 2, 2, 19, 2, 2, 20, 0, 0, 10, 2, 10, 2, 21, 2, 2],
  [2, 2, 2, 18, 2, 2, 19, 2, 2, 20, 32, 0, 10, 2, 10, 2, 21, 2, 2],
  [0, 0, 0, 6, 1, 1, 1, 0, 13, 0, 3, 3, 0, 13, 0, 0, 33, 0, 0],
  [0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 3, 3, 22, 0, 22, 0, 34, 0, 0],
  [0, 0, 0, 6, 1, 1, 1, 0, 13, 0, 3, 3, 25, 8, 0, 0, 11, 0, 0],
  [1, 1, 1, 6, 1, 1, 1, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 6, 1, 1, 1, 0, 23, 0, 3, 3, 24, 23, 24, 0, 0, 0, 0],
  [1, 1, 1, 6, 1, 1, 1, 35, 0, 0, 3, 3, 25, 8, 0, 8, 11, 0, 8],
  [1, 1, 1, 6, 1, 1, 1, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0]
]

def matrix (i j : Fin 19) : Bool := cell table false i j

theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

end MapIgnore

/-! ### Cross-meaning comparison of the certified maps -/

/-- Oldest-first R gives exactly the paper's 19x19 determination table. -/
theorem oldest_table_eq_paper : MapOldest.table = MapPaper.table := by decide +kernel

/-- Releasing R on a held fan gives exactly the paper's 19x19 determination table. -/
theorem releasing_table_eq_paper : MapReleasing.table = MapPaper.table := by decide +kernel

/-- Oldest-first and releasing use the paper's generating edges. -/
theorem oldest_edges_eq_paper : MapOldest.edges = MapPaper.edges := by decide +kernel
theorem releasing_edges_eq_paper : MapReleasing.edges = MapPaper.edges := by decide +kernel

end DetMapReturn
