import DetMapGeneral

/-!
# Alternative Coupling semantics for centroid and ternary owner

`DetMapGeneral` defines `centroidG`/`ownerG` using the user's paper's semantics, where `B` is a
bond that moves no mass (it places a foreign hold on the innermost live fan). That file proves an
obstruction: no semantics where only `D` and `T` split can match gfy-proofs' `ShadowsSpace001Coupling`
table on `[.D, .B]` and `[.B, .D]`.

This file defines and certifies the alternative **Coupling semantics** (`centroidC`/`ownerC`) on
the same `Wire` domain, where `B` is a halving/midpoint step as in `ShadowsSpace001Coupling`'s
`B(x, y)` notation, and compares it cell by cell with `DetMapGeneral` (paper semantics) and the
original table version (`DeterminationMap.Wire`).

## Sources
* `ShadowsSpace001Coupling.lean`:
  - `[.D, .B] => ⟨1, 1, 2, 4⟩` (`B(B(a, b), c)`, left-nested)
  - `[.B, .D] => ⟨2, 1, 1, 4⟩` (`B(a, B(b, c))`, right-nested / depth-1 unfinished thirds)
  - `[.T]     => ⟨2, 1, 0, 3⟩` (exact ternary `T` split)
  - default    `⟨0, 0, 1, 1⟩` (depth-0 unfinished state)
* `ShadowsSpace001FreezeOrder.lean`: `cLeftNest` `(1,1,2)/4`, `cRightNest` `(2,1,1)/4`,
  `cUnfinishedD1` `(2,1,1)/4`, `cExactTernary` `(2,1,0)/3`.
* `coupling_bridge_all_depths.lean` (WP 6.9): `wireOfDepth n = D^(2n)` gives `ofThirdsState n`.

## The Coupling recipe (choices marked * are Grok Bot's)
* *The live stack holds fans of three kinds: `D` (right/open halving), `B` (left/midpoint halving),
  and `T` (ternary split). Since `B` is a halving step rather than a bond, no fan is held.
* *`R` pops the innermost live fan (whether `D`, `B`, or `T`); on an empty stack `R` is refused
  and changes nothing.
* `D` halves the open/unfinished mass `wc`, alternating parked halves `a, b, a, b, ...`
  (right-nesting `B(a, B(b, c))`, matching `DetMapGeneral` and gfy's `Thirds` recurrence).
* *`B` is a midpoint halving step:
  - When mass is already parked in `a` (`wa > 0`), `B` halves the parked `a`-mass into `a` and `b`
    (`leaf .a ↦ mid (leaf .a) (leaf .b)`), leaving `wc` intact (left-nesting `B(B(a, b), c)`).
  - When no mass is parked in `a` yet (`wa = 0`, e.g. at the root), `B` halves the open mass `wc`
    into `a` and `c` (same as `D` at parity `false`, flipping parity to `true`).
* `T` gives `2/3` of the open mass `wc` to `a` and `1/3` to `b`, closing it (`wc = 0`).
  *As in `DetMapGeneral`, once `wc = 0`, later live splits do not change the total weights or
  the ternary owner.
* *`centroidC` is reduced to lowest terms. `ownerC` is `.exactThirds 2 1 0` iff a live `T` is on
  the chain, else `.none`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DetMapCoupling

open ReadoutHistoryBridge
open DeterminationMap (Det Same IsJoin both det_of_comp det_refl det_trans not_det_of_pair
  det_both_iff det_restrict Node node Sep cell check_sound)
open DetMapGeneral (reduce reduce_conserved reduce_wc_zero reduce_of_one gcd4_dvd
  MTree ownerFromCentroid wireOfDepth onlySplits centroidG ownerG rawOf)

/-! ## 1. Coupling live chain and weight evaluation -/

/-- Live fan kind under the Coupling semantics (no holds, since B halves rather than bonds). -/
inductive Kind where
  | D | B | T
  deriving DecidableEq, Repr

/-- One move on the Coupling stack (innermost first). `none` means refused `R` on empty stack. -/
def stepC? (st : List Kind) : Op → Option (List Kind)
  | .D => some (.D :: st)
  | .B => some (.B :: st)
  | .T => some (.T :: st)
  | .R => match st with
    | _ :: r => some r
    | [] => none

/-- A refused move changes nothing. -/
def stepC (st : List Kind) (o : Op) : List Kind := (stepC? st o).getD st

def runC (w : List Op) : List Kind := w.foldl stepC []

/-- Whether no `R` in the word is refused under Coupling semantics (no holds). -/
def legalFromC : List Kind → List Op → Bool
  | _, [] => true
  | st, o :: w => match stepC? st o with
    | some st' => legalFromC st' w
    | none => false

def legalC (w : List Op) : Bool := legalFromC [] w

/-- The live Coupling chain from the root down. -/
def chainOfC (w : List Op) : List Kind := (runC w).reverse

/-- Evaluation state: unreduced exact weights and D-alternation parity. -/
structure CState where
  w : Weight3
  p : Bool
  deriving DecidableEq, Repr

/-- One root-to-leaf step of the Coupling midpoint semantics. -/
def evalStep (s : CState) (k : Kind) : CState :=
  if s.w.wc = 0 then s
  else match k with
    | .D =>
      if !s.p then
        ⟨⟨2 * s.w.wa + s.w.wc, 2 * s.w.wb, s.w.wc, 2 * s.w.den⟩, true⟩
      else
        ⟨⟨2 * s.w.wa, 2 * s.w.wb + s.w.wc, s.w.wc, 2 * s.w.den⟩, false⟩
    | .B =>
      if s.w.wa = 0 then
        ⟨⟨2 * s.w.wa + s.w.wc, 2 * s.w.wb, s.w.wc, 2 * s.w.den⟩, true⟩
      else
        ⟨⟨s.w.wa, s.w.wa + 2 * s.w.wb, 2 * s.w.wc, 2 * s.w.den⟩, s.p⟩
    | .T =>
      ⟨⟨3 * s.w.wa + 2 * s.w.wc, 3 * s.w.wb + s.w.wc, 0, 3 * s.w.den⟩, s.p⟩

def evalChain (ch : List Kind) : CState :=
  ch.foldl evalStep ⟨⟨0, 0, 1, 1⟩, false⟩

def rawOfC (ch : List Kind) : Weight3 := (evalChain ch).w

def centroidOfChainC (ch : List Kind) : Weight3 := reduce (rawOfC ch)

def ownerOfChainC (ch : List Kind) : TernaryOwner :=
  if ch.contains .T then .exactThirds 2 1 0 else .none

/-- Coupling centroid of a wire word. -/
def centroidC (w : List Op) : Weight3 := centroidOfChainC (chainOfC w)

/-- Coupling ternary ownership record of a wire word. -/
def ownerC (w : List Op) : TernaryOwner := ownerOfChainC (chainOfC w)

def ratioC (w : List Op) : Bool := DeterminationMap.Wire.ratioOf (centroidC w)

def hasOwnerC (w : List Op) : Bool := decide (ownerC w ≠ .none)

def viewsC (w : List Op) : Bool × Bool × Bool :=
  (ratioC w, hasOwnerC w, ClassicalShadowsBridge.gfyViews 2 w)

theorem ownerOfFlag_eq_C (w : List Op) : DetMapGeneral.ownerOfFlag (hasOwnerC w) = ownerC w := by
  simp only [hasOwnerC, DetMapGeneral.ownerOfFlag, ownerC, ownerOfChainC]
  by_cases h : (chainOfC w).contains .T = true <;> simp [h]

/-! ## 2. Invariants: conservation and unfinished-mass characterization -/

theorem evalStep_cons (s : CState) (k : Kind) (h : MTree.Cons s.w) :
    MTree.Cons (evalStep s k).w := by
  unfold evalStep
  by_cases h0 : s.w.wc = 0
  · simp [h0, h]
  · simp only [h0, ite_false]
    cases k
    · cases hp : s.p <;> simp [hp, MTree.Cons] at h ⊢ <;> omega
    · by_cases ha : s.w.wa = 0 <;> simp only [ha, ite_true, ite_false, MTree.Cons] at h ⊢ <;> omega
    · simp only [MTree.Cons] at h ⊢; omega

theorem evalStep_wc_zero (s : CState) (k : Kind) :
    (evalStep s k).w.wc = 0 ↔ s.w.wc = 0 ∨ k = .T := by
  unfold evalStep
  by_cases h0 : s.w.wc = 0
  · simp [h0]
  · simp only [h0, ite_false]
    cases k
    · by_cases hp : (!s.p) = true <;> simp [hp, h0]
    · by_cases ha : s.w.wa = 0 <;> simp [ha, h0]
    · simp

theorem foldl_evalStep_inv (ch : List Kind) (s : CState) (h : MTree.Cons s.w) :
    MTree.Cons (ch.foldl evalStep s).w ∧
      ((ch.foldl evalStep s).w.wc = 0 ↔ s.w.wc = 0 ∨ .T ∈ ch) := by
  induction ch generalizing s with
  | nil => simp [h]
  | cons k r ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hc, hw⟩ := ih (evalStep s k) (evalStep_cons s k h)
    refine ⟨hc, ?_⟩
    rw [hw, evalStep_wc_zero]
    tauto

theorem rawOfC_inv (ch : List Kind) :
    MTree.Cons (rawOfC ch) ∧ ((rawOfC ch).wc = 0 ↔ .T ∈ ch) := by
  have ⟨hc, hw⟩ := foldl_evalStep_inv ch ⟨⟨0, 0, 1, 1⟩, false⟩ ⟨by decide, by decide⟩
  exact ⟨hc, by simpa [rawOfC, evalChain] using hw⟩

theorem centroidC_conserved (w : List Op) : MTree.Cons (centroidC w) :=
  reduce_conserved _ (rawOfC_inv _).1.1 (rawOfC_inv _).1.2

theorem ownerFromCentroid_eq_C (ch : List Kind) :
    ownerFromCentroid (centroidOfChainC ch) = ownerOfChainC ch := by
  have ⟨hc, hw⟩ := rawOfC_inv ch
  have hz := reduce_wc_zero _ hc.2
  simp only [ownerFromCentroid, centroidOfChainC, ownerOfChainC, hz, hw]
  by_cases hm : .T ∈ ch
  · simp [hm]
  · simp [hm]

theorem ownerC_eq_none_iff (w : List Op) : ownerC w = .none ↔ .T ∉ chainOfC w := by
  simp only [ownerC, ownerOfChainC]
  by_cases hm : .T ∈ chainOfC w <;> simp [hm]

/-- Both Coupling readouts factor through gfy's trajectory decoder. -/
theorem factors_through_trajectory_C (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map centroidC = some (centroidC w) ∧
    (invertTrajectory (forwardTrajectory w)).map ownerC = some (ownerC w) := by
  rw [invert_trajectory_exact]; exact ⟨rfl, rfl⟩

/-! ## 3. Relating theorem between Coupling and paper semantics -/

def kindOfBool : Bool → Kind
  | false => .D
  | true => .T

theorem foldl_evalStep_noB (ch : List Bool) (a b d : ℕ) (p : Bool) :
    ((ch.map kindOfBool).foldl evalStep ⟨⟨a, b, 1, d⟩, p⟩).w =
      let u := rawOf p ch
      ⟨a * u.den + u.wa, b * u.den + u.wb, u.wc, d * u.den⟩ := by
  induction ch generalizing a b d p with
  | nil => simp [rawOf]
  | cons t r ih =>
    cases t
    · cases p
      · have hstep : evalStep ⟨⟨a, b, 1, d⟩, false⟩ .D = ⟨⟨2 * a + 1, 2 * b, 1, 2 * d⟩, true⟩ := rfl
        simp only [List.map_cons, kindOfBool, List.foldl_cons, hstep, rawOf, ih]
        congr 1 <;> ring
      · have hstep : evalStep ⟨⟨a, b, 1, d⟩, true⟩ .D = ⟨⟨2 * a, 2 * b + 1, 1, 2 * d⟩, false⟩ := rfl
        simp only [List.map_cons, kindOfBool, List.foldl_cons, hstep, rawOf, ih]
        congr 1 <;> ring
    · have hconst : ∀ (l : List Kind) (s : CState), s.w.wc = 0 → (l.foldl evalStep s).w = s.w := by
        intro l
        induction l with
        | nil => intro s _; rfl
        | cons k rest ihr =>
          intro s hs
          simp only [List.foldl_cons, evalStep, hs, ite_true]
          exact ihr s hs
      have hstep : evalStep ⟨⟨a, b, 1, d⟩, p⟩ .T = ⟨⟨3 * a + 2, 3 * b + 1, 0, 3 * d⟩, p⟩ := rfl
      simp only [List.map_cons, kindOfBool, List.foldl_cons, hstep, rawOf]
      rw [hconst _ _ rfl]
      simp only [Weight3.mk.injEq]
      exact ⟨by ring, by ring, trivial, by ring⟩

theorem rawOfC_map_eq_rawOf (ch : List Bool) :
    rawOfC (ch.map kindOfBool) = rawOf false ch := by
  have h := foldl_evalStep_noB ch 0 0 1 false
  simpa [rawOfC, evalChain] using h

theorem runC_noB (w : List Op) (h : .B ∉ w) :
    ∀ (stG : List DetMapGeneral.Fan),
      (∀ f ∈ stG, f.held = false) →
      w.foldl stepC (stG.map fun f => kindOfBool f.tern) =
        (w.foldl DetMapGeneral.step stG).map fun f => kindOfBool f.tern := by
  induction w with
  | nil => intro stG _; rfl
  | cons o r ih =>
    intro stG hnh
    have ho : o ≠ .B := fun e => h (e ▸ List.mem_cons_self)
    have hr : .B ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    cases o with
    | D =>
      simp only [List.foldl_cons, stepC, stepC?, DetMapGeneral.step, DetMapGeneral.step?,
        Option.getD_some]
      have := ih hr (⟨false, false⟩ :: stG) (by
        intro f hf; simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rfl
        · exact hnh f hf)
      simpa [kindOfBool] using this
    | T =>
      simp only [List.foldl_cons, stepC, stepC?, DetMapGeneral.step, DetMapGeneral.step?,
        Option.getD_some]
      have := ih hr (⟨true, false⟩ :: stG) (by
        intro f hf; simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rfl
        · exact hnh f hf)
      simpa [kindOfBool] using this
    | B => exact absurd rfl ho
    | R =>
      cases stG with
      | nil =>
        simp only [List.foldl_cons, List.map_nil, stepC, stepC?, DetMapGeneral.step,
          DetMapGeneral.step?, Option.getD_none]
        exact ih hr [] (by simp)
      | cons f rest =>
        have hf : f.held = false := hnh f List.mem_cons_self
        rcases f with ⟨ft, fh⟩
        simp only at hf; subst hf
        simp only [List.foldl_cons, List.map_cons, stepC, stepC?, DetMapGeneral.step,
          DetMapGeneral.step?, Option.getD_some]
        exact ih hr rest (fun g hg => hnh g (List.mem_cons_of_mem _ hg))

theorem chainOfC_noB (w : List Op) (h : .B ∉ w) :
    chainOfC w = (DetMapGeneral.chainOf w).map kindOfBool := by
  have hr := runC_noB w h [] (by simp)
  simp only [chainOfC, runC, DetMapGeneral.chainOf, DetMapGeneral.run, List.map_nil] at hr ⊢
  rw [hr, List.map_reverse, List.map_reverse, List.map_map]
  rfl

/-- Relating theorem 1: on all B-free words ({D, T, R}), Coupling and paper semantics agree
identically on both centroid and ternary owner. -/
theorem agree_noB (w : List Op) (h : .B ∉ w) :
    centroidC w = centroidG w ∧ ownerC w = ownerG w := by
  have hc := chainOfC_noB w h
  refine ⟨?_, ?_⟩
  · simp only [centroidC, centroidOfChainC, hc, rawOfC_map_eq_rawOf,
      centroidG, DetMapGeneral.centroidOfChain]
  · simp only [ownerC, ownerOfChainC, hc, ownerG, DetMapGeneral.ownerOfChain_eq]
    have hm : (.T ∈ (DetMapGeneral.chainOf w).map kindOfBool) ↔ (true ∈ DetMapGeneral.chainOf w) := by
      constructor
      · intro m
        obtain ⟨b, hb, eb⟩ := List.mem_map.mp m
        cases b <;> simp_all [kindOfBool]
      · intro m
        exact List.mem_map.mpr ⟨true, m, rfl⟩
    by_cases ht : true ∈ DetMapGeneral.chainOf w
    · simp [ht, hm.mpr ht]
    · simp [ht, mt hm.mp ht]

/-- Words over {D, T, B} (no R). -/
def noR (w : List Op) : Bool := w.all fun o => decide (o ≠ .R)

def kindOfNoR : Op → Kind
  | .D => .D
  | .B => .B
  | _  => .T

theorem foldl_noR (w : List Op) (st : List Kind) (h : noR w = true) :
    (w.foldl stepC st).reverse = st.reverse ++ w.map kindOfNoR := by
  induction w generalizing st with
  | nil => simp
  | cons o r ih =>
    simp only [noR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases o with
    | D => simpa [List.foldl_cons, stepC, stepC?, kindOfNoR] using ih (.D :: st) h.2
    | B => simpa [List.foldl_cons, stepC, stepC?, kindOfNoR] using ih (.B :: st) h.2
    | T => simpa [List.foldl_cons, stepC, stepC?, kindOfNoR] using ih (.T :: st) h.2
    | R => exact absurd rfl h.1

theorem chainOfC_noR (w : List Op) (h : noR w = true) :
    chainOfC w = w.map kindOfNoR := by
  simpa [chainOfC, runC] using foldl_noR w [] h

/-- Relating theorem 2: on any word starting with B followed only by {D, T}, rewriting the
leading B ↦ D makes the Coupling centroid and owner equal the paper centroid and owner. -/
theorem agree_leading_B_splits (w : List Op) (h : onlySplits w = true) :
    centroidC (.B :: w) = centroidG (.D :: w) ∧ ownerC (.B :: w) = ownerG (.D :: w) := by
  have hnoR_B : noR (.B :: w) = true := by
    simp only [noR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by decide, fun o ho => ?_⟩
    simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
    rcases h o ho with rfl | rfl <;> decide
  have hnoR_D : noR (.D :: w) = true := by
    simp only [noR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by decide, fun o ho => ?_⟩
    simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
    rcases h o ho with rfl | rfl <;> decide
  have hnoB_D : .B ∉ (.D :: w) := by
    simp only [List.mem_cons, not_or]
    refine ⟨by decide, fun m => ?_⟩
    simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
    rcases h .B m with e | e <;> cases e
  have hG := agree_noB (.D :: w) hnoB_D
  rw [← hG.1, ← hG.2]
  have hcB := chainOfC_noR (.B :: w) hnoR_B
  have hcD := chainOfC_noR (.D :: w) hnoR_D
  refine ⟨?_, ?_⟩
  · simp only [centroidC, centroidOfChainC, hcB, hcD, rawOfC, evalChain, List.map_cons,
      kindOfNoR, List.foldl_cons, evalStep]
    rfl
  · simp only [ownerC, ownerOfChainC, hcB, hcD, List.map_cons, kindOfNoR]
    simp

/-- Coupling and paper semantics disagree on both [D, B] and [B, D], and on owner at [T, B, R, R]. -/
theorem semantics_disagree :
    centroidC [.D, .B] ≠ centroidG [.D, .B] ∧
    centroidC [.B, .D] ≠ centroidG [.B, .D] ∧
    ownerC [.T, .B, .R, .R] ≠ ownerG [.T, .B, .R, .R] ∧
    legalC [.T, .B, .R, .R] = true ∧
    DetMapGeneral.legal [.T, .B, .R, .R] = false := by
  decide +kernel

/-! ## 4. Agreement with gfy (Coupling, FreezeOrder, Thirds) and non-interchangeability -/

/-- Coupling semantics matches ALL THREE entries of gfy's Coupling table on both centroid and owner. -/
theorem agree_coupling_all (i : Fin 3) :
    centroidC (ClassicalShadowsBridge.gfyHist i) = dyadicCentroidOfWire (ClassicalShadowsBridge.gfyHist i) ∧
    ownerC (ClassicalShadowsBridge.gfyHist i) = ternaryOwnerOfWire (ClassicalShadowsBridge.gfyHist i) := by
  revert i; decide +kernel

theorem agree_DB :
    centroidC [.D, .B] = dyadicCentroidOfWire [.D, .B] ∧ ownerC [.D, .B] = ternaryOwnerOfWire [.D, .B] := by
  decide +kernel

theorem agree_BD :
    centroidC [.B, .D] = dyadicCentroidOfWire [.B, .D] ∧ ownerC [.B, .D] = ternaryOwnerOfWire [.B, .D] := by
  decide +kernel

theorem agree_T :
    centroidC [.T] = dyadicCentroidOfWire [.T] ∧ ownerC [.T] = ternaryOwnerOfWire [.T] := by
  decide +kernel

theorem agree_nil :
    centroidC [] = dyadicCentroidOfWire [] ∧ ownerC [] = ternaryOwnerOfWire [] := by
  decide +kernel

/-- FreezeOrder's cLeftNest (1, 1, 2)/4 is reached by [D, B] under Coupling semantics
(whereas DetMapGeneral.left_nest_outside_recipe proved it unreachable under paper semantics). -/
theorem left_nest_reached :
    centroidC [.D, .B] = (DeterminationMap.Freeze.con 0).centroid ∧
    ownerC [.D, .B] = (DeterminationMap.Freeze.con 0).ternary := by
  decide +kernel

/-- FreezeOrder's cRightNest, cUnfinishedD1, and cExactTernary match on all four fields. -/
def dyadicExpC (w : List Op) : ℕ :=
  if .T ∈ chainOfC w then 0 else (chainOfC w).length

def conOfC (w : List Op) : DeterminationMap.Freeze.Con :=
  let v := countVec w
  ⟨centroidC w, dyadicExpC w, ownerC w, v.d.toNat, v.t.toNat, v.b.toNat, v.r.toNat⟩

theorem freeze_agree_C :
    conOfC [.D, .D] = DeterminationMap.Freeze.con 1 ∧
    conOfC [.D, .D] = DeterminationMap.Freeze.con 2 ∧
    conOfC [.T] = DeterminationMap.Freeze.con 3 := by
  decide +kernel

/-- At every depth n, gfy's WP 6.9 D^(2n) wire gives gfy's unfinished-thirds state and no owner. -/
theorem thirds_agree_C (n : ℕ) :
    centroidC (wireOfDepth n) =
      ⟨(Prereg001Other.Thirds.state n).a, (Prereg001Other.Thirds.state n).b,
        (Prereg001Other.Thirds.state n).u, Prereg001Other.Thirds.denom n⟩ ∧
    ownerC (wireOfDepth n) = .none := by
  have hnoB : .B ∉ wireOfDepth n := by simp [wireOfDepth]
  have h := agree_noB (wireOfDepth n) hnoB
  rw [h.1, h.2]
  exact DetMapGeneral.thirds_agree n

/-- D and B are NOT interchangeable for centroidC (even though both halve):
D halves the open mass wc (right-nesting) while B halves parked a-mass wa when wa > 0 (left-nesting). -/
theorem D_B_not_interchangeable :
    centroidC [.D, .B] = ⟨1, 1, 2, 4⟩ ∧
    centroidC [.B, .D] = ⟨2, 1, 1, 4⟩ ∧
    centroidC [.D, .D] = ⟨2, 1, 1, 4⟩ ∧
    centroidC [.D, .B] ≠ centroidC [.B, .D] ∧
    centroidC [.D, .B] ≠ centroidC [.D, .D] := by
  decide +kernel

/-- General obstruction: NO semantics in which D and B are interchangeable (rewriting B ↦ D
leaves f unchanged) can match gfy's Coupling table on both [D, B] and [B, D]. -/
theorem no_interchangeable_matches_coupling (f : List Op → Weight3)
    (hswap : ∀ w, f w = f (w.map fun o => if o = .B then .D else o)) :
    ¬ (f [.D, .B] = dyadicCentroidOfWire [.D, .B] ∧ f [.B, .D] = dyadicCentroidOfWire [.B, .D]) := by
  rintro ⟨h1, h2⟩
  have e1 := hswap [.D, .B]
  have e2 := hswap [.B, .D]
  have eq : f [.D, .B] = f [.B, .D] := e1.trans e2.symm
  rw [h1, h2] at eq
  exact absurd eq (by decide)

/-! ## 5. The Wire domain recomputed under Coupling semantics -/

namespace WireC
open DeterminationMap.Wire (Hist ratioOf)
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)

def chainC : Hist → List Kind := chainOfC

theorem arrow_history_trajectory : Det history trajectory := DeterminationMap.Wire.arrow_history_trajectory
theorem arrow_trajectory_history : Det trajectory history := DeterminationMap.Wire.arrow_trajectory_history
theorem arrow_history_bits : Det history bits := DeterminationMap.Wire.arrow_history_bits
theorem arrow_bits_history : Det bits history := DeterminationMap.Wire.arrow_bits_history
theorem arrow_trajectory_tail : Det trajectory tail := DeterminationMap.Wire.arrow_trajectory_tail
theorem arrow_trajectory_endpoint : Det trajectory endpoint := DeterminationMap.Wire.arrow_trajectory_endpoint
theorem arrow_endpoint_counts : Det endpoint counts := DeterminationMap.Wire.arrow_endpoint_counts
theorem arrow_counts_endpoint : Det counts endpoint := DeterminationMap.Wire.arrow_counts_endpoint
theorem arrow_counts_len : Det counts len := DeterminationMap.Wire.arrow_counts_len
theorem arrow_history_head : Det history head := DeterminationMap.Wire.arrow_history_head
theorem arrow_head_startsD : Det head startsD := DeterminationMap.Wire.arrow_head_startsD
theorem arrow_counts_numD : Det counts numD := DeterminationMap.Wire.arrow_counts_numD
theorem arrow_counts_numT : Det counts numT := DeterminationMap.Wire.arrow_counts_numT
theorem arrow_numD_hasD : Det numD hasD := DeterminationMap.Wire.arrow_numD_hasD
theorem arrow_history_splits : Det history splits := DeterminationMap.Wire.arrow_history_splits
theorem arrow_splits_numD : Det splits numD := DeterminationMap.Wire.arrow_splits_numD
theorem arrow_splits_numT : Det splits numT := DeterminationMap.Wire.arrow_splits_numT
theorem arrow_counts_splitGain : Det counts splitGain := DeterminationMap.Wire.arrow_counts_splitGain
theorem arrow_splits_splitGain : Det splits splitGain := DeterminationMap.Wire.arrow_splits_splitGain
theorem arrow_history_chainC : Det history chainC := det_of_comp chainOfC fun _ => rfl
theorem arrow_chainC_centroidC : Det chainC centroidC := det_of_comp centroidOfChainC fun _ => rfl
theorem arrow_centroidC_ownerC : Det centroidC ownerC := det_of_comp ownerFromCentroid fun _ => ownerFromCentroid_eq_C _
theorem arrow_centroidC_ratioC : Det centroidC ratioC := det_of_comp ratioOf fun _ => rfl
theorem arrow_history_viewsC : Det history viewsC := det_of_comp DetMapCoupling.viewsC fun _ => rfl
theorem arrow_viewsC_ratioC : Det viewsC ratioC := det_of_comp Prod.fst fun _ => rfl
theorem arrow_viewsC_ownerC : Det viewsC ownerC := det_of_comp (fun v => DetMapGeneral.ownerOfFlag v.2.1) ownerOfFlag_eq_C
theorem arrow_viewsC_hasD : Det viewsC hasD := det_of_comp (fun v => v.2.2) fun _ => rfl

theorem sep_endpoint_ownerC : endpoint ([.T, .R]) = endpoint ([.R, .T]) ∧ ownerC ([.T, .R]) ≠ ownerC ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_hasD : chainC ([]) = chainC ([.D, .R]) ∧ hasD ([]) ≠ hasD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_hasD : head ([.T]) = head ([.T, .D]) ∧ hasD ([.T]) ≠ hasD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_len : splits ([]) = splits ([.B]) ∧ len ([]) ≠ len ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_startsD : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ startsD ([.D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_numT : viewsC ([.T]) = viewsC ([.T, .T]) ∧ numT ([.T]) ≠ numT ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_hasD : tail ([]) = tail ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ratioC : splits ([.T]) = splits ([.T, .R]) ∧ ratioC ([.T]) ≠ ratioC ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_startsD : chainC ([]) = chainC ([.D, .R]) ∧ startsD ([]) ≠ startsD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_tail : endpoint ([.D, .D, .T]) = endpoint ([.D, .T, .D]) ∧ tail ([.D, .D, .T]) ≠ tail ([.D, .T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_splits : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ splits ([.D, .T]) ≠ splits ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_ownerC : head ([.D]) = head ([.D, .T]) ∧ ownerC ([.D]) ≠ ownerC ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_centroidC : viewsC ([]) = viewsC ([.B]) ∧ centroidC ([]) ≠ centroidC ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_hasD : len ([.D]) = len ([.T]) ∧ hasD ([.D]) ≠ hasD ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_splitGain : viewsC ([.T]) = viewsC ([.T, .T]) ∧ splitGain ([.T]) ≠ splitGain ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_tail : chainC ([]) = chainC ([.D, .R]) ∧ tail ([]) ≠ tail ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_len : chainC ([]) = chainC ([.R]) ∧ len ([]) ≠ len ([.R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_ownerC : tail ([]) = tail ([.T]) ∧ ownerC ([]) ≠ ownerC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_ratioC : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ ratioC ([.D, .T]) ≠ ratioC ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_startsD : tail ([]) = tail ([.D]) ∧ startsD ([]) ≠ startsD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_tail : head ([.D]) = head ([.D, .D]) ∧ tail ([.D]) ≠ tail ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_len : head ([.D]) = head ([.D, .D]) ∧ len ([.D]) ≠ len ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_ratioC : head ([.D]) = head ([.D, .D]) ∧ ratioC ([.D]) ≠ ratioC ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_numT : head ([.D]) = head ([.D, .T]) ∧ numT ([.D]) ≠ numT ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_splitGain : head ([.D]) = head ([.D, .D]) ∧ splitGain ([.D]) ≠ splitGain ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT ([]) = numT ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_startsD : splits ([.D]) = splits ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splitGain_hasD : splitGain ([.T]) = splitGain ([.D, .D]) ∧ hasD ([.T]) ≠ hasD ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_startsD : viewsC ([.D, .D]) = viewsC ([.B, .D]) ∧ startsD ([.D, .D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_numD : viewsC ([.D, .D]) = viewsC ([.B, .D]) ∧ numD ([.D, .D]) ≠ numD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_numT : chainC ([]) = chainC ([.T, .R]) ∧ numT ([]) ≠ numT ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_splitGain : chainC ([]) = chainC ([.D, .R]) ∧ splitGain ([]) ≠ splitGain ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_len : tail ([]) = tail ([.D]) ∧ len ([]) ≠ len ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_ratioC : tail ([]) = tail ([.T]) ∧ ratioC ([]) ≠ ratioC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_numT : tail ([]) = tail ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_splitGain : tail ([]) = tail ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_numT : len ([.D]) = len ([.T]) ∧ numT ([.D]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_splitGain : len ([.D]) = len ([.T]) ∧ splitGain ([.D]) ≠ splitGain ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_chainC : centroidC ([.D]) = centroidC ([.B]) ∧ chainC ([.D]) ≠ chainC ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ownerC_ratioC : ownerC ([]) = ownerC ([.D, .D]) ∧ ratioC ([]) ≠ ratioC ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioC_ownerC : ratioC ([.T]) = ratioC ([.D, .D]) ∧ ownerC ([.T]) ≠ ownerC ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_startsD_head : startsD ([]) = startsD ([.T]) ∧ head ([]) ≠ head ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_numT : numD ([]) = numD ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_splitGain : numD ([]) = numD ([.T]) ∧ splitGain ([]) ≠ splitGain ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_splitGain : numT ([]) = numT ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_tail : splits ([.D]) = splits ([.D, .B]) ∧ tail ([.D]) ≠ tail ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ownerC : splits ([.T]) = splits ([.T, .R]) ∧ ownerC ([.T]) ≠ ownerC ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splitGain_numT : splitGain ([.T]) = splitGain ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_tail : viewsC ([.D]) = viewsC ([.D, .B]) ∧ tail ([.D]) ≠ tail ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsC_len : viewsC ([]) = viewsC ([.B]) ∧ len ([]) ≠ len ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroidC, node ownerC, node ratioC, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node viewsC, node chainC].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_trajectory, arrow_trajectory_history, arrow_history_bits, arrow_bits_history, arrow_trajectory_tail, arrow_trajectory_endpoint, arrow_endpoint_counts, arrow_counts_endpoint, arrow_counts_len, arrow_history_head, arrow_head_startsD, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_numD, arrow_splits_numT, arrow_counts_splitGain, arrow_splits_splitGain, arrow_history_chainC, arrow_chainC_centroidC, arrow_centroidC_ownerC, arrow_centroidC_ratioC, arrow_history_viewsC, arrow_viewsC_ratioC, arrow_viewsC_ownerC, arrow_viewsC_hasD⟩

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
  ⟨17, 7, [], [.B]⟩,
  ⟨6, 14, [.D], [.T]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨18, 3, [], [.D, .R]⟩,
  ⟨18, 6, [], [.R]⟩,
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
  ⟨17, 11, [.D, .D], [.B, .D]⟩,
  ⟨17, 12, [.D, .D], [.B, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨6, 16, [.D], [.T]⟩,
  ⟨7, 18, [.D], [.B]⟩,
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
  ⟨17, 6, [], [.B]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_endpoint_ownerC, sep_chainC_hasD, sep_head_hasD, sep_splits_len, sep_endpoint_startsD, sep_viewsC_numT, sep_tail_hasD, sep_splits_ratioC, sep_chainC_startsD, sep_endpoint_tail, sep_endpoint_splits, sep_head_ownerC, sep_viewsC_centroidC, sep_len_hasD, sep_viewsC_splitGain, sep_chainC_tail, sep_chainC_len, sep_tail_ownerC, sep_endpoint_ratioC, sep_tail_startsD, sep_head_tail, sep_head_len, sep_head_ratioC, sep_head_numT, sep_head_splitGain, sep_numT_hasD, sep_splits_startsD, sep_splitGain_hasD, sep_viewsC_startsD, sep_viewsC_numD, sep_chainC_numT, sep_chainC_splitGain, sep_tail_len, sep_tail_ratioC, sep_tail_numT, sep_tail_splitGain, sep_len_numT, sep_len_splitGain, sep_centroidC_chainC, sep_ownerC_ratioC, sep_ratioC_ownerC, sep_startsD_head, sep_numD_numT, sep_numD_splitGain, sep_numT_splitGain, sep_splits_tail, sep_splits_ownerC, sep_splitGain_numT, sep_viewsC_tail, sep_viewsC_len⟩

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
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 19)) := [
  [0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 1, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 4, 4, 5, 5, 5, 4, 5, 4, 4],
  [5, 5, 5, 5, 4, 5, 6, 5, 5, 5, 5, 5, 12, 13, 12, 5, 16, 5, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10, 10, 10, 10],
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 12, 12, 12, 12],
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
  [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 12, 13, 12, 15, 16, 15, 15],
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16],
  [17, 17, 17, 17, 17, 17, 17, 17, 8, 9, 17, 17, 17, 17, 14, 17, 17, 17, 17],
  [18, 18, 18, 18, 18, 18, 18, 7, 7, 7, 18, 18, 18, 18, 18, 18, 18, 18, 18]]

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
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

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
  [1, 1, 1, 15, 1, 1, 16, 0, 0, 0, 8, 8, 1, 30, 1, 1, 31, 1, 0]]

def matrix (i j : Fin 19) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j

/-! ### Key questions under Coupling semantics -/

theorem trajectory_not_join : ¬ IsJoin trajectory centroidC ownerC := fun h =>
  not_det_of_pair (A := both centroidC ownerC) (B := trajectory) [.T] [.D, .D, .T]
    (by decide +kernel) (by decide) h.2

theorem centroid_is_join : IsJoin centroidC centroidC ownerC :=
  ⟨(det_both_iff _ _ _).2 ⟨det_refl _, arrow_centroidC_ownerC⟩, det_of_comp Prod.fst fun _ => rfl⟩

theorem centroid_det_owner : Det centroidC ownerC := arrow_centroidC_ownerC

theorem owner_not_det_centroid : ¬ Det ownerC centroidC :=
  not_det_of_pair [.D] [.D, .B] (by decide +kernel) (by decide +kernel)

theorem counts_not_det_owner : ¬ Det counts ownerC :=
  not_det_of_pair [.T, .R] [.R, .T] (by decide) (by decide +kernel)

theorem counts_not_det_owner_legal :
    legalC [.T, .D, .R] = true ∧ legalC [.D, .T, .R] = true ∧ ¬ Det counts ownerC :=
  ⟨by decide, by decide, not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide) (by decide +kernel)⟩

theorem ratio_not_det_owner : ¬ Det ratioC ownerC :=
  not_det_of_pair [.B, .D] [.T] (by decide +kernel) (by decide +kernel)

/-- Unlike DetMapGeneral (where centroidG [D, B] = centroidG [B, D]), under Coupling semantics
centroidC DOES determine history on gfy's three Coupling witness words. -/
theorem centroid_det_history_on_witnesses :
    Det (fun i : Fin 3 => centroidC (ClassicalShadowsBridge.gfyHist i))
      ClassicalShadowsBridge.gfyHist := by
  intro i j hij
  revert i j hij; decide +kernel

theorem counts_centroid_not_history : ¬ Det (both counts centroidC) history :=
  not_det_of_pair [.D, .D, .B] [.D, .B, .D] (by decide +kernel) (by decide)

theorem centroidC_not_det_centroidG : ¬ Det centroidC centroidG :=
  not_det_of_pair [.B, .D] [.D, .D] (by decide +kernel) (by decide +kernel)

theorem centroidG_not_det_centroidC : ¬ Det centroidG centroidC :=
  not_det_of_pair [.D, .B] [.B, .D] (by decide +kernel) (by decide +kernel)

end WireC

namespace LegalC
abbrev W := {w : List Op // legalC w = true}

def history : W → List Op := fun w => DeterminationMap.Wire.history w.1
def counts : W → Vec4 := fun w => DeterminationMap.Wire.counts w.1
def numD : W → ℤ := fun w => DeterminationMap.Wire.numD w.1
def numT : W → ℤ := fun w => DeterminationMap.Wire.numT w.1
def hasD : W → Bool := fun w => DeterminationMap.Wire.hasD w.1
def splits : W → List Op := fun w => DeterminationMap.Wire.splits w.1
def chainC : W → List Kind := fun w => chainOfC w.1
def centroidC : W → Weight3 := fun w => DetMapCoupling.centroidC w.1
def ownerC : W → TernaryOwner := fun w => DetMapCoupling.ownerC w.1
def ratioC : W → Bool := fun w => DetMapCoupling.ratioC w.1

theorem arrow_history_counts : Det history counts := det_of_comp countVec fun _ => rfl
theorem arrow_counts_numD : Det counts numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numD
theorem arrow_counts_numT : Det counts numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numT
theorem arrow_numD_hasD : Det numD hasD := det_restrict Subtype.val DeterminationMap.Wire.arrow_numD_hasD
theorem arrow_history_splits : Det history splits := det_of_comp DeterminationMap.Wire.splitsOf fun _ => rfl
theorem arrow_splits_numD : Det splits numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numD
theorem arrow_splits_numT : Det splits numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numT
theorem arrow_history_chainC : Det history chainC := det_of_comp chainOfC fun _ => rfl
theorem arrow_chainC_centroidC : Det chainC centroidC := det_of_comp centroidOfChainC fun _ => rfl
theorem arrow_centroidC_ownerC : Det centroidC ownerC := det_of_comp ownerFromCentroid fun w => ownerFromCentroid_eq_C _
theorem arrow_centroidC_ratioC : Det centroidC ratioC := det_of_comp DeterminationMap.Wire.ratioOf fun _ => rfl

theorem sep_chainC_hasD : chainC (⟨[], by decide⟩) = chainC (⟨[.D, .R], by decide⟩) ∧ hasD (⟨[], by decide⟩) ≠ hasD (⟨[.D, .R], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_ownerC : counts (⟨[.D, .T, .R], by decide⟩) = counts (⟨[.D, .R, .T], by decide⟩) ∧ ownerC (⟨[.D, .T, .R], by decide⟩) ≠ ownerC (⟨[.D, .R, .T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ratioC : splits (⟨[.T], by decide⟩) = splits (⟨[.T, .R], by decide⟩) ∧ ratioC (⟨[.T], by decide⟩) ≠ ratioC (⟨[.T, .R], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_numT : numD (⟨[], by decide⟩) = numD (⟨[.T], by decide⟩) ∧ numT (⟨[], by decide⟩) ≠ numT (⟨[.T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT (⟨[], by decide⟩) = numT (⟨[.D], by decide⟩) ∧ hasD (⟨[], by decide⟩) ≠ hasD (⟨[.D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chainC_numT : chainC (⟨[], by decide⟩) = chainC (⟨[.T, .R], by decide⟩) ∧ numT (⟨[], by decide⟩) ≠ numT (⟨[.T, .R], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_chainC : centroidC (⟨[.D], by decide⟩) = centroidC (⟨[.B], by decide⟩) ∧ chainC (⟨[.D], by decide⟩) ≠ chainC (⟨[.B], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ownerC_ratioC : ownerC (⟨[], by decide⟩) = ownerC (⟨[.D, .D], by decide⟩) ∧ ratioC (⟨[], by decide⟩) ≠ ratioC (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioC_ownerC : ratioC (⟨[.T], by decide⟩) = ratioC (⟨[.D, .D], by decide⟩) ∧ ownerC (⟨[.T], by decide⟩) ≠ ownerC (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_splits : counts (⟨[.D, .T], by decide⟩) = counts (⟨[.T, .D], by decide⟩) ∧ splits (⟨[.D, .T], by decide⟩) ≠ splits (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_ratioC : counts (⟨[.D, .T], by decide⟩) = counts (⟨[.T, .D], by decide⟩) ∧ ratioC (⟨[.D, .T], by decide⟩) ≠ ratioC (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_hasD_numD : hasD (⟨[.D], by decide⟩) = hasD (⟨[.D, .D], by decide⟩) ∧ numD (⟨[.D], by decide⟩) ≠ numD (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_counts : splits (⟨[], by decide⟩) = splits (⟨[.B], by decide⟩) ∧ counts (⟨[], by decide⟩) ≠ counts (⟨[.B], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ownerC : splits (⟨[.T], by decide⟩) = splits (⟨[.T, .R], by decide⟩) ∧ ownerC (⟨[.T], by decide⟩) ≠ ownerC (⟨[.T, .R], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 10) : Node (W) :=
  [node history, node counts, node numD, node numT, node hasD, node splits, node chainC, node centroidC, node ownerC, node ratioC].getD i (node history)

def edges : List (Fin 10 × Fin 10) := [(0, 1), (1, 2), (1, 3), (2, 4), (0, 5), (5, 2), (5, 3), (0, 6), (6, 7), (7, 8), (7, 9)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_counts, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_numD, arrow_splits_numT, arrow_history_chainC, arrow_chainC_centroidC, arrow_centroidC_ownerC, arrow_centroidC_ratioC⟩

def seps : List (Sep (W) 10) := [
  ⟨6, 4, ⟨[], by decide⟩, ⟨[.D, .R], by decide⟩⟩,
  ⟨1, 8, ⟨[.D, .T, .R], by decide⟩, ⟨[.D, .R, .T], by decide⟩⟩,
  ⟨5, 9, ⟨[.T], by decide⟩, ⟨[.T, .R], by decide⟩⟩,
  ⟨2, 3, ⟨[], by decide⟩, ⟨[.T], by decide⟩⟩,
  ⟨3, 4, ⟨[], by decide⟩, ⟨[.D], by decide⟩⟩,
  ⟨6, 3, ⟨[], by decide⟩, ⟨[.T, .R], by decide⟩⟩,
  ⟨7, 6, ⟨[.D], by decide⟩, ⟨[.B], by decide⟩⟩,
  ⟨8, 9, ⟨[], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨9, 8, ⟨[.T], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨1, 5, ⟨[.D, .T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨1, 9, ⟨[.D, .T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨4, 2, ⟨[.D], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨5, 1, ⟨[], by decide⟩, ⟨[.B], by decide⟩⟩,
  ⟨5, 8, ⟨[.T], by decide⟩, ⟨[.T, .R], by decide⟩⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_chainC_hasD, sep_counts_ownerC, sep_splits_ratioC, sep_numD_numT, sep_numT_hasD, sep_chainC_numT, sep_centroidC_chainC, sep_ownerC_ratioC, sep_ratioC_ownerC, sep_counts_splits, sep_counts_ratioC, sep_hasD_numD, sep_splits_counts, sep_splits_ownerC⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, true, true, false, false, false, false],
  [false, false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 10)) := [
  [0, 1, 1, 1, 1, 5, 6, 6, 6, 6],
  [1, 1, 2, 3, 2, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [5, 5, 2, 3, 2, 5, 5, 5, 5, 5],
  [6, 6, 6, 6, 6, 6, 6, 7, 7, 7],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1, 2, 3, 3],
  [0, 0, 1, 1, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 9, 1, 1, 1, 10],
  [1, 3, 0, 3, 0, 3, 1, 1, 1, 2],
  [1, 4, 4, 0, 4, 4, 1, 1, 1, 2],
  [1, 3, 11, 3, 0, 3, 1, 1, 1, 2],
  [2, 12, 0, 0, 0, 0, 2, 2, 13, 2],
  [0, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 5, 0, 0, 6, 0, 0, 0],
  [0, 0, 0, 5, 0, 0, 6, 7, 0, 7],
  [0, 0, 0, 5, 0, 0, 6, 8, 8, 0]]

def matrix (i j : Fin 10) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 10) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end LegalC

namespace SplitC
abbrev W := {w : List Op // onlySplits w = true}

def history : W → List Op := fun w => DeterminationMap.Wire.history w.1
def counts : W → Vec4 := fun w => DeterminationMap.Wire.counts w.1
def numD : W → ℤ := fun w => DeterminationMap.Wire.numD w.1
def numT : W → ℤ := fun w => DeterminationMap.Wire.numT w.1
def hasD : W → Bool := fun w => DeterminationMap.Wire.hasD w.1
def splits : W → List Op := fun w => DeterminationMap.Wire.splits w.1
def chainC : W → List Kind := fun w => chainOfC w.1
def centroidC : W → Weight3 := fun w => DetMapCoupling.centroidC w.1
def ownerC : W → TernaryOwner := fun w => DetMapCoupling.ownerC w.1
def ratioC : W → Bool := fun w => DetMapCoupling.ratioC w.1

def opOfKind : Kind → Op
  | .D => .D
  | .B => .B
  | .T => .T

theorem opOfKind_kindOfNoR (o : Op) (h : o ≠ .R) : opOfKind (kindOfNoR o) = o := by
  cases o <;> simp_all [opOfKind, kindOfNoR]

theorem map_opOfKind_kindOfNoR (w : List Op) (h : noR w = true) :
    (w.map kindOfNoR).map opOfKind = w := by
  induction w with
  | nil => rfl
  | cons o r ih =>
    simp only [noR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [opOfKind_kindOfNoR o h.1, ih h.2]

theorem onlySplits_noR (w : List Op) (h : onlySplits w = true) : noR w = true := by
  simp only [noR, List.all_eq_true, decide_eq_true_eq]
  intro o ho
  simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
  rcases h o ho with rfl | rfl <;> decide

theorem arrow_history_counts : Det history counts := det_of_comp countVec fun _ => rfl
theorem arrow_counts_numD : Det counts numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numD
theorem arrow_counts_numT : Det counts numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numT
theorem arrow_numD_hasD : Det numD hasD := det_restrict Subtype.val DeterminationMap.Wire.arrow_numD_hasD
theorem arrow_history_splits : Det history splits := det_of_comp DeterminationMap.Wire.splitsOf fun _ => rfl
theorem arrow_splits_history : Det splits history := by
  refine det_of_comp id fun w => ?_
  change DeterminationMap.Wire.splitsOf w.1 = w.1
  have h := w.2
  simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
  exact List.filter_eq_self.mpr fun o ho => by simp [h o ho]
theorem arrow_history_chainC : Det history chainC := det_of_comp chainOfC fun _ => rfl
theorem arrow_chainC_history : Det chainC history := by
  refine det_of_comp (List.map opOfKind) fun w => ?_
  have hnr := onlySplits_noR w.1 w.2
  simp only [chainC, history, DeterminationMap.Wire.history, chainOfC_noR w.1 hnr]
  exact map_opOfKind_kindOfNoR w.1 hnr
theorem arrow_chainC_centroidC : Det chainC centroidC := det_of_comp centroidOfChainC fun _ => rfl
theorem arrow_centroidC_ownerC : Det centroidC ownerC := det_of_comp ownerFromCentroid fun w => ownerFromCentroid_eq_C _
theorem arrow_centroidC_ratioC : Det centroidC ratioC := det_of_comp DeterminationMap.Wire.ratioOf fun _ => rfl
theorem arrow_numT_ownerC : Det numT ownerC := by
  refine det_of_comp (fun n : ℤ => if 0 < n then TernaryOwner.exactThirds 2 1 0 else .none) fun w => ?_
  have hnoB : .B ∉ w.1 := fun m => by
    have h := w.2; simp only [onlySplits, List.all_eq_true, decide_eq_true_eq] at h
    rcases h .B m with e | e <;> cases e
  have h := (agree_noB w.1 hnoB).2
  change (if 0 < (countVec w.1).t then TernaryOwner.exactThirds 2 1 0 else .none) = ownerC w
  rw [ownerC, h]
  exact DetMapGeneral.owner_of_splits w.1 w.2

theorem sep_counts_ratioC : counts (⟨[.D, .T], by decide⟩) = counts (⟨[.T, .D], by decide⟩) ∧ ratioC (⟨[.D, .T], by decide⟩) ≠ ratioC (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_hasD : centroidC (⟨[.T], by decide⟩) = centroidC (⟨[.T, .D], by decide⟩) ∧ hasD (⟨[.T], by decide⟩) ≠ hasD (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_ownerC : numD (⟨[], by decide⟩) = numD (⟨[.T], by decide⟩) ∧ ownerC (⟨[], by decide⟩) ≠ ownerC (⟨[.T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT (⟨[], by decide⟩) = numT (⟨[.D], by decide⟩) ∧ hasD (⟨[], by decide⟩) ≠ hasD (⟨[.D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_numT : centroidC (⟨[.T], by decide⟩) = centroidC (⟨[.T, .T], by decide⟩) ∧ numT (⟨[.T], by decide⟩) ≠ numT (⟨[.T, .T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioC_ownerC : ratioC (⟨[.T], by decide⟩) = ratioC (⟨[.D, .D], by decide⟩) ∧ ownerC (⟨[.T], by decide⟩) ≠ ownerC (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_hasD_numD : hasD (⟨[.D], by decide⟩) = hasD (⟨[.D, .D], by decide⟩) ∧ numD (⟨[.D], by decide⟩) ≠ numD (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 10) : Node (W) :=
  [node history, node counts, node numD, node numT, node hasD, node splits, node chainC, node centroidC, node ownerC, node ratioC].getD i (node history)

def edges : List (Fin 10 × Fin 10) := [(0, 1), (1, 2), (1, 3), (2, 4), (0, 5), (5, 0), (0, 6), (6, 0), (6, 7), (7, 8), (7, 9), (3, 8)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_counts, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_history, arrow_history_chainC, arrow_chainC_history, arrow_chainC_centroidC, arrow_centroidC_ownerC, arrow_centroidC_ratioC, arrow_numT_ownerC⟩

def seps : List (Sep (W) 10) := [
  ⟨1, 9, ⟨[.D, .T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨7, 4, ⟨[.T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨2, 8, ⟨[], by decide⟩, ⟨[.T], by decide⟩⟩,
  ⟨3, 4, ⟨[], by decide⟩, ⟨[.D], by decide⟩⟩,
  ⟨7, 3, ⟨[.T], by decide⟩, ⟨[.T, .T], by decide⟩⟩,
  ⟨9, 8, ⟨[.T], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨4, 2, ⟨[.D], by decide⟩, ⟨[.D, .D], by decide⟩⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_ratioC, sep_centroidC_hasD, sep_numD_ownerC, sep_numT_hasD, sep_centroidC_numT, sep_ratioC_ownerC, sep_hasD_numD⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, true, false],
  [false, false, false, false, true, false, false, false, false, false],
  [true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 10)) := [
  [0, 1, 1, 1, 1, 5, 6, 6, 1, 6],
  [1, 1, 2, 3, 2, 1, 1, 1, 3, 1],
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 8, 3],
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 6, 7, 7, 7],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1, 2, 3, 3],
  [0, 0, 1, 1, 2, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 3, 4, 0, 2, 3, 4, 4],
  [1, 2, 3, 3, 4, 2, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 2, 0],
  [0, 3, 3, 0, 3, 0, 0, 0, 0, 0],
  [0, 2, 6, 2, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 4, 1, 1, 1, 0, 0, 0],
  [0, 1, 1, 4, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 4, 1, 1, 1, 5, 5, 0]]

def matrix (i j : Fin 10) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 10) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end SplitC

namespace NoRC
abbrev W := {w : List Op // noR w = true}

def history : W → List Op := fun w => DeterminationMap.Wire.history w.1
def counts : W → Vec4 := fun w => DeterminationMap.Wire.counts w.1
def numD : W → ℤ := fun w => DeterminationMap.Wire.numD w.1
def numT : W → ℤ := fun w => DeterminationMap.Wire.numT w.1
def hasD : W → Bool := fun w => DeterminationMap.Wire.hasD w.1
def splits : W → List Op := fun w => DeterminationMap.Wire.splits w.1
def chainC : W → List Kind := fun w => chainOfC w.1
def centroidC : W → Weight3 := fun w => DetMapCoupling.centroidC w.1
def ownerC : W → TernaryOwner := fun w => DetMapCoupling.ownerC w.1
def ratioC : W → Bool := fun w => DetMapCoupling.ratioC w.1

theorem arrow_history_counts : Det history counts := det_of_comp countVec fun _ => rfl
theorem arrow_counts_numD : Det counts numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numD
theorem arrow_counts_numT : Det counts numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numT
theorem arrow_numD_hasD : Det numD hasD := det_restrict Subtype.val DeterminationMap.Wire.arrow_numD_hasD
theorem arrow_history_splits : Det history splits := det_of_comp DeterminationMap.Wire.splitsOf fun _ => rfl
theorem arrow_splits_numD : Det splits numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numD
theorem arrow_splits_numT : Det splits numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numT
theorem arrow_history_chainC : Det history chainC := det_of_comp chainOfC fun _ => rfl
theorem arrow_chainC_history : Det chainC history := by
  refine det_of_comp (List.map SplitC.opOfKind) fun w => ?_
  simp only [chainC, history, DeterminationMap.Wire.history, chainOfC_noR w.1 w.2]
  exact SplitC.map_opOfKind_kindOfNoR w.1 w.2
theorem arrow_chainC_centroidC : Det chainC centroidC := det_of_comp centroidOfChainC fun _ => rfl
theorem arrow_centroidC_ownerC : Det centroidC ownerC := det_of_comp ownerFromCentroid fun w => ownerFromCentroid_eq_C _
theorem arrow_centroidC_ratioC : Det centroidC ratioC := det_of_comp DeterminationMap.Wire.ratioOf fun _ => rfl
theorem arrow_numT_ownerC : Det numT ownerC := by
  refine det_of_comp (fun n : ℤ => if 0 < n then TernaryOwner.exactThirds 2 1 0 else .none) fun w => ?_
  have hnr := w.2
  simp only [ownerC, DetMapCoupling.ownerC, ownerOfChainC, chainOfC_noR w.1 hnr, numT,
    DeterminationMap.Wire.numT]
  have hm : (.T ∈ w.1.map kindOfNoR) ↔ (.T ∈ w.1) := by
    simp only [noR, List.all_eq_true, decide_eq_true_eq] at hnr
    constructor
    · intro m
      obtain ⟨o, ho, eo⟩ := List.mem_map.mp m
      have hne := hnr o ho
      cases o <;> simp_all [kindOfNoR]
    · intro m
      exact List.mem_map.mpr ⟨.T, m, rfl⟩
  by_cases ht : .T ∈ w.1
  · have hpos : 0 < (countVec w.1).t := (DetMapGeneral.counts_t_pos w.1).2 ht
    simp [hpos, hm.mpr ht]
  · have hneg : ¬ 0 < (countVec w.1).t := fun c => ht ((DetMapGeneral.counts_t_pos w.1).1 c)
    simp [hneg, mt hm.mp ht]

theorem sep_counts_ratioC : counts (⟨[.D, .T], by decide⟩) = counts (⟨[.T, .D], by decide⟩) ∧ ratioC (⟨[.D, .T], by decide⟩) ≠ ratioC (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_hasD : centroidC (⟨[.D], by decide⟩) = centroidC (⟨[.B], by decide⟩) ∧ hasD (⟨[.D], by decide⟩) ≠ hasD (⟨[.B], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_ownerC : numD (⟨[], by decide⟩) = numD (⟨[.T], by decide⟩) ∧ ownerC (⟨[], by decide⟩) ≠ ownerC (⟨[.T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT (⟨[], by decide⟩) = numT (⟨[.D], by decide⟩) ∧ hasD (⟨[], by decide⟩) ≠ hasD (⟨[.D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ratioC : splits (⟨[.D], by decide⟩) = splits (⟨[.B, .D], by decide⟩) ∧ ratioC (⟨[.D], by decide⟩) ≠ ratioC (⟨[.B, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidC_numT : centroidC (⟨[.T], by decide⟩) = centroidC (⟨[.T, .T], by decide⟩) ∧ numT (⟨[.T], by decide⟩) ≠ numT (⟨[.T, .T], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioC_ownerC : ratioC (⟨[.T], by decide⟩) = ratioC (⟨[.D, .D], by decide⟩) ∧ ownerC (⟨[.T], by decide⟩) ≠ ownerC (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_splits : counts (⟨[.D, .T], by decide⟩) = counts (⟨[.T, .D], by decide⟩) ∧ splits (⟨[.D, .T], by decide⟩) ≠ splits (⟨[.T, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_hasD_numD : hasD (⟨[.D], by decide⟩) = hasD (⟨[.D, .D], by decide⟩) ∧ numD (⟨[.D], by decide⟩) ≠ numD (⟨[.D, .D], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_counts : splits (⟨[], by decide⟩) = splits (⟨[.B], by decide⟩) ∧ counts (⟨[], by decide⟩) ≠ counts (⟨[.B], by decide⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 10) : Node (W) :=
  [node history, node counts, node numD, node numT, node hasD, node splits, node chainC, node centroidC, node ownerC, node ratioC].getD i (node history)

def edges : List (Fin 10 × Fin 10) := [(0, 1), (1, 2), (1, 3), (2, 4), (0, 5), (5, 2), (5, 3), (0, 6), (6, 0), (6, 7), (7, 8), (7, 9), (3, 8)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_counts, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_numD, arrow_splits_numT, arrow_history_chainC, arrow_chainC_history, arrow_chainC_centroidC, arrow_centroidC_ownerC, arrow_centroidC_ratioC, arrow_numT_ownerC⟩

def seps : List (Sep (W) 10) := [
  ⟨1, 9, ⟨[.D, .T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨7, 4, ⟨[.D], by decide⟩, ⟨[.B], by decide⟩⟩,
  ⟨2, 8, ⟨[], by decide⟩, ⟨[.T], by decide⟩⟩,
  ⟨3, 4, ⟨[], by decide⟩, ⟨[.D], by decide⟩⟩,
  ⟨5, 9, ⟨[.D], by decide⟩, ⟨[.B, .D], by decide⟩⟩,
  ⟨7, 3, ⟨[.T], by decide⟩, ⟨[.T, .T], by decide⟩⟩,
  ⟨9, 8, ⟨[.T], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨1, 5, ⟨[.D, .T], by decide⟩, ⟨[.T, .D], by decide⟩⟩,
  ⟨4, 2, ⟨[.D], by decide⟩, ⟨[.D, .D], by decide⟩⟩,
  ⟨5, 1, ⟨[], by decide⟩, ⟨[.B], by decide⟩⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_ratioC, sep_centroidC_hasD, sep_numD_ownerC, sep_numT_hasD, sep_splits_ratioC, sep_centroidC_numT, sep_ratioC_ownerC, sep_counts_splits, sep_hasD_numD, sep_splits_counts⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, true, false],
  [false, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, true, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 10)) := [
  [0, 1, 1, 1, 1, 5, 6, 6, 1, 6],
  [1, 1, 2, 3, 2, 1, 1, 1, 3, 1],
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 8, 3],
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [5, 5, 2, 3, 2, 5, 5, 5, 3, 5],
  [0, 0, 0, 0, 0, 0, 6, 7, 7, 7],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1, 2, 3, 3],
  [0, 0, 1, 1, 2, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 2, 0, 0, 0, 2, 0],
  [1, 2, 3, 3, 4, 2, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 7, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 2, 0, 0, 2, 0],
  [0, 3, 3, 0, 3, 3, 0, 0, 0, 0],
  [0, 2, 8, 2, 0, 2, 0, 0, 2, 0],
  [4, 9, 0, 0, 0, 0, 4, 4, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 5, 1, 1, 1, 0, 0, 0],
  [0, 1, 1, 5, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 5, 1, 1, 1, 6, 6, 0]]

def matrix (i j : Fin 10) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 10) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


end NoRC

/-! ## 6. Exact cell-by-cell comparison certificates -/

/-- WireC and WireG have the exact same 19 × 19 determination matrix (0 changed cells out of 342). -/
def eqGeneralOK : Bool := (List.finRange 19).all fun i => (List.finRange 19).all fun j =>
  DetMapGeneral.WireG.matrix i j == WireC.matrix i j

theorem changed_vs_general (i j : Fin 19) :
    DetMapGeneral.WireG.matrix i j = WireC.matrix i j := by
  have h : eqGeneralOK = true := by decide +kernel
  simp only [eqGeneralOK, List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

/-- Relative to the original 18-node table version, WireC changes the exact same 2 cells as WireG:
(endpoint, owner) and (counts, owner) flip from arrow to non-arrow. -/
def changedVsTable : List (Fin 18 × Fin 18) := [(4, 8), (5, 8)]

def diffTableOK : Bool := (List.finRange 18).all fun i => (List.finRange 18).all fun j =>
  changedVsTable.contains (i, j) == (DeterminationMap.Wire.matrix i j != WireC.matrix i.castSucc j.castSucc)

theorem changed_vs_table (i j : Fin 18) :
    (i, j) ∈ changedVsTable ↔ DeterminationMap.Wire.matrix i j ≠ WireC.matrix i.castSucc j.castSucc := by
  have h : diffTableOK = true := by decide +kernel
  simp only [diffTableOK, List.all_eq_true, beq_iff_eq] at h
  have := h i (List.mem_finRange i) j (List.mem_finRange j)
  rw [← List.contains_iff_mem, this]; simp

/-- LegalC and LegalG have the exact same 10 × 10 determination matrix. -/
def eqLegalOK : Bool := (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
  DetMapGeneral.LegalG.matrix i j == LegalC.matrix i j

theorem changed_legal (i j : Fin 10) :
    DetMapGeneral.LegalG.matrix i j = LegalC.matrix i j := by
  have h : eqLegalOK = true := by decide +kernel
  simp only [eqLegalOK, List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

/-- SplitC and SplitG have the exact same 10 × 10 determination matrix. -/
def eqSplitOK : Bool := (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
  DetMapGeneral.SplitG.matrix i j == SplitC.matrix i j

theorem changed_split (i j : Fin 10) :
    DetMapGeneral.SplitG.matrix i j = SplitC.matrix i j := by
  have h : eqSplitOK = true := by decide +kernel
  simp only [eqSplitOK, List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

end DetMapCoupling
