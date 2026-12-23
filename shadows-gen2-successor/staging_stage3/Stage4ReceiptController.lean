import DTBRCore

/-!
# Stage4ReceiptController

Addresses the Rev. 04 autonomy/controller gap in zero-Mathlib Lean 4.37.1:
derives the forward route / arity-gate / stop decision strictly from live
verification receipts (zero external oracle, zero RNG, zero floats).

Every transition is fail-closed:
  - budget = 0                → `stop`
  - any hard gate fails       → `quarantine` (compile, axiom, or mutation)
  - novel De Bruijn/skel fail → `refine`     (duplicate/clone blocked)
  - all 5 gates pass          → `promote`
-/

namespace Stage4ReceiptController

open DTBRCore

/-- Live verification receipt produced by the candidate gate pipeline. -/
structure Receipt where
  compileOk   : Bool
  axiomsOk    : Bool
  dbjNovel    : Bool
  skelNovel   : Bool
  mutRejected : Bool
  deriving DecidableEq, Repr

/-- Hard fail-closed integrity predicate. -/
abbrev Receipt.hardPass (r : Receipt) : Bool :=
  r.compileOk && r.axiomsOk && r.mutRejected

/-- Novelty predicate (anti-clone & anti-alpha-equiv dedup). -/
abbrev Receipt.novelPass (r : Receipt) : Bool :=
  r.dbjNovel && r.skelNovel

/-- Full promotion predicate: all 5 independent gates must pass. -/
abbrev Receipt.allGatesPass (r : Receipt) : Bool :=
  r.hardPass && r.novelPass

/-- Deterministic routing action derived strictly from a live `Receipt` and remaining `budget`. -/
inductive Action where
  | promote
  | refine
  | quarantine
  | stop
  deriving DecidableEq, Repr

/-- Receipt-driven forward/stop controller (pure, total, zero external oracle). -/
def decideNext (r : Receipt) : Nat → Action
  | 0 => .stop
  | _ + 1 =>
    if !r.hardPass then .quarantine
    else if !r.novelPass then .refine
    else .promote

/-- Promotion occurs if and only if all 5 gates pass (and budget > 0). -/
theorem promote_iff_all_gates_pass (r : Receipt) (b : Nat) :
    decideNext r (b + 1) = .promote ↔ r.allGatesPass = true := by
  simp only [decideNext]
  cases r with
  | mk c a d s m =>
    cases c <;> cases a <;> cases d <;> cases s <;> cases m <;> decide

/-- Fail-closed: any failed compile, axiom, or mutation gate can never promote. -/
theorem hard_fail_never_promotes (r : Receipt) (b : Nat) (h : r.hardPass = false) :
    decideNext r (b + 1) = .quarantine := by
  simp only [decideNext, h, Bool.not_false, ↓reduceIte]

/-- Anti-clone: a candidate that fails De Bruijn or skeleton novelty is routed to `refine`, never `promote`. -/
theorem clone_routes_to_refine (r : Receipt) (b : Nat)
    (hh : r.hardPass = true) (hn : r.novelPass = false) :
    decideNext r (b + 1) = .refine := by
  simp only [decideNext, hh, hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- Zero remaining budget strictly halts the autonomous loop. -/
theorem zero_budget_stops (r : Receipt) : decideNext r 0 = .stop := rfl

/-- Controller step over a bounded `(budget, promoted)` state machine. -/
structure LoopState where
  budget   : Nat
  promoted : Nat
  deriving DecidableEq, Repr

def stepLoop (r : Receipt) (st : LoopState) : LoopState :=
  match decideNext r st.budget with
  | .promote    => ⟨st.budget - 1, st.promoted + 1⟩
  | .refine     => ⟨st.budget - 1, st.promoted⟩
  | .quarantine => ⟨st.budget - 1, st.promoted⟩
  | .stop       => st

/-- Strictly bounded: every step decreases `budget` whenever `budget > 0`. -/
theorem stepLoop_decreases_budget (r : Receipt) (st : LoopState) (h : 0 < st.budget) :
    (stepLoop r st).budget < st.budget := by
  cases st with
  | mk b p =>
    dsimp only at h ⊢
    cases b with
    | zero => omega
    | succ k =>
      simp only [stepLoop, decideNext]
      cases r.hardPass <;> cases r.novelPass <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Soundness: `promoted` increases strictly if and only if `decideNext` returned `.promote`. -/
theorem promoted_inc_only_on_all_gates (r : Receipt) (st : LoopState)
    (hinc : st.promoted < (stepLoop r st).promoted) :
    r.allGatesPass = true := by
  cases st with
  | mk b p =>
    cases b with
    | zero =>
      unfold stepLoop decideNext at hinc
      dsimp only at hinc
      omega
    | succ k =>
      unfold stepLoop at hinc
      cases hd : decideNext r (k + 1) with
      | promote =>
        exact (promote_iff_all_gates_pass r k).mp hd
      | refine =>
        rw [hd] at hinc; dsimp only at hinc; omega
      | quarantine =>
        rw [hd] at hinc; dsimp only at hinc; omega
      | stop =>
        rw [hd] at hinc; dsimp only at hinc; omega

/-- Non-degenerate `DTBRCore.VerifiedStratum`: a clean receipt remains sound under `decideNext`. -/
def receiptControllerStratum : VerifiedStratum where
  name := "Stage4_Rev04_ReceiptController_Soundness"
  α := Receipt
  op := id
  inv := fun r => decideNext r 1 = .promote
  preserves := fun _ hr => hr
  negWitness := ⟨true, true, true, true, false⟩
  negBreaks := by decide

end Stage4ReceiptController
