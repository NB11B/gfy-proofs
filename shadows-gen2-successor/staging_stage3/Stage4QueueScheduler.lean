import DTBRCore
import Stage4ReceiptController

/-!
# Stage4QueueScheduler

Lifts `Stage4ReceiptController.decideNext` from single-step routing to a
**multi-step bounded-budget queue scheduler** over `List Receipt` (zero
Mathlib, zero `sorry`, zero floats, zero RNG).

Kernel-verified invariants:
  1. `promoted_le_budget`:        `(runQueue b rs).promoted.length ≤ b`
  2. `no_hard_fail_in_promoted`:  `∀ r ∈ (runQueue b rs).promoted, r.hardPass = true`
  3. `all_promoted_pass_gates`:   `∀ r ∈ (runQueue b rs).promoted, r.allGatesPass = true`
  4. `zero_budget_promotes_none`: `(runQueue 0 rs).promoted = []`
  5. `partition_count_preserved`: `promoted + refined + quarantined + stopped = rs.length`
-/

namespace Stage4QueueScheduler

open Stage4ReceiptController

/-- Output buckets produced by running the bounded-budget receipt scheduler. -/
structure SchedResult where
  promoted    : List Receipt
  refined     : List Receipt
  quarantined : List Receipt
  stopped     : List Receipt
  remaining   : Nat
  deriving DecidableEq, Repr

/-- Deterministic, bounded-budget queue scheduler folding `decideNext` over `List Receipt`. -/
def runQueue : Nat → List Receipt → SchedResult
  | b, [] => ⟨[], [], [], [], b⟩
  | 0, rs => ⟨[], [], [], rs, 0⟩
  | b + 1, r :: rs =>
    match decideNext r (b + 1) with
    | .promote =>
      let res := runQueue b rs
      ⟨r :: res.promoted, res.refined, res.quarantined, res.stopped, res.remaining⟩
    | .refine =>
      let res := runQueue b rs
      ⟨res.promoted, r :: res.refined, res.quarantined, res.stopped, res.remaining⟩
    | .quarantine =>
      let res := runQueue b rs
      ⟨res.promoted, res.refined, r :: res.quarantined, res.stopped, res.remaining⟩
    | .stop =>
      ⟨[], [], [], r :: rs, b + 1⟩

/-- Zero budget never promotes a single receipt. -/
theorem zero_budget_promotes_none (rs : List Receipt) :
    (runQueue 0 rs).promoted = [] := by
  cases rs <;> rfl

/-- Boundedness: promoted count never exceeds the initial budget `b`. -/
theorem promoted_le_budget (b : Nat) (rs : List Receipt) :
    (runQueue b rs).promoted.length ≤ b := by
  induction rs generalizing b with
  | nil => simp only [runQueue, List.length_nil]; omega
  | cons r rest ih =>
    cases b with
    | zero => simp only [runQueue, List.length_nil]; omega
    | succ k =>
      simp only [runQueue]
      cases hd : decideNext r (k + 1) <;> simp only [List.length_cons, List.length_nil]
      · have := ih k; omega
      · have := ih k; omega
      · have := ih k; omega
      · omega

/-- Full soundness: every promoted receipt passed all 5 gates. -/
theorem all_promoted_pass_gates (b : Nat) (rs : List Receipt) :
    ∀ x ∈ (runQueue b rs).promoted, x.allGatesPass = true := by
  induction rs generalizing b with
  | nil => intro x hx; cases b <;> cases hx
  | cons r rest ih =>
    cases b with
    | zero => intro x hx; cases hx
    | succ k =>
      simp only [runQueue]
      cases hd : decideNext r (k + 1) <;> dsimp only
      · intro x hx
        rcases List.mem_cons.mp hx with hEq | hmem
        · rw [hEq]
          exact (promote_iff_all_gates_pass r k).mp hd
        · exact ih k x hmem
      · exact ih k
      · exact ih k
      · intro x hx; cases hx

/-- Fail-closed invariant: zero hard-failed/quarantined receipts ever enter `promoted`. -/
theorem no_hard_fail_in_promoted (b : Nat) (rs : List Receipt) :
    ∀ x ∈ (runQueue b rs).promoted, x.hardPass = true := by
  intro x hx
  have hall := all_promoted_pass_gates b rs x hx
  unfold Receipt.allGatesPass at hall
  cases hh : x.hardPass <;> simp_all

/-- Exact conservation of queue elements across all 4 output buckets. -/
theorem partition_count_preserved (b : Nat) (rs : List Receipt) :
    let res := runQueue b rs
    res.promoted.length + res.refined.length + res.quarantined.length + res.stopped.length = rs.length := by
  induction rs generalizing b with
  | nil => cases b <;> simp [runQueue]
  | cons r rest ih =>
    cases b with
    | zero => simp [runQueue]
    | succ k =>
      simp only [runQueue]
      have hi := ih k
      cases decideNext r (k + 1) <;> simp only [List.length_cons, List.length_nil] at hi ⊢ <;> omega

end Stage4QueueScheduler
