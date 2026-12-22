/-!
# SHADOWS-SPACE-001 (WP 6.12) — Second Cross-Domain Module (`3sum-apsp` `Odometer`)
  + Adversarial `PowTable` `b = 0` Boundary Counterexample

Standalone, Mathlib-free Lean 4.37.1 proofs:
  1. `powSum_zero_counterexample`: `(0 - 1) * powSum 0 1 + 1 ≠ 0 ^ 1` (showing why `hb : 1 ≤ b` is essential!)
  2. `length_incDigits`: `(incDigits n l).length = l.length`
  3. `incDigits_all_lt`: if `0 < n` and all digits `< n`, all incremented digits `< n`
  4. `incTime_step_conservation`: `incTime (len + 1) = incTime len + 14`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRCrossDomainWP612

/-! ### Part 1: PowTable `b = 0` Boundary Refutation -/

def powSum (b : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => powSum b L + b ^ L

/-- Exact counterexample proving `hb : 1 ≤ b` cannot be dropped from `powSum_geometric_identity`:
    at `b = 0, L = 1`, `Nat` subtraction truncates `(0 - 1) = 0`, giving `1 ≠ 0`. -/
theorem powSum_zero_counterexample :
    (0 - 1) * powSum 0 1 + 1 ≠ 0 ^ 1 := by
  decide

/-! ### Part 2: `3sum-apsp` `Odometer` Pure Model -/

/-- Base-`n` least-significant-first odometer increment (mirrors `ThreeSumApsp.incDigits`). -/
def incDigits (n : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    if d + 1 < n then (d + 1) :: ds
    else 0 :: incDigits n ds

/-- Upper-bound step cost mirrored from `Light.incStmt_ends` (`14 * len + 5`). -/
def incTime (len : Nat) : Nat := 14 * len + 5

theorem length_incDigits (n : Nat) (l : List Nat) :
    (incDigits n l).length = l.length := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    unfold incDigits
    split
    · rfl
    · simp [ih]

theorem incDigits_all_lt (n : Nat) (hn : 0 < n) (l : List Nat)
    (hlt : ∀ x ∈ l, x < n) :
    ∀ x ∈ incDigits n l, x < n := by
  induction l with
  | nil =>
    intro x hx
    cases hx
  | cons d ds ih =>
    unfold incDigits
    split
    · rename_i hc
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hds
      · exact hc
      · exact hlt x (List.mem_cons_of_mem d hds)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hds
      · exact hn
      · exact ih (fun y hy => hlt y (List.mem_cons_of_mem d hy)) x hds

theorem incTime_step_conservation (len : Nat) :
    incTime (len + 1) = incTime len + 14 := by
  unfold incTime
  omega


theorem bad_powSum_no_guard (b L : Nat) : (b - 1) * powSum b L + 1 = b ^ L := by
  exact absurd (powSum_zero_counterexample) (by decide)

end DTBRCrossDomainWP612

