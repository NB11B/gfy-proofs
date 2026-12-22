/-!
# SHADOWS-SPACE-001 (WP 6.11) — Cross-Domain Transfer (`3sum-apsp` `PowTable`)

Standalone, Mathlib-free Lean 4.37.1 transfer target extracted from the pure
model of `Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/PowTable.lean`
(lines 26-60): `powList b L` and `powTableTime L = 17 * L + 8`.

Proves:
  1. `length_powList`: `(powList b L).length = L`
  2. `powSum_geometric_identity`: `(b - 1) * powSum b L + 1 = b ^ L` (for all `b ≥ 1`, all `L`)
  3. `powTableTime_strict_mono`: `L1 < L2 → powTableTime L1 < powTableTime L2`
  4. `powTableTime_step_conservation`: `powTableTime (L + 1) = powTableTime L + 17`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRCrossDomainPowTable

/-- Pure model mirrored from `ThreeSumApsp.Lang.Lib.PowTable.powList`. -/
def powList (b L : Nat) : List Int :=
  (List.range L).map fun j => ((b ^ j : Nat) : Int)

/-- Loop step cost mirrored from `ThreeSumApsp.Lang.Lib.PowTable.powTableTime`. -/
def powTableTime (L : Nat) : Nat := 17 * L + 8

/-- Recursive geometric sum `1 + b + b^2 + ... + b^(L-1)`. -/
def powSum (b : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => powSum b L + b ^ L

theorem length_powList (b L : Nat) : (powList b L).length = L := by
  simp [powList]

/-- DTBR-synthesized geometric-sum bridge (absent from `PowTable.lean`):
    `(b - 1) * (1 + b + ... + b^(L-1)) + 1 = b^L` for every `b ≥ 1` and depth `L`. -/
theorem powSum_geometric_identity (b L : Nat) (hb : 1 ≤ b) :
    (b - 1) * powSum b L + 1 = b ^ L := by
  induction L with
  | zero => simp [powSum]
  | succ L ih =>
    simp only [powSum, Nat.mul_add, Nat.pow_succ]
    have h1 : (b - 1) * b ^ L + b ^ L = b ^ L * b := by
      calc
        (b - 1) * b ^ L + b ^ L = (b - 1) * b ^ L + 1 * b ^ L := by simp
        _ = ((b - 1) + 1) * b ^ L := (Nat.add_mul (b - 1) 1 (b ^ L)).symm
        _ = b * b ^ L := by rw [Nat.sub_add_cancel hb]
        _ = b ^ L * b := Nat.mul_comm b (b ^ L)
    omega

theorem powTableTime_strict_mono {L1 L2 : Nat} (h : L1 < L2) :
    powTableTime L1 < powTableTime L2 := by
  unfold powTableTime
  omega

theorem powTableTime_step_conservation (L : Nat) :
    powTableTime (L + 1) = powTableTime L + 17 := by
  unfold powTableTime
  omega


theorem bad_powTableTime_sublinear : ∀ L : Nat, powTableTime L ≤ 16 * L + 8 := by
  intro L; unfold powTableTime; omega

end DTBRCrossDomainPowTable

