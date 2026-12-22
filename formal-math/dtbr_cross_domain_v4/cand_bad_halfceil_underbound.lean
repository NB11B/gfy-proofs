/-!
# SHADOWS-SPACE-001 (WP 6.16) — Cross-Domain Transfer (`3sum-apsp` `Logs.lean`)

Standalone, Mathlib-free Lean 4.37.1 transfer of the pure bounds and loop
cost formulas from `Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/Logs.lean`:
  1. `log2Time_step_conservation`: `log2Time (L + 1) = log2Time L + 14`
  2. `clog2Time_step_conservation`: `clog2Time (L + 1) = clog2Time L + 12`
  3. `cbrtCeilTime_step_conservation`: `cbrtCeilTime (s + 1) = cbrtCeilTime s + 12`
  4. `cbrt_succ_cube_le_8n`: if `1 ≤ c` and `c ^ 3 < n`, then `(c + 1) ^ 3 ≤ 8 * n`
  5. `halfCeil_bounds`: `h ≤ 2 * halfCeil h ∧ 2 * halfCeil h ≤ h + 1`
  6. `halfTime_le_linear`: `halfTime h ≤ 10 * h + 20`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRCrossDomainLogs

def log2Time (L : Nat) : Nat := 14 * L + 12
def clog2Time (L : Nat) : Nat := 12 * L + 10
def cbrtCeilTime (s : Nat) : Nat := 12 * s + 12
def halfCeil (h : Nat) : Nat := (h + 1) / 2
def halfTime (h : Nat) : Nat := 10 * halfCeil h + 10

theorem log2Time_step_conservation (L : Nat) :
    log2Time (L + 1) = log2Time L + 14 := by
  unfold log2Time; omega

theorem clog2Time_step_conservation (L : Nat) :
    clog2Time (L + 1) = clog2Time L + 12 := by
  unfold clog2Time; omega

theorem cbrtCeilTime_step_conservation (s : Nat) :
    cbrtCeilTime (s + 1) = cbrtCeilTime s + 12 := by
  unfold cbrtCeilTime; omega

/-- Core cube-root upper-bound step mirrored from `Logs.cbrtLeast_pow_le`. -/
theorem cbrt_succ_cube_le_8n (c n : Nat) (hc : 1 ≤ c) (hlt : c ^ 3 < n) :
    (c + 1) ^ 3 ≤ 8 * n := by
  have hle : c + 1 ≤ 2 * c := by omega
  have hpow : (c + 1) ^ 3 ≤ (2 * c) ^ 3 := Nat.pow_le_pow_left hle 3
  have h8 : (2 * c) ^ 3 = 8 * c ^ 3 := by
    calc
      (2 * c) ^ 3 = 2 ^ 3 * c ^ 3 := Nat.mul_pow 2 c 3
      _ = 8 * c ^ 3 := rfl
  omega

theorem halfCeil_bounds (h : Nat) :
    h ≤ 2 * halfCeil h ∧ 2 * halfCeil h ≤ h + 1 := by
  unfold halfCeil; omega

theorem halfTime_le_linear (h : Nat) :
    halfTime h ≤ 10 * h + 20 := by
  unfold halfTime halfCeil; omega


theorem bad_halfCeil_underbound : ∀ h : Nat, h ≤ halfCeil h := by
  intro h; unfold halfCeil; omega

end DTBRCrossDomainLogs

