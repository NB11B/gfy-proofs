/-!
# SHADOWS-SPACE-001 (WP 6.13) — Deep `Odometer` Modular Carry Semantics

Standalone, Mathlib-free Lean 4.37.1 proof completing the `Odometer`
cross-domain reference case alongside `ShadowsSpace001Unified.lean`:
  1. `val_lt_pow`: if `0 < n` and all digits `< n`, then `val n l < n ^ l.length`
  2. `val_incDigits_mod`: `val n (incDigits n l) = (val n l + 1) % n ^ l.length`
  3. `incDigits_zero_base_counterexample`: at `n = 0`, `¬ (∀ x ∈ incDigits 0 [0], x < 0)`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRCrossDomainWP613

/-- Base-`n` least-significant-first odometer increment. -/
def incDigits (n : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    if d + 1 < n then (d + 1) :: ds
    else 0 :: incDigits n ds

/-- Base-`n` little-endian digit value. -/
def val (n : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + n * val n ds

theorem val_lt_pow (n : Nat) (hn : 0 < n) (l : List Nat)
    (hlt : ∀ x ∈ l, x < n) : val n l < n ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons d ds ih =>
    have hd : d < n := hlt d (List.mem_cons_self)
    have hds : val n ds < n ^ ds.length := ih (fun y hy => hlt y (List.mem_cons_of_mem d hy))
    simp only [val, List.length_cons, Nat.pow_succ]
    calc
      d + n * val n ds < n + n * val n ds := Nat.add_lt_add_right hd _
      _ = n * (val n ds + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ n * n ^ ds.length := Nat.mul_le_mul_left n hds
      _ = n ^ ds.length * n := Nat.mul_comm n (n ^ ds.length)

/-- Exact modular carry-semantics invariant for every `0 < n` and valid digit list `l`. -/
theorem val_incDigits_mod (n : Nat) (hn : 0 < n) (l : List Nat)
    (hlt : ∀ x ∈ l, x < n) :
    val n (incDigits n l) = (val n l + 1) % n ^ l.length := by
  induction l with
  | nil => simp [incDigits, val]
  | cons d ds ih =>
    have hd : d < n := hlt d (List.mem_cons_self)
    have hds_all : ∀ y ∈ ds, y < n := fun y hy => hlt y (List.mem_cons_of_mem d hy)
    have hds_lt : val n ds < n ^ ds.length := val_lt_pow n hn ds hds_all
    unfold incDigits
    split
    · rename_i hc
      simp only [val, List.length_cons, Nat.pow_succ]
      have hlt_total : (d + 1) + n * val n ds < n ^ ds.length * n := by
        calc
          (d + 1) + n * val n ds < n + n * val n ds := Nat.add_lt_add_right hc _
          _ = n * (val n ds + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          _ ≤ n * n ^ ds.length := Nat.mul_le_mul_left n hds_lt
          _ = n ^ ds.length * n := Nat.mul_comm n (n ^ ds.length)
      have heq : (d + 1) + n * val n ds = (d + n * val n ds) + 1 := by omega
      rw [← heq, Nat.mod_eq_of_lt hlt_total]
    · rename_i hnc
      have hdeq : d + 1 = n := by omega
      have hih : val n (incDigits n ds) = (val n ds + 1) % n ^ ds.length := ih hds_all
      simp only [val, List.length_cons, Nat.pow_succ, Nat.zero_add]
      rw [hih]
      have hnum : d + n * val n ds + 1 = n * (val n ds + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hnum, Nat.mul_comm (n ^ ds.length) n, Nat.mul_mod_mul_left]

/-- Exact `n = 0` boundary counterexample: strict `< n` preservation fails at `n = 0`. -/
theorem incDigits_zero_base_counterexample :
    ¬ (∀ x ∈ incDigits 0 [0], x < 0) := by
  intro h
  have h0 : 0 ∈ incDigits 0 [0] := by simp [incDigits]
  exact Nat.not_lt_zero 0 (h 0 h0)


theorem bad_val_incDigits_no_mod : val 2 (incDigits 2 [1]) = val 2 [1] + 1 := by
  decide

end DTBRCrossDomainWP613

