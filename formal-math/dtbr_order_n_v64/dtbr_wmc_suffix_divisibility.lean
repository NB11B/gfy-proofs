/-!
# SHADOWS-SPACE-001 (WP 6.130) — Exact-Rational WMC Suffix-Product Divisibility Invariant (`dtbr_order_n_v64`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Proves the **universal denominator-divisibility invariant** for exact-rational weighted `#SAT`
(WMC) Shannon-expansion DAGs with normalized literal weights `w(T) = 1/p`, `w(F) = (p-1)/p`:
  1. `suffixProd_pos`: `1 ≤ suffixProd ps` whenever every `p ∈ ps` satisfies `1 ≤ p`.
  2. `wmc_weights_sum_to_one`: `(p - 1) + 1 = p` for all `p ≥ 1`.
  3. `reduced_den_dvd_denom` & `reduced_den_dvd_suffix`: canonical `gcd` reduction preserves divisibility.
  4. `wmc_node_den_dvd_suffix_all_depths`: universal induction over arbitrary variable suffix
     lists `ps : List Nat` proving `wmcSuffixDen u ∣ suffixProd ps`.
  5. `wmc_node_den_le_suffix_all_depths`: `wmcSuffixDen u ≤ suffixProd ps`.
  6. `wmc_reduced_node_den_dvd_suffix`: `(wmcSuffixDen u / gcd num (wmcSuffixDen u)) ∣ suffixProd ps`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV64WMCSuffix

def suffixProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * suffixProd ps

theorem suffixProd_pos (ps : List Nat) (hpos : ∀ p ∈ ps, 1 ≤ p) :
    1 ≤ suffixProd ps := by
  induction ps with
  | nil => simp [suffixProd]
  | cons p rest ih =>
    simp only [suffixProd]
    have hp : 1 ≤ p := hpos p (by simp)
    have hr : 1 ≤ suffixProd rest := ih (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    calc 1 = 1 * 1 := by simp
      _ ≤ p * suffixProd rest := Nat.mul_le_mul hp hr

theorem wmc_weights_sum_to_one (p : Nat) (hp : 1 ≤ p) : (p - 1) + 1 = p := by
  omega

theorem reduced_den_dvd_denom (num D : Nat) :
    (D / Nat.gcd num D) ∣ D := by
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right num D)

theorem reduced_den_dvd_suffix (num D S : Nat) (hDS : D ∣ S) :
    (D / Nat.gcd num D) ∣ S := by
  exact Nat.dvd_trans (reduced_den_dvd_denom num D) hDS

inductive WMCNode : List Nat → Type where
  | const0 (ps : List Nat) : WMCNode ps
  | const1 (ps : List Nat) : WMCNode ps
  | branch (p : Nat) (ps : List Nat) (fChild tChild : WMCNode ps) : WMCNode (p :: ps)

def wmcSuffixDen : {ps : List Nat} → WMCNode ps → Nat
  | _, WMCNode.const0 _ => 1
  | _, WMCNode.const1 _ => 1
  | _ :: _, WMCNode.branch p _ fChild tChild =>
      p * Nat.lcm (wmcSuffixDen fChild) (wmcSuffixDen tChild)

theorem wmc_node_den_dvd_suffix_all_depths {ps : List Nat} (u : WMCNode ps) :
    wmcSuffixDen u ∣ suffixProd ps := by
  induction u with
  | const0 _ => simp [wmcSuffixDen]
  | const1 _ => simp [wmcSuffixDen]
  | branch p _ fChild tChild ihf iht =>
    simp only [wmcSuffixDen, suffixProd]
    exact Nat.mul_dvd_mul_left p (Nat.lcm_dvd ihf iht)

theorem wmc_node_den_le_suffix_all_depths {ps : List Nat} (u : WMCNode ps)
    (hpos : ∀ p ∈ ps, 1 ≤ p) :
    wmcSuffixDen u ≤ suffixProd ps := by
  exact Nat.le_of_dvd (suffixProd_pos ps hpos) (wmc_node_den_dvd_suffix_all_depths u)

theorem wmc_reduced_node_den_dvd_suffix {ps : List Nat} (u : WMCNode ps) (num : Nat) :
    (wmcSuffixDen u / Nat.gcd num (wmcSuffixDen u)) ∣ suffixProd ps := by
  exact reduced_den_dvd_suffix num (wmcSuffixDen u) (suffixProd ps)
    (wmc_node_den_dvd_suffix_all_depths u)

end DTBROrderNV64WMCSuffix
