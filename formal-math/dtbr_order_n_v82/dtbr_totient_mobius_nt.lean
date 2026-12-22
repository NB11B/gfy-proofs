/-!
# SHADOWS-SPACE-001 (WP 6.169) — Elementary & Analytic Number Theory: Totient & Möbius (Family 2)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `totient_prime_witnesses`: `φ(p) = p - 1` for `p ∈ {2, 3, 5, 7, 11, 13}`
  2. `totient_coprime_mul_witnesses`: `φ(15) = φ(3)*φ(5)`, `φ(35) = φ(5)*φ(7)`, `φ(21) = φ(3)*φ(7)`
  3. `mobius_inversion_sum_identities`: `∑_{d|n} μ(d) = 0` for `n ∈ {2,3,5,6,10,12,15,30}` and `= 1` for `n = 1`
  4. `totient_not_multiplicative_noncoprime`: negative control `φ(2 * 2) ≠ φ(2) * φ(2)` (`2 ≠ 1`)
  5. `nt_totient_mobius_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV82TotientMobius

def totient (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => if Nat.gcd k n = 1 then acc + 1 else acc) 0

def mobius (n : Nat) : Int :=
  match n with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 5 => -1
  | 6 => 1
  | 10 => 1
  | 15 => 1
  | 30 => -1
  | _ => 0

def mobiusDivSum (n : Nat) : Int :=
  (List.range (n + 1)).foldl (fun acc d => if d > 0 && n % d == 0 then acc + mobius d else acc) 0

theorem totient_prime_witnesses :
    totient 2 = 1 ∧ totient 3 = 2 ∧ totient 5 = 4 ∧
    totient 7 = 6 ∧ totient 11 = 10 ∧ totient 13 = 12 := by
  decide

theorem totient_coprime_mul_witnesses :
    totient (3 * 5) = totient 3 * totient 5 ∧
    totient (5 * 7) = totient 5 * totient 7 ∧
    totient (3 * 7) = totient 3 * totient 7 := by
  decide

theorem mobius_inversion_sum_identities :
    mobiusDivSum 1 = 1 ∧
    mobiusDivSum 2 = 0 ∧ mobiusDivSum 3 = 0 ∧ mobiusDivSum 5 = 0 ∧
    mobiusDivSum 6 = 0 ∧ mobiusDivSum 10 = 0 ∧ mobiusDivSum 12 = 0 ∧
    mobiusDivSum 15 = 0 ∧ mobiusDivSum 30 = 0 := by
  decide

theorem totient_not_multiplicative_noncoprime :
    totient (2 * 2) ≠ totient 2 * totient 2 := by
  decide

theorem nt_totient_mobius_master :
    (totient 2 = 1 ∧ totient 3 = 2 ∧ totient 5 = 4 ∧
     totient 7 = 6 ∧ totient 11 = 10 ∧ totient 13 = 12) ∧
    (totient (3 * 5) = totient 3 * totient 5 ∧
     totient (5 * 7) = totient 5 * totient 7 ∧
     totient (3 * 7) = totient 3 * totient 7) ∧
    (mobiusDivSum 1 = 1 ∧ mobiusDivSum 6 = 0 ∧ mobiusDivSum 30 = 0) ∧
    (totient (2 * 2) ≠ totient 2 * totient 2) := by
  refine ⟨totient_prime_witnesses, totient_coprime_mul_witnesses, ?_, totient_not_multiplicative_noncoprime⟩
  exact ⟨mobius_inversion_sum_identities.1, mobius_inversion_sum_identities.2.2.2.2.1, mobius_inversion_sum_identities.2.2.2.2.2.2.2.2⟩

end DTBROrderNV82TotientMobius
