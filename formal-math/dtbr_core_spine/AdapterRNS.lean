import DTBRCore

/-!
# AdapterRNS — CRT Uniqueness & `k`-Threshold Monotonicity Importing `DTBRCore`

Brings multi-prime RNS/CRT soundness directly onto the unified `DTBRCore` spine
with machine-checked wraparound negative control.
-/

namespace AdapterRNS

open DTBRCore

theorem rns_prime_count_prevents_aliasing (W P_mod a b : Nat)
    (hcov : W < P_mod) (ha : a ≤ W) (hb : b ≤ W)
    (hmod : a % P_mod = b % P_mod) : a = b := by
  have hlt_a : a < P_mod := Nat.lt_of_le_of_lt ha hcov
  have hlt_b : b < P_mod := Nat.lt_of_le_of_lt hb hcov
  rwa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hmod

theorem crt_unique_mod_prod (a b m1 m2 : Nat)
    (hcop : Nat.Coprime m1 m2)
    (ha : a < m1 * m2) (hb : b < m1 * m2)
    (h1 : a % m1 = b % m1) (h2 : a % m2 = b % m2) : a = b := by
  have dvd_of_mod_eq : ∀ m x y : Nat, x ≤ y → x % m = y % m → m ∣ (y - x) := by
    intro m x y hxy hmod
    have hx := Nat.div_add_mod x m
    have hy := Nat.div_add_mod y m
    refine ⟨y / m - x / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdvd_diff : ∀ x y : Nat, x ≤ y → x % m1 = y % m1 → x % m2 = y % m2 →
      m1 * m2 ∣ (y - x) := fun x y hxy e1 e2 =>
    hcop.mul_dvd_of_dvd_of_dvd (dvd_of_mod_eq m1 x y hxy e1) (dvd_of_mod_eq m2 x y hxy e2)
  by_cases hle : a ≤ b
  · have hz := Nat.eq_zero_of_dvd_of_lt (hdvd_diff a b hle h1 h2) (by omega)
    omega
  · have hba : b ≤ a := by omega
    have hz := Nat.eq_zero_of_dvd_of_lt (hdvd_diff b a hba h1.symm h2.symm) (by omega)
    omega

theorem crt_sharp_threshold_mono (x p1 p2 : Nat) (h1 : x < p1) (h12 : p1 ≤ p2) : x < p2 :=
  Nat.lt_of_lt_of_le h1 h12

-- VerifiedStratum for mod-7 non-aliasing (val < 7 preserved by identity, broken at 7)
def rnsStratum : VerifiedStratum where
  name := "rns_mod7_non_aliasing"
  α := Nat
  op := fun x => x % 7
  inv := fun x => x < 7
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 7
  negBreaks := by decide

end AdapterRNS
