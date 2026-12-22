import DTBRCore

/-!
# AdapterSmooth — Real `SmoothExclusion` Specializations Importing `DTBRCore`

Derives `3 ∤ 2^k`, `5 ∤ 2^a * 3^b`, and `7 ∤ 2^a * 3^b * 5^c` in one call each
directly from `DTBRCore.prime_not_dvd_smooth_prod`!
-/

namespace AdapterSmooth

open DTBRCore

theorem euclid_prime_3 : IsEuclidPrime 3 :=
  euclid_prime_of_fin_mod (by decide) (by decide)

theorem euclid_prime_5 : IsEuclidPrime 5 :=
  euclid_prime_of_fin_mod (by decide) (by decide)

theorem euclid_prime_7 : IsEuclidPrime 7 :=
  euclid_prime_of_fin_mod (by decide) (by decide)

theorem three_not_dvd_pow2 (k : Nat) : ¬ (3 ∣ 2 ^ k) := by
  have h := prime_not_dvd_smooth_prod euclid_prime_3 [(2, k)] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact not_dvd_of_mod_ne_zero (x := 2) (by decide))
  simpa only [prodPow, Nat.mul_one] using h

theorem five_not_dvd_2a_3b (a b : Nat) : ¬ (5 ∣ 2 ^ a * 3 ^ b) := by
  have h := prime_not_dvd_smooth_prod euclid_prime_5 [(2, a), (3, b)] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact not_dvd_of_mod_ne_zero (x := 2) (by decide)
    · exact not_dvd_of_mod_ne_zero (x := 3) (by decide))
  simpa only [prodPow, Nat.mul_one] using h

theorem seven_not_dvd_2a_3b_5c (a b c : Nat) : ¬ (7 ∣ 2 ^ a * 3 ^ b * 5 ^ c) := by
  have h := prime_not_dvd_smooth_prod euclid_prime_7 [(2, a), (3, b), (5, c)] (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact not_dvd_of_mod_ne_zero (x := 2) (by decide)
    · exact not_dvd_of_mod_ne_zero (x := 3) (by decide)
    · exact not_dvd_of_mod_ne_zero (x := 5) (by decide))
  simpa only [prodPow, Nat.mul_one, Nat.mul_assoc] using h

def smoothStratum : VerifiedStratum where
  name := "smooth_2_not_div_3"
  α := Nat
  op := fun x => 2 * x
  inv := fun x => ¬ (3 ∣ x)
  preserves := fun x hx => prime_not_dvd_mul euclid_prime_3 (not_dvd_of_mod_ne_zero (by decide)) hx
  negWitness := 3
  negBreaks := fun h => h (by decide)

end AdapterSmooth
