import DTBRCore
namespace MinedFam1NumberTheory
open DTBRCore

theorem nt_01_prime_3_not_dvd_pow_2 (k : Nat) : ¬ (3 ∣ 2 ^ k) := by
  have hq : IsEuclidPrime 3 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_02_prime_5_not_dvd_pow_2 (k : Nat) : ¬ (5 ∣ 2 ^ k) := by
  have hq : IsEuclidPrime 5 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_03_prime_7_not_dvd_pow_2 (k : Nat) : ¬ (7 ∣ 2 ^ k) := by
  have hq : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_04_prime_11_not_dvd_pow_2 (k : Nat) : ¬ (11 ∣ 2 ^ k) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_05_prime_13_not_dvd_pow_2 (k : Nat) : ¬ (13 ∣ 2 ^ k) := by
  have hq : IsEuclidPrime 13 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_06_prime_5_not_dvd_pow_3 (k : Nat) : ¬ (5 ∣ 3 ^ k) := by
  have hq : IsEuclidPrime 5 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_07_prime_7_not_dvd_pow_3 (k : Nat) : ¬ (7 ∣ 3 ^ k) := by
  have hq : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_08_prime_11_not_dvd_pow_3 (k : Nat) : ¬ (11 ∣ 3 ^ k) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_09_prime_7_not_dvd_pow_5 (k : Nat) : ¬ (7 ∣ 5 ^ k) := by
  have hq : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_10_prime_11_not_dvd_pow_5 (k : Nat) : ¬ (11 ∣ 5 ^ k) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  exact prime_not_dvd_pow hq (not_dvd_of_mod_ne_zero (by decide)) k
theorem nt_11_prime_5_not_dvd_smooth_2x3 (e0 : Nat) (e1 : Nat) : ¬ (5 ∣ prodPow [(2, e0), (3, e1)]) := by
  have hq : IsEuclidPrime 5 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_12_prime_7_not_dvd_smooth_2x3 (e0 : Nat) (e1 : Nat) : ¬ (7 ∣ prodPow [(2, e0), (3, e1)]) := by
  have hq : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_13_prime_11_not_dvd_smooth_2x3 (e0 : Nat) (e1 : Nat) : ¬ (11 ∣ prodPow [(2, e0), (3, e1)]) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_14_prime_13_not_dvd_smooth_2x3 (e0 : Nat) (e1 : Nat) : ¬ (13 ∣ prodPow [(2, e0), (3, e1)]) := by
  have hq : IsEuclidPrime 13 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_15_prime_7_not_dvd_smooth_2x3x5 (e0 : Nat) (e1 : Nat) (e2 : Nat) : ¬ (7 ∣ prodPow [(2, e0), (3, e1), (5, e2)]) := by
  have hq : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_16_prime_11_not_dvd_smooth_2x3x5 (e0 : Nat) (e1 : Nat) (e2 : Nat) : ¬ (11 ∣ prodPow [(2, e0), (3, e1), (5, e2)]) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_17_prime_13_not_dvd_smooth_2x3x5 (e0 : Nat) (e1 : Nat) (e2 : Nat) : ¬ (13 ∣ prodPow [(2, e0), (3, e1), (5, e2)]) := by
  have hq : IsEuclidPrime 13 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_18_prime_11_not_dvd_smooth_2x3x5x7 (e0 : Nat) (e1 : Nat) (e2 : Nat) (e3 : Nat) : ¬ (11 ∣ prodPow [(2, e0), (3, e1), (5, e2), (7, e3)]) := by
  have hq : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_19_prime_13_not_dvd_smooth_2x3x5x7 (e0 : Nat) (e1 : Nat) (e2 : Nat) (e3 : Nat) : ¬ (13 ∣ prodPow [(2, e0), (3, e1), (5, e2), (7, e3)]) := by
  have hq : IsEuclidPrime 13 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_20_prime_13_not_dvd_smooth_3x5x7 (e0 : Nat) (e1 : Nat) (e2 : Nat) : ¬ (13 ∣ prodPow [(3, e0), (5, e1), (7, e2)]) := by
  have hq : IsEuclidPrime 13 := euclid_prime_of_fin_mod (by decide) (by decide)
  apply prime_not_dvd_smooth_prod hq
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact not_dvd_of_mod_ne_zero (by dsimp only; decide)
theorem nt_21_is_euclid_prime_2 : IsEuclidPrime 2 := euclid_prime_of_fin_mod (by decide) (by decide)
theorem nt_22_is_euclid_prime_3 : IsEuclidPrime 3 := euclid_prime_of_fin_mod (by decide) (by decide)
theorem nt_23_is_euclid_prime_5 : IsEuclidPrime 5 := euclid_prime_of_fin_mod (by decide) (by decide)
theorem nt_24_is_euclid_prime_7 : IsEuclidPrime 7 := euclid_prime_of_fin_mod (by decide) (by decide)
theorem nt_25_is_euclid_prime_11 : IsEuclidPrime 11 := euclid_prime_of_fin_mod (by decide) (by decide)
end MinedFam1NumberTheory
