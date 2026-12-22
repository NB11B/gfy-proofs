import DTBRCore
namespace MinedFam72
open DTBRCore

theorem bezout_3_5 : (3 : Int) * 2 + 5 * (-1) = 1 := by decide
theorem bezout_5_7 : (5 : Int) * 3 + 7 * (-2) = 1 := by decide
theorem bezout_7_11 : (7 : Int) * (-3) + 11 * 2 = 1 := by decide
theorem bezout_11_13 : (11 : Int) * 6 + 13 * (-5) = 1 := by decide
theorem bezout_13_17 : (13 : Int) * 4 + 17 * (-3) = 1 := by decide
theorem bezout_noncoprime_6_9 : (6 : Int) * (-1) + 9 * 1 = 3 := by decide

theorem bezout_dvd_comb (a b x y d : Int) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ (a * x + b * y) := by
  exact Int.dvd_add (Int.dvd_trans ha (Int.dvd_mul_right a x)) (Int.dvd_trans hb (Int.dvd_mul_right b y))

theorem bezout_coprime_of_one (a b x y : Int) (h : a * x + b * y = 1) (d : Int)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  rw [← h]; exact bezout_dvd_comb a b x y d ha hb

theorem bezout_inv_unique (m a u v : Int) (hu : (a * u) % m = 1) (hv : (a * v) % m = 1)
    (_hm : 0 < m) : (a * (u - v)) % m = 0 := by
  have : a * (u - v) = a * u - a * v := by grind
  rw [this, Int.sub_emod, hu, hv]; simp

def bezoutStratum : VerifiedStratum where
  name := "CoprimeModOne"
  α := Nat
  op := fun n => n + 0
  inv := fun n => Nat.gcd n 6 = 1
  preserves := fun _ hn => hn
  negWitness := 9
  negBreaks := by decide

end MinedFam72
