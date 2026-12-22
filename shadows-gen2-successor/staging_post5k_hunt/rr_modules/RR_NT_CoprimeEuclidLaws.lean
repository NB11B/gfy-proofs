import DTBRCore
namespace RR_NT_CoprimeEuclidLaws

theorem gcd_comm_nat (a b : Nat) : Nat.gcd a b = Nat.gcd b a := Nat.gcd_comm a b

theorem gcd_zero_left_nat (a : Nat) : Nat.gcd 0 a = a := Nat.gcd_zero_left a

theorem gcd_dvd_both (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b :=
  ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

theorem coprime_two_mul_add_one (n : Nat) : Nat.gcd n (2 * n + 1) = 1 := by
  cases n with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ j =>
      rw [Nat.gcd_rec (j + 2) (2 * (j + 2) + 1)]
      have hm : (2 * (j + 2) + 1) % (j + 2) = 1 := by
        have : 2 * (j + 2) + 1 = (j + 2) * 2 + 1 := by omega
        rw [this, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.gcd_one_left]

theorem mod_mul_zero (a b : Nat) : (a * b) % a = 0 := Nat.mul_mod_right a b

end RR_NT_CoprimeEuclidLaws
