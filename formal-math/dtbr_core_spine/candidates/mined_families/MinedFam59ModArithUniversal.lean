import DTBRCore
namespace MinedFam59ModArithUniversal
open DTBRCore

theorem mod_add_compat (a b m : Nat) : (a + b) % m = (a % m + b % m) % m :=
  Nat.add_mod a b m

theorem mod_mul_compat (a b m : Nat) : (a * b) % m = (a % m * (b % m)) % m :=
  Nat.mul_mod a b m

theorem mod_idem (a m : Nat) : (a % m) % m = a % m :=
  Nat.mod_mod a m

theorem mod_lt_of_pos (a m : Nat) (hm : 0 < m) : a % m < m :=
  Nat.mod_lt a hm

theorem mod_eq_self_of_lt (a m : Nat) (h : a < m) : a % m = a :=
  Nat.mod_eq_of_lt h

theorem div_mod_euclid (a b : Nat) : b * (a / b) + a % b = a :=
  Nat.div_add_mod a b

theorem div_mod_unique (a b q1 r1 q2 r2 : Nat)
    (hr1 : r1 < b) (hr2 : r2 < b)
    (h1 : a = b * q1 + r1) (h2 : a = b * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    by_cases heq : q1 = q2
    · exact heq
    · exfalso
      have hlt : q1 < q2 ∨ q2 < q1 := by omega
      cases hlt with
      | inl h =>
        have : b * (q1 + 1) ≤ b * q2 := Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      | inr h =>
        have : b * (q2 + 1) ≤ b * q1 := Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
  subst hq
  exact ⟨rfl, by omega⟩

theorem mod_add_mul_cancel (a k m : Nat) : (a + m * k) % m = a % m := by
  rw [Nat.add_mul_mod_self_left]

theorem gcd_self_nat (n : Nat) : Nat.gcd n n = n :=
  Nat.gcd_self n

theorem coprime_succ_nat (n : Nat) : Nat.gcd n (n + 1) = 1 := by
  cases n with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      have hmod : (k + 3) % (k + 2) = 1 := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        have : k + 3 - (k + 2) = 1 := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.gcd_rec]
      have hrec : Nat.gcd ((k + 3) % (k + 2)) (k + 2) = 1 := by
        rw [hmod]
        exact Nat.gcd_one_left (k + 2)
      rw [Nat.gcd_comm]
      have hswap : (k + 2) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.gcd_rec, hmod]
      exact Nat.gcd_one_left (k + 2)

end MinedFam59ModArithUniversal
