import DTBRCore
namespace RR_NT_ModCarryOdometer

theorem euclid_qr_unique (q b r : Nat) (hr : r < b) :
    (b * q + r) / b = q ∧ (b * q + r) % b = r := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem carry_shift_two_base (n b : Nat) (hb : 0 < b) :
    (n + 2 * b) / b = n / b + 2 := by
  have h : n + 2 * b = (n + b) + b := by omega
  rw [h, Nat.add_div_right _ hb, Nat.add_div_right _ hb]

theorem carry_add_base (n b : Nat) (hb : 0 < b) :
    (n + b) / b = n / b + 1 := Nat.add_div_right n hb

theorem mod_add_base (n b : Nat) : (n + b) % b = n % b := Nat.add_mod_right n b

theorem parity_double_add_one (k : Nat) : (2 * k + 1) % 2 = 1 := by omega

end RR_NT_ModCarryOdometer
