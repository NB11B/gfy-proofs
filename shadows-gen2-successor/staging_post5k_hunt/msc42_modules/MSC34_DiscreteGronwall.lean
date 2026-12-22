import DTBRCore
namespace MSC34_DiscreteGronwall
theorem discrete_gronwall (u : Nat → Nat) (c : Nat)
    (hstep : ∀ k, u (k + 1) ≤ (1 + c) * u k) (n : Nat) :
    u n ≤ (1 + c) ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := hstep k
    have h2 : (1 + c) * u k ≤ (1 + c) * ((1 + c) ^ k * u 0) := Nat.mul_le_mul_left _ ih
    have h3 : (1 + c) * ((1 + c) ^ k * u 0) = (1 + c) ^ (k + 1) * u 0 := by
      rw [Nat.pow_succ']
      exact (Nat.mul_assoc (1 + c) ((1 + c) ^ k) (u 0)).symm
    omega
end MSC34_DiscreteGronwall
