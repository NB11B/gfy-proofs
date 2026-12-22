import DTBRCore
namespace MSC06_GaloisNat

theorem galois_add_sub (k a b : Nat) (hkb : k ≤ b) : a + k ≤ b ↔ a ≤ b - k := by omega

theorem galois_mul2_div2 (a b : Nat) : 2 * a ≤ b ↔ a ≤ b / 2 := by omega

end MSC06_GaloisNat
