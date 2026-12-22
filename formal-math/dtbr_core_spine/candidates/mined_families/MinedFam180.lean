import DTBRCore
namespace MinedFam180
open DTBRCore
-- 2x2 coupling matrix P = (p00, p01, p10, p11) with marginals (r0, r1) and (c0, c1)
def validCoupling (r0 r1 c0 c1 p00 p01 p10 p11 : Nat) : Prop :=
  p00 + p01 = r0 ∧ p10 + p11 = r1 ∧ p00 + p10 = c0 ∧ p01 + p11 = c1
def transportCost (k00 k01 k10 k11 p00 p01 p10 p11 : Int) : Int :=
  k00 * p00 + k01 * p01 + k10 * p10 + k11 * p11
theorem t1_weak_duality (r0 r1 c0 c1 p00 p01 p10 p11 : Nat)
    (u0 u1 v0 v1 k00 k01 k10 k11 : Int)
    (hp : validCoupling r0 r1 c0 c1 p00 p01 p10 p11)
    (d00 : u0 + v0 ≤ k00) (d01 : u0 + v1 ≤ k01) (d10 : u1 + v0 ≤ k10) (d11 : u1 + v1 ≤ k11) :
    u0 * (r0 : Int) + u1 * (r1 : Int) + v0 * (c0 : Int) + v1 * (c1 : Int) ≤
    transportCost k00 k01 k10 k11 p00 p01 p10 p11 := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  unfold transportCost
  have m00 : (u0 + v0) * (p00 : Int) ≤ k00 * (p00 : Int) := Int.mul_le_mul_of_nonneg_right d00 (Int.natCast_nonneg _)
  have m01 : (u0 + v1) * (p01 : Int) ≤ k01 * (p01 : Int) := Int.mul_le_mul_of_nonneg_right d01 (Int.natCast_nonneg _)
  have m10 : (u1 + v0) * (p10 : Int) ≤ k10 * (p10 : Int) := Int.mul_le_mul_of_nonneg_right d10 (Int.natCast_nonneg _)
  have m11 : (u1 + v1) * (p11 : Int) ≤ k11 * (p11 : Int) := Int.mul_le_mul_of_nonneg_right d11 (Int.natCast_nonneg _)
  have hsum : u0 * (r0 : Int) + u1 * (r1 : Int) + v0 * (c0 : Int) + v1 * (c1 : Int) =
              (u0 + v0) * (p00 : Int) + (u0 + v1) * (p01 : Int) + (u1 + v0) * (p10 : Int) + (u1 + v1) * (p11 : Int) := by
    rw [← h1, ← h2, ← h3, ← h4]; grind
  omega
theorem t2_diag_valid : validCoupling 10 10 10 10 10 0 0 10 := by unfold validCoupling; omega
theorem t3_anti_valid : validCoupling 10 10 10 10 0 10 10 0 := by unfold validCoupling; omega
theorem t4_diag_cost_zero : transportCost 0 1 1 0 10 0 0 10 = 0 := by unfold transportCost; grind
theorem t5_anti_cost_pos : transportCost 0 1 1 0 0 10 10 0 = 20 := by unfold transportCost; grind
theorem t6_comp_slack : transportCost 0 1 1 0 10 0 0 10 = 0 * 10 + 0 * 10 := by unfold transportCost; grind
theorem t7_mass_cons (r0 r1 c0 c1 p00 p01 p10 p11 : Nat)
    (hp : validCoupling r0 r1 c0 c1 p00 p01 p10 p11) : r0 + r1 = c0 + c1 := by
  unfold validCoupling at hp; omega
theorem t8_bad_marginal : ¬ validCoupling 10 10 10 10 10 1 0 10 := by
  unfold validCoupling; omega
theorem t9_cost_nonneg : 0 ≤ transportCost 0 1 1 0 10 0 0 10 := by decide
def sStratum : VerifiedStratum where
  name := "MinedFam180_OTValidCoupling"
  α := Nat
  op := id
  inv := fun p => validCoupling 10 10 10 10 p 0 0 10
  preserves := fun _ hp => hp
  negWitness := 11
  negBreaks := by unfold validCoupling; omega
end MinedFam180
