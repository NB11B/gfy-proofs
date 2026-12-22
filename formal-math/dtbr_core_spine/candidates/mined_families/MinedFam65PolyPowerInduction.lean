import DTBRCore
import MinedFam55DualDerivRules
namespace MinedFam65PolyPowerInduction
open DTBRCore MinedFam55DualDerivRules

def horner : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

theorem dPow_val_eq (x : Int) (n : Nat) : (dPow (dVar x) n).v = x ^ n := by
  induction n with
  | zero => simp [dPow]
  | succ k ih =>
    change (dPow (dVar x) k).v * x = x ^ (k + 1)
    rw [ih, Int.pow_succ]

theorem dPow_power_rule (x : Int) (n : Nat) :
    (dPow (dVar x) n).d = (n : Int) * x ^ (n - 1) := by
  induction n with
  | zero => simp [dPow]
  | succ k ih =>
    cases k with
    | zero => simp [dPow, dMul, dVar]
    | succ m =>
      change (dPow (dVar x) (m + 1)).v * 1 + (dPow (dVar x) (m + 1)).d * x =
        ((m + 1 + 1 : Nat) : Int) * x ^ (m + 1 + 1 - 1)
      rw [dPow_val_eq, ih]
      simp only [Nat.add_sub_cancel, Int.natCast_succ, Int.pow_succ]
      grind

theorem horner_linear_eval (a b x : Int) : horner [a, b] x = a + b * x := by
  simp [horner]; grind

theorem horner_quad_eval (a b c x : Int) : horner [a, b, c] x = a + b * x + c * x * x := by
  simp [horner]; grind

def polyPowerStratum : VerifiedStratum where
  name := "DualPowerRuleValue"
  α := Nat × Int
  op := fun p => (p.1 + 1, p.2)
  inv := fun p => 0 ≤ (dPow (dVar p.2) p.1).d ∧ 0 ≤ p.2
  preserves := fun p hp => by
    refine ⟨?_, hp.2⟩
    rw [dPow_power_rule]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg hp.2)
  negWitness := (1, -3)
  negBreaks := by decide

end MinedFam65PolyPowerInduction
