import DTBRCore
namespace MinedFam18BooleanAlgebra
open DTBRCore
def impl (a b : Bool) : Bool := !a || b
def biff (a b : Bool) : Bool := a == b

theorem bo_01_demorgan_and : ∀ a b : Bool, !(a && b) = (!a || !b) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_02_demorgan_or : ∀ a b : Bool, !(a || b) = (!a && !b) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_03_double_neg : ∀ a : Bool, !!a = a := by intro a; cases a <;> rfl
theorem bo_04_and_comm : ∀ a b : Bool, (a && b) = (b && a) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_05_or_comm : ∀ a b : Bool, (a || b) = (b || a) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_06_and_assoc : ∀ a b c : Bool, ((a && b) && c) = (a && (b && c)) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem bo_07_or_assoc : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c)) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem bo_08_distrib_and_or : ∀ a b c : Bool, (a && (b || c)) = ((a && b) || (a && c)) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem bo_09_distrib_or_and : ∀ a b c : Bool, (a || (b && c)) = ((a || b) && (a || c)) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem bo_10_absorb_and : ∀ a b : Bool, (a && (a || b)) = a := by intro a b; cases a <;> cases b <;> rfl
theorem bo_11_absorb_or : ∀ a b : Bool, (a || (a && b)) = a := by intro a b; cases a <;> cases b <;> rfl
theorem bo_12_and_idem : ∀ a : Bool, (a && a) = a := by intro a; cases a <;> rfl
theorem bo_13_or_idem : ∀ a : Bool, (a || a) = a := by intro a; cases a <;> rfl
theorem bo_14_excluded_middle : ∀ a : Bool, (a || !a) = true := by intro a; cases a <;> rfl
theorem bo_15_non_contradiction : ∀ a : Bool, (a && !a) = false := by intro a; cases a <;> rfl
theorem bo_16_contrapositive : ∀ a b : Bool, impl a b = impl (!b) (!a) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_17_modus_ponens : ∀ a b : Bool, (a && impl a b) = (a && b) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_18_impl_trans : ∀ a b c : Bool, (impl a b && impl b c) = true → impl a c = true := by intro a b c; cases a <;> cases b <;> cases c <;> decide
theorem bo_19_xor_self : ∀ a : Bool, xor a a = false := by intro a; cases a <;> rfl
theorem bo_20_xor_comm : ∀ a b : Bool, xor a b = xor b a := by intro a b; cases a <;> cases b <;> rfl
theorem bo_21_xor_assoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem bo_22_biff_refl : ∀ a : Bool, biff a a = true := by intro a; cases a <;> rfl
theorem bo_23_biff_sym : ∀ a b : Bool, biff a b = biff b a := by intro a b; cases a <;> cases b <;> rfl
theorem bo_24_biff_impl : ∀ a b : Bool, biff a b = (impl a b && impl b a) := by intro a b; cases a <;> cases b <;> rfl
theorem bo_25_peirce_law : ∀ a b : Bool, impl (impl (impl a b) a) a = true := by intro a b; cases a <;> cases b <;> rfl
end MinedFam18BooleanAlgebra
