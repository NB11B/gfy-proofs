import DTBRCore
namespace MinedFam115
open DTBRCore

structure Frac where
  num : Int
  den : Nat
  deriving DecidableEq

def fracEq (a b : Frac) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def fracScale (k : Nat) (a : Frac) : Frac := ⟨a.num * (k : Int), a.den * k⟩
def fracAdd (a b : Frac) : Frac := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def fracMul (a b : Frac) : Frac := ⟨a.num * b.num, a.den * b.den⟩

theorem frac_eq_refl (a : Frac) : fracEq a a := rfl
theorem frac_eq_symm (a b : Frac) (h : fracEq a b) : fracEq b a := h.symm
theorem frac_scale_eq (k : Nat) (a : Frac) : fracEq (fracScale k a) a := by
  cases a; unfold fracEq fracScale; grind
theorem frac_add_comm_eq (a b : Frac) : fracEq (fracAdd a b) (fracAdd b a) := by
  cases a; cases b; unfold fracEq fracAdd; grind
theorem frac_mul_comm_eq (a b : Frac) : fracEq (fracMul a b) (fracMul b a) := by
  cases a; cases b; unfold fracEq fracMul; grind
theorem frac_half_eq_two_fourths : fracEq ⟨1, 2⟩ ⟨2, 4⟩ := by
  unfold fracEq; decide
theorem frac_reduce_pres_value : fracEq ⟨6, 9⟩ ⟨2, 3⟩ := by
  unfold fracEq; decide
theorem frac_syntactic_ne_unreduced : (⟨1, 2⟩ : Frac) ≠ ⟨2, 4⟩ := by decide
theorem frac_add_half_third : fracEq (fracAdd ⟨1, 2⟩ ⟨1, 3⟩) ⟨5, 6⟩ := by
  unfold fracEq fracAdd; decide

def fracNormStratum : VerifiedStratum where
  name := "ExactFracPosDen"
  α := Frac
  op := fracScale 2
  inv := fun a => 0 < a.den
  preserves := fun _ ha => Nat.mul_pos ha (by decide)
  negWitness := ⟨1, 0⟩
  negBreaks := by decide

end MinedFam115
