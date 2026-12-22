import DTBRCore
namespace MSC03_LogicTautology

inductive PropF where
  | var : Nat → PropF
  | neg : PropF → PropF
  | conj : PropF → PropF → PropF
  | disj : PropF → PropF → PropF

def evalF (v : Nat → Bool) : PropF → Bool
  | .var i => v i
  | .neg f => !(evalF v f)
  | .conj f g => evalF v f && evalF v g
  | .disj f g => evalF v f || evalF v g

theorem ast_dneg_sound (v : Nat → Bool) (f : PropF) :
    evalF v (.neg (.neg f)) = evalF v f := by
  simp only [evalF]; cases evalF v f <;> rfl

theorem ast_demorgan_sound (v : Nat → Bool) (f g : PropF) :
    evalF v (.neg (.conj f g)) = evalF v (.disj (.neg f) (.neg g)) := by
  simp only [evalF]; cases evalF v f <;> cases evalF v g <;> rfl

end MSC03_LogicTautology
