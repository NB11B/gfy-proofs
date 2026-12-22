import DTBRCore
namespace MinedFam118
open DTBRCore

inductive BExpr where
  | var : Nat → BExpr
  | not : BExpr → BExpr
  | and : BExpr → BExpr → BExpr
  | or : BExpr → BExpr → BExpr

def bEval (env : Nat → Bool) : BExpr → Bool
  | .var i => env i
  | .not e => !(bEval env e)
  | .and a b => bEval env a && bEval env b
  | .or a b => bEval env a || bEval env b

def toNNF : Bool → BExpr → BExpr
  | false, .var i => .var i
  | true, .var i => .not (.var i)
  | neg, .not e => toNNF (!neg) e
  | false, .and a b => .and (toNNF false a) (toNNF false b)
  | true, .and a b => .or (toNNF true a) (toNNF true b)
  | false, .or a b => .or (toNNF false a) (toNNF false b)
  | true, .or a b => .and (toNNF true a) (toNNF true b)

theorem toNNF_sound (env : Nat → Bool) (neg : Bool) (e : BExpr) :
    bEval env (toNNF neg e) = if neg then !(bEval env e) else bEval env e := by
  induction e generalizing neg with
  | var i => cases neg <;> rfl
  | not e ih =>
    cases neg <;> simp [toNNF, ih, bEval]
  | and a b iha ihb =>
    cases neg <;> simp [toNNF, iha, ihb, bEval]
  | or a b iha ihb =>
    cases neg <;> simp [toNNF, iha, ihb, bEval]

theorem dm_and (a b : Bool) : !(a && b) = (!a || !b) := by cases a <;> cases b <;> rfl
theorem dm_or (a b : Bool) : !(a || b) = (!a && !b) := by cases a <;> cases b <;> rfl
theorem bnot_invol (a : Bool) : !(!a) = a := by cases a <;> rfl
theorem and_distrib_or (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by cases a <;> cases b <;> cases c <;> rfl
theorem or_distrib_and (a b c : Bool) : (a || (b && c)) = ((a || b) && (a || c)) := by cases a <;> cases b <;> cases c <;> rfl
theorem dm_and_noflip_fails : !(true && false) ≠ (!true && !false) := by decide
theorem dm_nnf_false_id (env : Nat → Bool) (e : BExpr) : bEval env (toNNF false e) = bEval env e := by
  simpa using toNNF_sound env false e
theorem dm_nnf_true_neg (env : Nat → Bool) (e : BExpr) : bEval env (toNNF true e) = !(bEval env e) := by
  simpa using toNNF_sound env true e

def deMorganStratum : VerifiedStratum where
  name := "BooleanNNFInvariant"
  α := Bool
  op := fun b => !(!b)
  inv := fun b => b = true
  preserves := fun b hb => by rw [hb]; rfl
  negWitness := false
  negBreaks := by decide

end MinedFam118
