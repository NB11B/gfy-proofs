import DTBRCore
namespace MinedFam89
open DTBRCore

def stepParity (st bit : Bool) : Bool := xor st bit
def runParity (st : Bool) : List Bool → Bool
  | [] => st
  | b :: bs => runParity (stepParity st b) bs

theorem runParity_nil (st : Bool) : runParity st [] = st := rfl
theorem runParity_cons (st b : Bool) (bs : List Bool) :
    runParity st (b :: bs) = runParity (xor st b) bs := rfl
theorem runParity_append (st : Bool) (xs ys : List Bool) :
    runParity st (xs ++ ys) = runParity (runParity st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (xor st b)
theorem stepParity_invol (st b : Bool) : stepParity (stepParity st b) b = st := by
  cases st <;> cases b <;> rfl
theorem stepParity_comm (st a b : Bool) :
    stepParity (stepParity st a) b = stepParity (stepParity st b) a := by
  cases st <;> cases a <;> cases b <;> rfl
theorem runParity_double_pres (st b : Bool) : runParity st [b, b] = st :=
  stepParity_invol st b
theorem runParity_even_00 : runParity false [false, false] = false := rfl
theorem runParity_even_11 : runParity false [true, true] = false := rfl
theorem runParity_odd_10 : runParity false [true, false] = true := rfl

def parityDfaStratum : VerifiedStratum where
  name := "EvenParityDFAStep"
  α := Bool
  op := fun st => xor st false
  inv := fun st => st = false
  preserves := fun st hst => by rw [hst]; rfl
  negWitness := true
  negBreaks := by decide

end MinedFam89
