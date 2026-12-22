import DTBRCore

/-!
# AdapterLattice — Order, Closure Operators & Fixed Points Importing `DTBRCore` (Pillar 1)
-/

namespace AdapterLattice

open DTBRCore

structure ClosureOp (α : Type) (le : α → α → Prop) where
  cl : α → α
  extensive : ∀ x, le x (cl x)
  monotone : ∀ x y, le x y → le (cl x) (cl y)
  idempotent : ∀ x, cl (cl x) = cl x

theorem closure_image_is_fixed_point {α : Type} {le : α → α → Prop}
    (C : ClosureOp α le) (x : α) : C.cl (C.cl x) = C.cl x :=
  C.idempotent x

def ceilEven (n : Nat) : Nat := if n % 2 = 0 then n else n + 1

def ceilEvenClosure : ClosureOp Nat (fun a b => a ≤ b) where
  cl := ceilEven
  extensive := fun n => by unfold ceilEven; split <;> omega
  monotone := fun a b h => by unfold ceilEven; split <;> split <;> omega
  idempotent := fun n => by unfold ceilEven; split <;> simp <;> omega

-- Negative control: decrement is NOT monotone-extensive (fails extensive at 1)
theorem bad_dec_not_extensive : ¬ (∀ n : Nat, n ≤ n - 1) := by
  intro h
  have := h 1
  omega

def latticeStratum : VerifiedStratum where
  name := "closure_ceil_even_fixed_point"
  α := Nat
  op := ceilEven
  inv := fun n => n % 2 = 0
  preserves := fun n _ => by unfold ceilEven; split <;> omega
  negWitness := 3
  negBreaks := by decide

end AdapterLattice
