import DTBRCore

/-!
# AdapterGroupHom — Group Homomorphisms & Kernel Closure Importing `DTBRCore` (Pillar 2)
-/

namespace AdapterGroupHom

open DTBRCore

structure GroupHom (α β : Type) (opA : α → α → α) (opB : β → β → β) (eA : α) (eB : β) where
  f : α → β
  map_one : f eA = eB
  map_mul : ∀ x y : α, f (opA x y) = opB (f x) (f y)

theorem ker_closed_under_mul {α β : Type} {opA : α → α → α} {opB : β → β → β} {eA : α} {eB : β}
    (h : GroupHom α β opA opB eA eB) (hunit : opB eB eB = eB)
    (x y : α) (hx : h.f x = eB) (hy : h.f y = eB) :
    h.f (opA x y) = eB := by
  rw [h.map_mul, hx, hy, hunit]

def parityHom : GroupHom Int Int (fun a b => a + b) (fun a b => (a + b) % 2) 0 0 where
  f := fun a => a % 2
  map_one := by decide
  map_mul := fun a b => by omega

-- Negative control: affine shift x ↦ x + 1 is NOT a group homomorphism (fails map_one)
theorem bad_shift_not_hom : (0 : Int) + 1 ≠ 0 := by decide

def groupHomStratum : VerifiedStratum where
  name := "parity_group_hom_kernel_closed"
  α := Int
  op := fun x => x + 2
  inv := fun x => parityHom.f x = 0
  preserves := fun x hx => by simp only [parityHom] at hx ⊢; omega
  negWitness := 1
  negBreaks := by decide

end AdapterGroupHom
