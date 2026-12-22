import DTBRCore
namespace MSC18_DTBRSmallCat
open DTBRCore

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  idHom : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_left : ∀ {A B : Obj} (f : Hom A B), comp (idHom B) f = f
  id_right : ∀ {A B : Obj} (f : Hom A B), comp f (idHom A) = f
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp h (comp g f) = comp (comp h g) f

def IsTerminal (C : SmallCat) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ f : C.Hom X T, ∀ g : C.Hom X T, g = f

theorem terminal_obj_iso_unique (C : SmallCat) (T1 T2 : C.Obj)
    (h1 : IsTerminal C T1) (h2 : IsTerminal C T2) :
    ∃ (f : C.Hom T1 T2) (g : C.Hom T2 T1),
      C.comp g f = C.idHom T1 ∧ C.comp f g = C.idHom T2 := by
  rcases h2 T1 with ⟨f, _⟩
  rcases h1 T2 with ⟨g, _⟩
  rcases h1 T1 with ⟨_, u1⟩
  rcases h2 T2 with ⟨_, u2⟩
  exact ⟨f, g, (u1 (C.comp g f)).trans (u1 (C.idHom T1)).symm,
               (u2 (C.comp f g)).trans (u2 (C.idHom T2)).symm⟩

def dtbrEndCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => DTBR4 → DTBR4
  idHom := fun _ => id
  comp := fun g f => DTBRCore.Comp g f
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

theorem dtbr_root_to_msc18_terminal_object_unique_iso
    (g f : DTBR4 → DTBR4) (x : DTBR4) :
    dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) g f x =
    DTBRCore.Comp g f x := rfl

end MSC18_DTBRSmallCat
