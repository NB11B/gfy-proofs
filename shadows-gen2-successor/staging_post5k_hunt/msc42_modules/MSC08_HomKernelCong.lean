import DTBRCore
namespace MSC08_HomKernelCong
def kerRel {α β : Type} (f : α → β) (x y : α) : Prop := f x = f y
theorem ker_equiv_refl_symm_trans {α β : Type} (f : α → β) (x y z : α)
    (hxy : kerRel f x y) (hyz : kerRel f y z) :
    kerRel f x x ∧ kerRel f y x ∧ kerRel f x z :=
  ⟨rfl, hxy.symm, hxy.trans hyz⟩
end MSC08_HomKernelCong
