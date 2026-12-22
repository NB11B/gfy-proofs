import DTBRCore
namespace MSC54_ContinuousComp
def Cont {α β : Type} (isOpenA : (α → Prop) → Prop) (isOpenB : (β → Prop) → Prop) (f : α → β) : Prop :=
  ∀ U, isOpenB U → isOpenA (fun x => U (f x))
theorem cont_comp {α β γ : Type}
    (oA : (α → Prop) → Prop) (oB : (β → Prop) → Prop) (oC : (γ → Prop) → Prop)
    (f : α → β) (g : β → γ) (hf : Cont oA oB f) (hg : Cont oB oC g) :
    Cont oA oC (fun x => g (f x)) :=
  fun U hU => hf (fun y => U (g y)) (hg U hU)
end MSC54_ContinuousComp
