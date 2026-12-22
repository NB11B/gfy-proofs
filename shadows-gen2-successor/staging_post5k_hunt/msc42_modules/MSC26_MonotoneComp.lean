import DTBRCore
namespace MSC26_MonotoneComp
def Mono (f : Int → Int) : Prop := ∀ x y, x ≤ y → f x ≤ f y
theorem mono_comp (f g : Int → Int) (hf : Mono f) (hg : Mono g) :
    Mono (fun x => f (g x)) :=
  fun x y hxy => hf (g x) (g y) (hg x y hxy)
end MSC26_MonotoneComp
