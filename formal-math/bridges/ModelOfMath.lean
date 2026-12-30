import ClassicalShadows
import FrontierMultOne

/-!
# A model of mathematics: the factor-through law

Part of the bridge work whose purpose, as the user put it, is "to model mathematics itself".
The candidate law tested here (a modeling choice of Grok Bot, not a claim of the paper or of
Gershenfeld's book) is:

  A connection between two constructions is carried by a shared factor-through structure:
  on each side there is a view (observation, readout) and a quantity, and the quantity is
  known from the view exactly when it factors through the view.

This file proves the general facts that make the law precise and testable:

1. One criterion, four vocabularies. For a view `q` and a quantity `g`, the following are
   equivalent: `g` factors through `q`; some decoder computes `g` from `q`; `g` has an
   unbiased estimator from a deterministic readout `q`; gln's `KnowsAt`/`SeenBy` holds;
   and the rigidity schema `Rigid` of the multiplicity-one bridge holds.
2. Views form a preorder by refinement, and "known" is monotone along it: a coarser view
   knows only what a finer view knows. Knowledge is therefore directed.
3. Transport. If an encoding carries view to view and quantity to quantity, a quantity that
   fails to factor through its view on one side cannot correspond to one that factors on the
   other side. This is the obstruction behind the analogies whose separating fact is a
   failure of determination.
4. Reversibility. Two views determine each other exactly when they induce the same
   partition. A one-way refinement is not reversible, and the file gives a witness.
5. Where the law stops. A shared factor-through structure can be generic: every constant
   quantity factors through every view, and a view always factors through itself. So the
   mere presence of the structure is weak evidence; what matters is a shared
   *non-trivial* determination, and even that does not by itself make a bridge.

All results are about the abstract relation. Whether each of the 20 labeled links uses it is
recorded separately in model-of-math/graph.json.
-/

namespace ModelOfMath

open FanForestKnowsAt

/-! ## 1. One criterion, several vocabularies -/

/-- `g` is known from the view `q`: equal views give equal quantities. -/
def KnownFrom {H O M : Type} (q : H → O) (g : H → M) : Prop :=
  ∀ x y, q x = q y → g x = g y

theorem knownFrom_iff_factorsThrough {H O M : Type} (q : H → O) (g : H → M) :
    KnownFrom q g ↔ g.FactorsThrough q := Iff.rfl

/-- Known from a view iff some decoder computes the quantity from the view. -/
theorem knownFrom_iff_decoder {H O M : Type} [Nonempty M] (q : H → O) (g : H → M) :
    KnownFrom q g ↔ ∃ e : O → M, ∀ h, e (q h) = g h := by
  classical
  constructor
  · intro hg
    refine ⟨fun o => if ho : ∃ h, q h = o then g ho.choose else Classical.choice inferInstance,
      fun h => ?_⟩
    have ho : ∃ h', q h' = q h := ⟨h, rfl⟩
    simp only [dite_eq_left ho]
    exact hg _ _ ho.choose_spec
  · rintro ⟨e, he⟩ x y hxy
    rw [← he x, ← he y, hxy]

/-- Known from a view iff gln's `SeenBy` (the KnowsAt form used by the fan-forest bridge). -/
theorem knownFrom_iff_seenBy {S W M : Type} [Fintype S] [Fintype W] (q : S → W) (g : S → M) :
    KnownFrom q g ↔ SeenBy q g :=
  seenBy_iff.symm

/-- Known from a view iff the rigidity schema holds for agreement on that view. -/
theorem knownFrom_iff_rigid {X O : Type} (obs : X → O) :
    KnownFrom obs (id : X → X) ↔
      FrontierMultOne.Rigid (fun _ => True) (FrontierMultOne.AgreeOn obs) Eq :=
  (FrontierMultOne.rigid_iff_factorsThrough obs).symm

/-- For a deterministic readout, known from the readout iff an unbiased estimator exists. -/
theorem knownFrom_iff_estimable {H O : Type} [Fintype O] [DecidableEq O] (q : H → O) (g : H → ℝ) :
    KnownFrom q g ↔ ∃ e, ClassicalShadowsBridge.Unbiased (ClassicalShadowsBridge.detChan q) g e :=
  (ClassicalShadowsBridge.estimable_iff_factorsThrough q g).symm

/-! ## 2. Refinement of views, and direction -/

/-- View `q` refines view `r`: `q` determines `r`. -/
def Refines {H O P : Type} (q : H → O) (r : H → P) : Prop := KnownFrom q r

theorem refines_refl {H O : Type} (q : H → O) : Refines q q := fun _ _ h => h

theorem refines_trans {H O P Q : Type} {q : H → O} {r : H → P} {s : H → Q}
    (h₁ : Refines q r) (h₂ : Refines r s) : Refines q s :=
  fun _ _ h => h₂ _ _ (h₁ _ _ h)

/-- Monotonicity: what a coarser view knows, a finer view knows. -/
theorem knownFrom_of_refines {H O P M : Type} {q : H → O} {r : H → P} {g : H → M}
    (hr : Refines q r) (hg : KnownFrom r g) : KnownFrom q g :=
  fun _ _ h => hg _ _ (hr _ _ h)

/-- A quantity is known from a view exactly when the view refines the quantity. -/
theorem knownFrom_iff_refines {H O M : Type} (q : H → O) (g : H → M) :
    KnownFrom q g ↔ Refines q g := Iff.rfl

/-- Direction witness: the identity view knows the parity of a natural number, but the
parity view does not know the number. Refinement is not symmetric. -/
theorem refinement_not_symmetric :
    Refines (id : ℕ → ℕ) (fun n => n % 2) ∧ ¬ Refines (fun n : ℕ => n % 2) (id : ℕ → ℕ) := by
  refine ⟨fun _ _ h => congrArg (fun n => n % 2) h, fun h => ?_⟩
  have := h 0 2 (by decide)
  exact absurd this (by decide)

/-! ## 3. Transport and the obstruction -/

/-- Transport: if `α` carries histories to histories, `β` carries views to views and `γ`
carries quantities to quantities, compatibly, and `γ` separates the image of `g'`, then a
quantity known from its view stays known after transport backwards. -/
theorem knownFrom_transport {H O M H' O' M' : Type}
    {q : H → O} {g : H → M} {q' : H' → O'} {g' : H' → M'}
    (α : H' → H) (β : O' → O) (γ : M' → M)
    (hq : ∀ x, q (α x) = β (q' x)) (hg : ∀ x, g (α x) = γ (g' x))
    (hγ : ∀ a b, γ a = γ b → a = b)
    (hknown : KnownFrom q g) : KnownFrom q' g' := by
  intro x y hxy
  apply hγ
  rw [← hg, ← hg]
  apply hknown
  rw [hq, hq, hxy]

/-- The obstruction: if `g'` is not known from `q'` while `g` is known from `q`, no
compatible encoding with a separating quantity map exists. -/
theorem no_transport_of_separation {H O M H' O' M' : Type}
    {q : H → O} {g : H → M} {q' : H' → O'} {g' : H' → M'}
    (hknown : KnownFrom q g) (hsep : ¬ KnownFrom q' g') :
    ¬ ∃ (α : H' → H) (β : O' → O) (γ : M' → M),
      (∀ x, q (α x) = β (q' x)) ∧ (∀ x, g (α x) = γ (g' x)) ∧
      (∀ a b, γ a = γ b → a = b) := by
  rintro ⟨α, β, γ, hq, hg, hγ⟩
  exact hsep (knownFrom_transport α β γ hq hg hγ hknown)

/-- A concrete obstruction: parity is known from the identity view on ℕ, but a natural
number is not known from its parity, so no separating encoding carries the second
situation onto the first. -/
theorem parity_obstruction :
    ¬ ∃ (α : ℕ → ℕ) (β : ℕ → ℕ) (γ : ℕ → ℕ),
      (∀ x, α x % 2 = β (x % 2)) ∧
      (∀ x, α x % 2 = γ x) ∧
      (∀ a b, γ a = γ b → a = b) :=
  no_transport_of_separation (q := fun n : ℕ => n % 2) (g := fun n => n % 2)
    (q' := fun n : ℕ => n % 2) (g' := id)
    (fun _ _ h => h) refinement_not_symmetric.2

/-! ## 4. Reversibility -/

/-- Two views determine each other exactly when they agree on the same pairs. -/
theorem mutual_iff_same_kernel {H O P : Type} (q : H → O) (r : H → P) :
    (Refines q r ∧ Refines r q) ↔ ∀ x y, (q x = q y ↔ r x = r y) := by
  constructor
  · rintro ⟨h₁, h₂⟩ x y
    exact ⟨h₁ x y, h₂ x y⟩
  · intro h
    exact ⟨fun x y hxy => (h x y).1 hxy, fun x y hxy => (h x y).2 hxy⟩

/-- Mutual determination is symmetric, unlike one-way refinement. -/
theorem mutual_symm {H O P : Type} {q : H → O} {r : H → P}
    (h : Refines q r ∧ Refines r q) : Refines r q ∧ Refines q r :=
  ⟨h.2, h.1⟩

/-- The identity and parity views are not mutually determining. -/
theorem id_parity_not_mutual :
    ¬ (Refines (id : ℕ → ℕ) (fun n => n % 2) ∧ Refines (fun n : ℕ => n % 2) (id : ℕ → ℕ)) :=
  fun h => refinement_not_symmetric.2 h.2

/-! ## 5. Where the law stops: the structure can be generic -/

/-- Every constant quantity is known from every view. -/
theorem knownFrom_const {H O M : Type} (q : H → O) (c : M) :
    KnownFrom q (fun _ => c) := fun _ _ _ => rfl

/-- A view is always known from itself. -/
theorem knownFrom_self {H O : Type} (q : H → O) : KnownFrom q q := fun _ _ h => h

/-- So "some quantity is known from some view" holds for every pair of types with an
inhabitant, and cannot by itself distinguish a bridge from a non-bridge. -/
theorem generic_factor_through {H O M : Type} (q : H → O) (c : M) :
    ∃ g : H → M, KnownFrom q g := ⟨fun _ => c, knownFrom_const q c⟩

end ModelOfMath
