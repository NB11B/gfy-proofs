import ForMathlib.Combinatorics.IdentityTensorDecomposition
import FanForestKnowsAt

/-!
# B and gln's bonds

Paper: §01, §04, §05, §10.
gln, imported: Fermion.CrossingDecomposition (with its field Bond) in
ForMathlib/Combinatorics/IdentityTensorDecomposition.lean.
gln, not imported (closure 161): Links.bond in
GaussianModel/RationalPoints/Construction/GradedFibre/Links.lean. LinkShape below keeps only
its combinatorial fields.

Modeling choices: the factorization predicate, the trivial crossing decomposition, the
reading of the Return guard as a factorization, and LinkShape are ours.
-/

namespace AssumedBond

open FanForestKnowsAt
open Fermion (CrossingDecomposition)

/-! ## 1. What B does -/

/-- §04: B leaves the live occurrences, receipts and allocator untouched. -/
theorem bond_preserves {f g : Forest} {b : Bond} (hs : step f (.bond b) = some g) :
    g.live = f.live ∧ g.fans = f.fans ∧ g.next = f.next := by
  rcases step_cases hs with ⟨_, _, e, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, e, _⟩
  · cases e
  · exact h
  · cases e

/-- B can only remove Return permissions. -/
theorem bond_monotone {f g : Forest} {b : Bond} (hs : step f (.bond b) = some g) {v : Addr}
    {C : List Addr} (he : enabled g v C = true) : enabled f v C = true := by
  simp only [step] at hs
  split_ifs at hs
  · cases hs; exact he
  · cases hs
    obtain ⟨D, hr, h1, h2, h3⟩ := enabled_iff.1 he
    exact enabled_iff.2 ⟨D, hr, h1, h2, fun b' hb' => h3 b' (List.mem_cons_of_mem _ hb')⟩

/-- §04: one foreign hold is enough, and holds are read as a conjunction. -/
theorem guard_conj {f : Forest} {v : Addr} {C D : List Addr} (hr : receipt f v = some D)
    (hm : sameSet C D = true) (B₁ B₂ : List Bond) :
    enabled { f with bonds := B₁ ++ B₂ } v C =
      (enabled { f with bonds := B₁ } v C && enabled { f with bonds := B₂ } v C) := by
  have hr' : ∀ B, receipt { f with bonds := B } v = some D := fun _ => hr
  simp only [enabled, hr', hm, List.all_append]
  cases D.all (fun c => mem c f.live) <;> simp

/-! ## 2. Tensor bonds -/

/-- The factorization that a gln bond index provides. -/
def Factors {K X Y : Type} (β : Type) [Fintype β] [CommSemiring K] (T : X → Y → K) : Prop :=
  ∃ (L : β → X → K) (R : β → Y → K), ∀ x y, T x y = ∑ b, L b x * R b y

theorem crossing_factors {W : Type} [DecidableEq W] (S : CrossingDecomposition W) (i : S.ι) (s : Bool) :
    Factors (S.Bond i s) fun (p : S.Alphabet × W) (q : S.Alphabet × W) =>
      S.term i (fun t => if t = s then p.1 else q.1) q.2 p.2 := by
  obtain ⟨enter, leave, h⟩ := S.exists_term_eq i s
  refine ⟨fun b p => enter b p.1 p.2, fun b q => leave b q.1 q.2, fun p q => ?_⟩
  simp only [h]
  simp

/-- Shared shape: the Return guard across two groups of holds factors through one bit. -/
theorem guard_factors {f : Forest} {v : Addr} {C D : List Addr} (hr : receipt f v = some D)
    (hm : sameSet C D = true) :
    Factors Unit fun B₁ B₂ : List Bond =>
      if enabled { f with bonds := B₁ ++ B₂ } v C then (1 : ℤ) else 0 := by
  refine ⟨fun _ B => if enabled { f with bonds := B } v C then 1 else 0,
    fun _ B => if enabled { f with bonds := B } v C then 1 else 0, fun B₁ B₂ => ?_⟩
  simp only [guard_conj hr hm, Finset.univ_unique, Finset.sum_singleton]
  cases enabled { f with bonds := B₁ } v C <;> simp

/-- gln's decomposition adds up to an equality test. -/
theorem crossing_total {W : Type} [DecidableEq W] (S : CrossingDecomposition W)
    (a b : S.Alphabet) (x y : W) :
    ∑ i, S.term i (fun t => cond t b a) x y = if a = b ∧ x = y then 1 else 0 := S.sum_term _ x y

/-- An equality test on two letters does not factor through a one-state bond. -/
theorem eq_needs_bond : ¬ Factors Unit fun x y : Bool => if x = y then (1 : ℤ) else 0 := by
  rintro ⟨L, R, h⟩
  have a := h false false
  have b := h true true
  have c := h false true
  have d := h true false
  simp only [Finset.univ_unique, Finset.sum_singleton] at a b c d
  simp only [ite_true, Bool.false_eq_true, ite_false, Bool.true_eq_false] at a b c d
  have : (L () false * R () false) * (L () true * R () true) =
      (L () false * R () true) * (L () true * R () false) := by ring
  rw [← a, ← b, ← c, ← d] at this
  simp at this

/-- In general the bond must be at least as large as the alphabet of an equality test. -/
theorem eq_bond_card {β X : Type} [Fintype β] [Fintype X] [DecidableEq X]
    (h : Factors β fun x y : X => if x = y then (1 : ℚ) else 0) :
    Fintype.card X ≤ Fintype.card β := by
  obtain ⟨L, R, h⟩ := h
  have e : (1 : Matrix X X ℚ) = Matrix.of (fun x b => L b x) * Matrix.of R := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h x y
  calc Fintype.card X = (1 : Matrix X X ℚ).rank := Matrix.rank_one.symm
    _ ≤ (Matrix.of fun x b => L b x).rank := by rw [e]; exact Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card β := Matrix.rank_le_card_width _

/-- A single B can hold any number of endpoints. -/
theorem bond_any_size (n : ℕ) :
    (step (seeds (n + 1)) (.bond ⟨none, List.range (n + 1)⟩)).isSome = true :=
  step_bond_iff.2 ⟨by simp, fun c hc => hc, fun o ho => by simp at ho⟩

/-- Summing over a tensor bond hides the bond states: relabelling them changes nothing. -/
theorem bond_relabel {β X Y : Type} [Fintype β] (e : Equiv.Perm β) (L : β → X → ℤ) (R : β → Y → ℤ)
    (x : X) (y : Y) : ∑ b, L (e b) x * R (e b) y = ∑ b, L b x * R b y :=
  Equiv.sum_comp e fun b => L b x * R b y

/-- Even a sign flip on both sides of a bond state is invisible. -/
theorem bond_gauge {β X Y : Type} [Fintype β] (σ : β → ℤ) (hσ : ∀ b, σ b * σ b = 1)
    (L : β → X → ℤ) (R : β → Y → ℤ) (x : X) (y : Y) :
    ∑ b, (σ b * L b x) * (σ b * R b y) = ∑ b, L b x * R b y :=
  Finset.sum_congr rfl fun b _ => by linear_combination (L b x * R b y) * hσ b

/-- By contrast, which owner holds an endpoint matters for B. -/
theorem owner_matters :
    enabled (exec (seeds 2) [D_ 0, B_ 0 [2]]) 0 [2, 3] = true ∧
    enabled (exec (seeds 2) [D_ 0, B_ 1 [2]]) 0 [2, 3] = false := by decide

/-- Repeating a B changes nothing; repeating a term of a tensor sum doubles it. -/
theorem repeat_contrast :
    exec (seeds 2) [D_ 0, B_ 1 [2], B_ 1 [2]] = exec (seeds 2) [D_ 0, B_ 1 [2]] ∧
    ∑ _b : Fin 2, (1 : ℤ) ≠ ∑ _b : Fin 1, (1 : ℤ) := by decide

/-- A trivial instance, showing the structure is inhabited. -/
def trivialCrossing : CrossingDecomposition Unit where
  Alphabet := Bool
  ι := Unit
  Bond _ _ := Bool
  term _ h _ _ := if h false = h true then 1 else 0
  sum_term h x y := by simp
  exists_term_eq _ s := ⟨fun b a _ => if a = b then 1 else 0, fun b a _ => if a = b then 1 else 0,
    fun h x y => by
      cases s <;> cases h0 : h false <;> cases h1 : h true <;> simp [h0, h1]⟩

/-! ## 3. Links.bond, combinatorial shape only -/

/-- The fields of gln's Links that concern bonds: a bond for every label and every
(left, right) pair, supported on the union of two site sets that are pairwise disjoint. -/
structure LinkShape (Λ Site X : Type) (R : ℕ) (On : Set Site → X → Prop) where
  bond : Λ → Fin R → Fin R → X
  sites : Bool × Option Λ × Fin R → Set Site
  disjoint : Pairwise fun v w => Disjoint (sites v) (sites w)
  on_bond : ∀ ℓ i j, On (sites (false, some ℓ, i) ∪ sites (true, some ℓ, j)) (bond ℓ i j)

/-- Shared: the two sides of a link stay apart. -/
theorem link_sides_apart {Λ Site X : Type} {R : ℕ} {On : Set Site → X → Prop}
    (Z : LinkShape Λ Site X R On) (ℓ : Λ) (i j : Fin R) :
    Disjoint (Z.sites (false, some ℓ, i)) (Z.sites (true, some ℓ, j)) :=
  Z.disjoint (by simp)

/-- Separation: a link always joins exactly one left and one right site set, whereas B
accepts one endpoint or three, and two endpoints of the same fan. -/
theorem bond_arity_free :
    legal (seeds 1) [T_ 0, .bond ⟨none, [1]⟩, .bond ⟨none, [1, 2]⟩, .bond ⟨none, [1, 2, 3]⟩] = true := by
  decide

/-- Separation: a link grid has a bond for every pair; B installs only the listed ones. -/
theorem bond_sparse : (exec (seeds 4) [B_ 0 [1, 2]]).bonds.length = 1 := by decide

end AssumedBond

#print axioms AssumedBond.bond_preserves
#print axioms AssumedBond.bond_monotone
#print axioms AssumedBond.guard_conj
#print axioms AssumedBond.crossing_factors
#print axioms AssumedBond.guard_factors
#print axioms AssumedBond.crossing_total
#print axioms AssumedBond.eq_needs_bond
#print axioms AssumedBond.eq_bond_card
#print axioms AssumedBond.bond_any_size
#print axioms AssumedBond.bond_relabel
#print axioms AssumedBond.bond_gauge
#print axioms AssumedBond.owner_matters
#print axioms AssumedBond.repeat_contrast
#print axioms AssumedBond.link_sides_apart
#print axioms AssumedBond.bond_arity_free
#print axioms AssumedBond.bond_sparse
