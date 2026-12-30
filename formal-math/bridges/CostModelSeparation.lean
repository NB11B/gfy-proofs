import ModelOfMath

/-!
# Cost models for integer multiplication: a toy separation

External facts, cited and not formalized here:
- A. Schönhage, "Storage Modification Machines", SIAM J. Comput. 9(3), 1980. An SMM
  multiplies integers in linear time; SMMs are real-time equivalent to successor RAMs;
  pointer operations cost unit time.
- OpenAI preprint, "The logarithmic exponent of integer multiplication on tapes",
  November 24, 2026, not peer reviewed, with Lean proofs:
  https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026
  A multitape Turing machine multiplies in n (1 + log n)^(1/2 + o(1)) time, and under a
  variable-count form of the Weak ETH there is a lower bound of order n sqrt(log n).

Our framing (Grok Bot's modeling choice): the complexity of a problem is relative to the
cost model, that is, to which primitives are charged. The toy below captures one
mechanism only: whether reaching a stored operand is free or charged per routing step.
It says nothing about the actual running times above, and it does not model SMMs or
Turing machines.

The toy. A workload is a list of operand pairs. Two cost models:
- `sharedCost`: computing a product costs 1, and fetching an operand pair that was
  already computed costs 0. This stands for a model in which a stored result can be
  reused at no routing cost.
- `routedCost`: every request costs 1 for the product plus the number of earlier
  requests that must be passed over to reach the first copy of its operand pair. This
  stands for a model that charges per routing step.
Results:
- In the shared model, k requests for the same operand pair cost the same as one.
- In the routed model, they cost strictly more for k ≥ 2, and the cost grows with k.
- The shared cost is known from the set of distinct operand pairs; the routed cost is
  not. So whether the cost is known from that view depends on the cost model. This is
  the factor-through analog: the same view determines the cost in one model and not in
  the other.
-/

namespace CostModelSeparation

open ModelOfMath

/-- Operand pairs, represented by a single code for simplicity. -/
abbrev Pair := ℕ

/-- Number of distinct operand pairs in a workload. -/
def distinct (w : List Pair) : ℕ := w.dedup.length

/-- Shared-lookup model: a pair costs 1 at its first request and 0 afterwards. -/
def sharedCost : List Pair → ℕ
  | [] => 0
  | p :: rest => (if p ∈ rest then 0 else 1) + sharedCost rest

/-- Routing charge for one request: the number of earlier requests before the first copy
of the same pair, or the whole prefix if the pair is new. -/
def routeCharge (pre : List Pair) (p : Pair) : ℕ :=
  (pre.takeWhile (fun q => q ≠ p)).length

/-- Routed model: each request pays 1 plus its routing charge through earlier requests. -/
def routedCostAux : List Pair → List Pair → ℕ
  | _, [] => 0
  | pre, p :: rest => 1 + routeCharge pre p + routedCostAux (pre ++ [p]) rest

def routedCost (w : List Pair) : ℕ := routedCostAux [] w

/-- k requests for the same pair. -/
def repeatPair (p : Pair) (k : ℕ) : List Pair := List.replicate k p

/-! ## Shared model -/

theorem sharedCost_eq_distinct (w : List Pair) : sharedCost w = distinct w := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    simp only [sharedCost, distinct, List.dedup_cons, ih]
    by_cases h : p ∈ rest
    · simp [h]
    · simp [h]; omega

/-- k ≥ 1 requests for one pair cost the same as one request in the shared model. -/
theorem shared_repeat (p : Pair) {k : ℕ} (hk : 1 ≤ k) :
    sharedCost (repeatPair p k) = sharedCost (repeatPair p 1) := by
  rw [sharedCost_eq_distinct, sharedCost_eq_distinct]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hd : ∀ m, (List.replicate (m + 1) p).dedup = [p] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.dedup_cons, ih]; simp
  simp only [distinct, repeatPair]
  rw [Nat.add_comm, hd]
  simp

/-! ## Routed model -/

theorem routedCostAux_replicate (p : Pair) (pre : List Pair) (hp : pre.head? = some p ∨ pre = []) :
    ∀ k, routedCostAux pre (List.replicate k p) = k := by
  intro k
  induction k generalizing pre with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, routedCostAux]
    have hc : routeCharge pre p = 0 := by
      rcases hp with h | h
      · cases pre with
        | nil => simp at h
        | cons q t =>
          simp at h
          subst h
          simp [routeCharge]
      · subst h; simp [routeCharge]
    rw [hc, ih (pre ++ [p]) (Or.inl ?_)]
    · omega
    · cases pre with
      | nil => simp
      | cons q t =>
        rcases hp with h | h
        · simpa using h
        · simp at h

/-- In the routed model, k requests for one pair cost k. -/
theorem routed_repeat (p : Pair) (k : ℕ) : routedCost (repeatPair p k) = k := by
  unfold routedCost repeatPair
  exact routedCostAux_replicate p [] (Or.inr rfl) k

/-- For k ≥ 2 the routed cost of k identical requests is strictly larger than for one. -/
theorem routed_repeat_gt (p : Pair) {k : ℕ} (hk : 2 ≤ k) :
    routedCost (repeatPair p 1) < routedCost (repeatPair p k) := by
  rw [routed_repeat, routed_repeat]; omega

/-- The two models disagree on k ≥ 2 identical requests. -/
theorem models_differ (p : Pair) {k : ℕ} (hk : 2 ≤ k) :
    sharedCost (repeatPair p k) ≠ routedCost (repeatPair p k) := by
  rw [shared_repeat p (by omega), routed_repeat]
  have : sharedCost (repeatPair p 1) = 1 := by
    rw [sharedCost_eq_distinct]; simp [distinct, repeatPair]
  omega

/-! ## Cost depends on the view: a factor-through analog -/

/-- The view that keeps only the set of distinct operand pairs. -/
def distinctView (w : List Pair) : Finset Pair := w.toFinset

theorem distinct_eq_card (w : List Pair) : distinct w = w.toFinset.card := by
  unfold distinct
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup w), List.toFinset_dedup]

/-- The shared cost is known from the set of distinct operand pairs. -/
theorem shared_known_from_view : KnownFrom distinctView sharedCost := by
  intro u v h
  rw [sharedCost_eq_distinct, sharedCost_eq_distinct, distinct_eq_card, distinct_eq_card]
  exact congrArg Finset.card h

/-- The routed cost is not known from the set of distinct operand pairs: one request and
two requests for the same pair have the same view and different routed costs. -/
theorem routed_not_known_from_view : ¬ KnownFrom distinctView routedCost := by
  intro h
  have hv : distinctView (repeatPair 0 1) = distinctView (repeatPair 0 2) := by
    simp [distinctView, repeatPair]
  have := h _ _ hv
  rw [routed_repeat, routed_repeat] at this
  exact absurd this (by decide)

/-- Separation of the models through the view: no encoding that preserves the view of
distinct pairs can carry the routed cost onto the shared cost while keeping costs
distinct. -/
theorem no_view_preserving_transport :
    ¬ ∃ (α : List Pair → List Pair) (β : Finset Pair → Finset Pair) (γ : ℕ → ℕ),
      (∀ x, distinctView (α x) = β (distinctView x)) ∧
      (∀ x, sharedCost (α x) = γ (routedCost x)) ∧
      (∀ a b, γ a = γ b → a = b) :=
  no_transport_of_separation shared_known_from_view routed_not_known_from_view

end CostModelSeparation
