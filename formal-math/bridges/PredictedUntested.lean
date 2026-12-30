import PredictedBridges
import ReturnDuality

/-!
# The two remaining predictions of the model of mathematics

P3 (predicted bridge). The shortest-route distance and gln's KnowsAt. Prediction: the
distance from the seed is a function of the target leaf count, so it is known from the
count, a factor-through relation. Checked below: the distance from the seed is known from
the target count, in the `KnownFrom` sense and in gln's `SeenBy` sense; the shortest
length of a D/T word is known from its leaf gain; and the converse fails, since the
distance does not know the count (targets 2 and 3 are both at distance 1). Outcome: held.
Labeled Created bridge, weak: the distance model is Grok Bot's encoding of Theorem 1,
and "a function of x is known from x" is immediate once the closed form is known.

P5 (predicted non-bridge). Return and gfy-proofs' trajectory inversion. Checked below:
gfy's decoder recovers the word from its trajectory exactly, so the word is known from
its trajectory and the trajectory map is injective. For Return, a split followed by the
Return of its source never restores the literal starting forest, whatever happens later,
because the allocator is not rewound. The state key (L, F, B) can be restored when the
source owned no bond, but the literal forest cannot. Outcome: held, the two differ in
exact reversibility. Labeled Analogy with proved separating fact.

Modeling choices: the comparison of literal forests with trajectories, and the labels,
are Grok Bot's.
-/

namespace PredictedUntested

open ModelOfMath

/-! ## P3. Shortest-route distance and KnowsAt -/

open ShortestRouteBridge in
/-- The distance from the seed is known from the target count. -/
theorem dist_known_from_count : KnownFrom (id : ℕ → ℕ) (fun n => ShortestRouteBridge.dist 1 n) :=
  fun _ _ h => congrArg (fun n => ShortestRouteBridge.dist 1 n) h

open ShortestRouteBridge in
open ShortestRouteBridge in
/-- The shortest length of a D/T word is known from its leaf gain. -/
theorem shortest_known_from_gain :
    KnownFrom (gain : Word → ℕ) (fun w => ShortestRouteBridge.dist 1 (leaves w)) := by
  intro u v h
  have hu : 1 ≤ leaves u := by have := leaves_eq u; omega
  have hv : 1 ≤ leaves v := by have := leaves_eq v; omega
  simp only [ShortestRouteBridge.dist_eq hu, ShortestRouteBridge.dist_eq hv]
  have h' : gain u = gain v := h
  have eu := leaves_eq u
  have ev := leaves_eq v
  have gu := gain_eq u
  have gv := gain_eq v
  congr 1
  omega

open ShortestRouteBridge in
/-- The converse fails: the distance from the seed does not know the target count. -/
theorem count_not_known_from_dist : ¬ KnownFrom (fun n => ShortestRouteBridge.dist 1 n) (id : ℕ → ℕ) := by
  intro h
  have h2 : ShortestRouteBridge.dist 1 2 = 1 := by rw [dist_eq (by decide)]; decide
  have h3 : ShortestRouteBridge.dist 1 3 = 1 := by rw [dist_eq (by decide)]; decide
  have := h 2 3 (show ShortestRouteBridge.dist 1 2 = ShortestRouteBridge.dist 1 3 by rw [h2, h3])
  exact absurd this (by decide)

/-! ## P5. Return and trajectory inversion -/

open ReadoutHistoryBridge in
/-- gfy's trajectory knows the word: the decoder recovers it exactly. -/
theorem trajectory_knows_word :
    ∀ w : List Op, invertTrajectory (forwardTrajectory w) = some w :=
  invert_trajectory_exact

open ReadoutHistoryBridge in
/-- Hence the word is known from its trajectory. -/
theorem word_known_from_trajectory :
    KnownFrom forwardTrajectory (id : List Op → List Op) :=
  fun _ _ h => forwardTrajectory_injective h

open FanForestKnowsAt ReturnDuality in
/-- Return never restores the literal forest: after a split, no later execution, including
the Return of the split source, reaches the literal start. -/
theorem return_not_literal_inverse (f : Forest) (s : ShortestRouteBridge.Split) (v : Addr) (ms : List Move) :
    exec (splitAt f s v) ms ≠ f :=
  no_literal_return f s v ms

end PredictedUntested
