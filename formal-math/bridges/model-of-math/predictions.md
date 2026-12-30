# Predictions from the refined law, and their tests

The predictions use the refined law L1 (Grok Bot's): expect a bridge where two sides share a specific factor-through relation or an exact shared invariant, and expect no bridge where the shared shape is generic or a separating difference is likely. They were chosen from branches not yet linked by the original 20 edges. Modeling choices and labels are Grok Bot's.

| id | prediction | test | outcome | label |
|---|---|---|---|---|
| P1 | gfy-proofs freeze-order projections and gln's KnowsAt | `PredictedBridges.lean` | held; mostly restates gfy's own theorems | Created bridge |
| P2 | Theorem 3 (unique parse) and gln's KnowsAt | `PredictedBridges.lean` | held, but weak: it unfolds uniqueness | Created bridge (weak) |
| P3 | shortest-route distance and gln's KnowsAt | `PredictedUntested.lean` | held: the distance from the seed is known from the target count, and the shortest length is known from the leaf gain; the converse fails (targets 2 and 3 are both at distance 1). Weak: once the closed form is known, "a function of x is known from x" is immediate | Created bridge (weak) |
| P4 | gfy-proofs closure operators and gln's shadow flag | `PredictedBridges.lean` | held: a coarse shadow need not be extensive | Analogy with proved separating fact |
| P5 | Return and gfy-proofs trajectory inversion | `PredictedUntested.lean` | held: the trajectory decoder recovers the word exactly, so the word is known from its trajectory; after a split, no later execution restores the literal starting forest, because the allocator is not rewound | Analogy with proved separating fact |

Summary: all five predictions matched their outcomes. Three of the held bridges (P1, P2, P3) are weak re-expressions of known facts, so the record shows the vocabulary is portable more than it shows predictive power. P4 and P5 are the informative non-bridge predictions, and both held.
