# Preregistration 001: model-of-mathematics predictions, batch 001

Recorded by Grok Bot on Tuesday, Dec 29, 2026 (America/New_York), on branch `bridges/gln-overlap`, before any proof or test of the links below was attempted. At the time of writing, the branch was at `1598b7b`, and no Lean file, script or note about these links existed.

Purpose, in the user's words: "to model mathematics itself". The candidate laws are Grok Bot's modeling choices, not claims of the paper, gln, gfy-proofs or Gershenfeld's book. The root assumption that all of math is connected guided the search and is not evidence.

## Commitment

- The outcome of each link below will be judged against the criteria written for it in this file, and against nothing else.
- **Changing these criteria after this commit is not allowed.** If a criterion turns out to be ambiguous or impossible to apply, the link is recorded as "undecidable under the preregistered criterion", with the reason. It is not rewritten.
- Any amendment goes in a separate, dated file (`preregistration-001-amendment-YYYY-MM-DD.md`) that quotes the original text. An amendment cannot change how an outcome that is already known is scored.
- The features below were coded before any test. If a later test shows that a feature was coded wrongly, the preregistered prediction still stands as written, and the miscoded feature is reported alongside it.
- `preregistration-001.json` holds the same predictions in machine-readable form. If the two files disagree, this Markdown file governs.

## The laws being tested

Features, as in `features.json`:

- `ft`: the link's candidate relation is a factor-through / determination relation ("a quantity is known from a view exactly when it factors through it").
- `exact`: the link's candidate relation is an exact shared invariant (the same function, count, optimum or identity on both sides).
- `generic`: the shared shape is merely generic, in the sense of `ModelOfMath.lean`'s `generic_factor_through` (every constant quantity is known from every view, every view is known from itself) or of a broad schema such as "a step that can be undone", "a recurrence" or "a lossless encoding".

Rules:

- **L0**, the original factor-through-only law: predict *bridge* iff `ft = 1`.
- **L1**, the refined law: predict *bridge* iff (`ft = 1` or `exact = 1`) and `generic = 0`.

"Bridge" means the positive class of `graph.json`: *Proved bridge* or *Created bridge*. "Non-bridge" means *Analogy with proved separating fact*.

## Outcome labels and the general rule

Each link states its own bridge criterion and analogy criterion. In addition:

- A link is a **bridge** only if its bridge criterion is proved in Lean (no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`) and its analogy criterion is not proved.
- A link is a **non-bridge** only if its analogy criterion is proved in Lean and its bridge criterion is not.
- If both are proved, or neither is, the outcome is **undecidable under the preregistered criterion**. Undecidable links are excluded from the accuracy count and reported separately.
- A bridge whose confirming theorem is an immediate unfolding of an existing definition or theorem is still a bridge, but it is marked **weak**, as P1–P3 were in `predictions.md`. Weakness does not change the hit/miss scoring.
- Scope: the live-graph model is the one in `FanForestKnowsAt.lean`. Encodings chosen for a test must be stated in the test file. An encoding may not be chosen so that it makes the criterion true or false by construction; if the only available encoding does that, the outcome is undecidable.

## Excluded from this batch

- The 21 edges E01–E21 in `graph.json`.
- Predictions P1–P5 in `predictions.md`, which are already tested.
- Links already settled inside existing files, even though they are not separate edges: the §05 lane swap versus `dualP` / `1 − s` (`swapLanes_dualP`, `swapLanes_reflect`), Return versus gfy-proofs reversible pebbling (`ret_validRevStep`, `return_narrower_than_pebbling`), and Theorem 4 in general form (`equivariant_choice`).

## Summary

| id | candidate link | ft | exact | generic | L0 predicts | L1 predicts | confidence in L1 | risky? |
|---|---|---|---|---|---|---|---|---|
| N01 | §07 donor receipts and gln's KnowsAt | 1 | 0 | 0 | bridge | bridge | 0.65 | no |
| N02 | §A.5 bare move-kind words and addressed runs | 1 | 0 | 0 | bridge | bridge | 0.35 | yes: L1 says bridge, analogy expected |
| N03 | §10 nested-return causal depth and shortest-route distance | 0 | 1 | 0 | non-bridge | bridge | 0.55 | yes: L0 and L1 disagree |
| N04 | §03 product schedules and the shortest D/T word | 0 | 1 | 0 | non-bridge | bridge | 0.30 | yes: L1 says bridge, analogy expected |
| N05 | §A.5 state closure and history closure | 0 | 0 | 1 | non-bridge | non-bridge | 0.80 | no |
| N06 | gfy-proofs unfinished-binary thirds recurrence and gln's two-step recursion | 0 | 0 | 1 | non-bridge | non-bridge | 0.70 | no |
| N07 | Theorem 3 lossless serialization and gfy-proofs trajectory inversion | 0 | 1 | 1 | non-bridge | non-bridge | 0.55 | yes: exact invariant present but judged generic |
| N08 | §A.3 incoming certificate width and delivered box width | 0 | 0 | 1 | non-bridge | non-bridge | 0.80 | no |
| N09 | §10 comparator rails and §02 signed lanes | 0 | 0 | 1 | non-bridge | non-bridge | 0.65 | no |
| N10 | §A.6 direct-bond shape match and forward-move selection | 1 | 0 | 0 | bridge | bridge | 0.25 | yes: L1 says bridge, analogy expected |

L1 predicts 5 bridges and 5 non-bridges. L0 predicts 3 bridges and 7 non-bridges. Four predictions are marked risky.

---

## N01. §07 donor receipts and gln's KnowsAt

- **Sides.** Paper §07 and §A.6: a computed donor's plan can be extracted from its actual live receipts by the released composition layer, while "replacing z by an equal readout does not erase receipt shape". Other side: gln's `KnowsAt`, equivalently `KnownFrom` in `ModelOfMath.lean`.
- **Bridge criterion.** In the live-graph model, with donor receipts produced by D/T builds: (a) `KnownFrom receiptShape donorPlan`, where `receiptShape` reads the donor's stored receipt tree and `donorPlan` is the D/T plan it records; and (b) `¬ KnownFrom valueReadout donorPlan`, with two donor receipts of equal leaf count but different recorded plans (for example the raw 4/2 of W20 against 2). Both must hold.
- **Analogy criterion.** A proof that `¬ KnownFrom receiptShape donorPlan` for the receipt shape as stored, or that (a) holds only because `donorPlan` is constant on the donors considered.
- **Features.** ft = 1, exact = 0, generic = 0. The relation is determination of a plan by a record, and the receipt tree is not a view that every quantity factors through.
- **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.65. It may turn out weak, like P2.

## N02. §A.5 bare move-kind words and addressed runs

- **Sides.** Paper §A.5: a bare word is a sequence of move kinds, and an addressed run supplies addresses. The paper reports that, at depth seven, 4,058 of 4,175 bare words reach more than one endpoint state. That report is the reason this link is expected to be an analogy. It is not a Lean result, and the criterion below must be proved in Lean.
- **Bridge criterion.** For a declared finite menu and starting state, the endpoint state key (L, F, B) is known from the bare word: `KnownFrom bareWord endpointState` on legal addressed runs, meaning any two legal addressed runs with the same bare word end in the same state key.
- **Analogy criterion.** An explicit bare word with two legal addressed runs from the same starting state that end in different state keys, for example one that restores both operands and one that leaves a hold in place.
- **Features.** ft = 1, exact = 0, generic = 0. The candidate relation is determination of the endpoint by the word.
- **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.35. **Risky:** L1 predicts a bridge, but an analogy is expected.

## N03. §10 nested-return causal depth and shortest-route distance

- **Sides.** Paper §10: in a chain of nested fans, only the innermost fan is terminal, and return order carries the remaining causal depth without a numeric counter. Other side: the shortest-route distance of `ShortestRoute.lean`.
- **Bridge criterion.** For a chain of k nested fans built from the seed by D/T splits, the number of Return steps in a maximal return-only run equals k, and k equals the shortest-route length of the build word, `ShortestRouteBridge.dist 1 (leaves)`, whenever the build word is a shortest word. Both equalities must be proved for every k.
- **Analogy criterion.** A forest reachable by D/T splits in which the length of a maximal return-only run differs from the number of receipts, or differs from the shortest-route distance of its leaf count; for example a forest with two sibling fans, where returns can happen in either order.
- **Features.** ft = 0, exact = 1, generic = 0. The candidate relation is equality of two lengths.
- **L0:** non-bridge. **L1:** bridge. **Confidence in L1:** 0.55. **Risky:** the two laws disagree, and branching may separate the lengths.

## N04. §03 product schedules and the shortest D/T word

- **Sides.** Paper §03: a product instantiates the donor plan at each receiver socket, and "minimizing a count and preserving a factorization are different problems". Other side: Theorem 1, shortest length ⌈(n − 1)/2⌉, as routing in `ShortestRoute.lean`.
- **Definitions fixed now.** `prodLen m n` is the least number of D/T splits that builds m·n leaves from the seed by first building m receiver sockets and then instantiating one fixed donor plan with n leaves at each of the m original sockets. `shortLen n = ⌈(n − 1)/2⌉`.
- **Bridge criterion.** `∀ m n, 1 ≤ m → 1 ≤ n → prodLen m n = shortLen (m * n)`.
- **Analogy criterion.** `∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ shortLen (m * n) < prodLen m n`.
- **Features.** ft = 0, exact = 1, generic = 0. The candidate relation is equality of two optima.
- **L0:** non-bridge. **L1:** bridge. **Confidence in L1:** 0.30. **Risky:** L1 predicts a bridge, but an analogy is expected.

## N05. §A.5 state closure and history closure

- **Sides.** Paper §A.5: "State closure is not history closure." Later cuts find no new state under a fixed menu, while cycles and an idempotent B still produce additional addressed histories.
- **Bridge criterion.** Under a declared finite menu, there is a depth D such that every addressed history of length greater than D repeats a state key already seen **and** the set of distinct addressed histories is finite.
- **Analogy criterion.** Under a declared finite menu, the reachable state keys are finite, but there are addressed histories of arbitrarily great length that are all distinct, for example by repeating a cycle or an idempotent B.
- **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "an enumeration that closes", which is broad.
- **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.80.

## N06. gfy-proofs unfinished-binary thirds recurrence and gln's two-step recursion

- **Sides.** gfy-proofs `ShadowsSpace001Thirds.lean`: a₀ = 0, aₙ₊₁ = 4aₙ + 2, with denominator 4ⁿ. Other side: the two-step recursion `character` used in `FrontierBIncrement.lean` (E11), `c(m) = t·c(m−1) − d·c(m−2)`.
- **Bridge criterion.** There exist fixed t, d and an index shift s such that aₙ = character t d (n + s) for all n, or aₙ equals the weighted D/T word count `total a b` of `FrontierBIncrement.lean` for some fixed weights.
- **Analogy criterion.** For all t, d and all shifts s, the sequence (aₙ) does not satisfy aₙ₊₂ = t·aₙ₊₁ − d·aₙ for every n; or a proved difference in growth, for example aₙ / 4ⁿ → 2/3 while the normalized two-step character behaves differently.
- **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "a linear recurrence".
- **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.70.

## N07. Theorem 3 lossless serialization and gfy-proofs trajectory inversion

- **Sides.** Paper Theorem 3: every admitted word has exactly one parse, and re-encoding the parse gives the original word. Other side: gfy-proofs `ShadowsSpace001Coupling.lean`, `invert_trajectory_exact`, where the trajectory determines the word.
- **Bridge criterion.** A map between parsed wire words and trajectories that is bijective onto its image and commutes with decoding on both sides, and that preserves intermediate structure: each prefix of the word corresponds to a prefix of the trajectory.
- **Analogy criterion.** A proof that no such structure-preserving correspondence exists, for example because the wire grammar's sorts (N, O, E) give words whose prefixes are not steps of a trajectory, or because one encoding distinguishes words that the other identifies.
- **Features.** ft = 0, exact = 1, generic = 1. Both sides are lossless encodings, an exact shared property, but "lossless encoding" is judged a generic shape.
- **L0:** non-bridge. **L1:** non-bridge, because generic = 1. **Confidence in L1:** 0.55. **Risky:** an exact invariant is present, and the verdict depends on the genericity judgment.

## N08. §A.3 incoming certificate width and delivered box width

- **Sides.** Paper §A.3: the stop test reads the incoming width win, while the delivered box is rounded outward to a grid. In the hypot(3, 4) fixture the incoming width passed ε = 1/16, but the delivered box [79/16, 81/16] has width 1/8. That report is the reason an analogy is expected. The criterion must still be proved in Lean with exact rationals.
- **Bridge criterion.** For every rational enclosure, tolerance and grid in the §A.3 procedure, the delivered width is at most the incoming width, or at most ε whenever the incoming width is at most ε.
- **Analogy criterion.** Exact rational values of an incoming enclosure, tolerance and grid for which the incoming width is at most ε but the delivered width is greater than ε.
- **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "a width budget", as in E18.
- **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.80.

## N09. §10 comparator rails and §02 signed lanes

- **Sides.** Paper §10: two complementary rails whose exits become enabled exactly when P ≤ Q and when Q < P. Other side: paper §02: two ordered ports P, N read as |P| − |N|.
- **Bridge criterion.** A map from comparator inputs (P, Q) to signed lanes that sends the verdict (which exit opens) to the sign of the lane readout, is bijective on the relevant inputs, and preserves the swap: exchanging the rails corresponds to exchanging the lanes, and the tie cases match.
- **Analogy criterion.** A proved mismatch, for example that the verdict is a Boolean with no zero value while the lane readout takes the value 0, or that the verdict depends on P − Q through a threshold that no lane swap reproduces on ties.
- **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "two sides".
- **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.65.

## N10. §A.6 direct-bond shape match and forward-move selection

- **Sides.** Paper §A.6 and §07: direct spare-to-receiver bonds "do not discriminate between D and T at a terminal receiver", and even an exact shape match does not disable another split. Other side: the question of whether the next forward move is known from the bonds.
- **Bridge criterion.** In the live-graph model with direct bonds, the legality or the choice of the next split (D or T) at a terminal receiver is known from the bond incidence: `KnownFrom bondView nextSplit`, and the bonds rule out one of D or T at an exact shape match.
- **Analogy criterion.** A terminal receiver with an exact shape match at which both D and T are legal, so `¬ KnownFrom bondView nextSplit`.
- **Features.** ft = 1, exact = 0, generic = 0. The candidate relation is determination of the next move by the bonds.
- **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.25. **Risky:** L1 predicts a bridge, but the paper's replay suggests an analogy.

---

## Scoring plan (fixed now)

After the tests, report for L0 and for L1: hits, misses and undecidable links, both over all decidable links and over the four risky links alone. Report weak bridges separately. Do not refit either law on this batch before reporting.
