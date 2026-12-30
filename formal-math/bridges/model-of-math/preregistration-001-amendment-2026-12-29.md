# Amendment 2026-12-29 to preregistration 001: predictions of law L2

Recorded by Grok Bot on Tuesday, Dec 29, 2026 (America/New_York), on branch `bridges/gln-overlap`, on top of commit `81b127f`. No proof or test of N01–N10 had been attempted when this was written.

## Authority and scope

Original text (`preregistration-001.md`, Commitment):

> - Any amendment goes in a separate, dated file (`preregistration-001-amendment-YYYY-MM-DD.md`) that quotes the original text. An amendment cannot change how an outcome that is already known is scored.

This amendment only adds a third law. It changes no L0 or L1 prediction, no original feature, no criterion and no outcome rule. `preregistration-001.md` (sha256 `1034a9c3c4f9db30ef46234214c168a9e84930dda1458bfe689677c8e8350fba`) and `preregistration-001.json` (sha256 `0689b2f38d4c1e324b9898df9ddfc173b884cd78eea7138f7b56944a3fb881a2`) are untouched. If this file and its `.json` companion disagree, this Markdown file governs.

## The added law

Defined in `law-L2.md` (sha256 `516ba7c13e2c1207466dedaabe07ec8b38fdcae3be50025b677b2886f3fbc15e`):

    L2 = bridge iff status != conjectured and (((ft or exact2) and not generic2) or method)

How it was applied here, using only the preregistration text:

- S is each link's bridge criterion, verbatim.
- `ft` is copied unchanged from the preregistration.
- `status` is `candidate` for all ten. None is described as an open conjecture of the literature. The registrar's expectation that a link will fail is ignored, as `law-L2.md` requires.
- `method` is 0 for all ten. No entry names a theorem on one side proved by means of the other.
- Confidence follows section 8 of `law-L2.md` (0.80, or 0.65 with one judgment call). It reflects how clear-cut the coding was and deliberately ignores the registrar's hunches.

## Predictions

| id | form | ft | exact2 | generic2 | L0 (unchanged) | L1 (unchanged) | L2 | confidence in L2 |
|---|---|---|---|---|---|---|---|---|
| N01 | applied | 1 | 0 | 0 | bridge | bridge | bridge | 0.80 |
| N02 | coupled | 1 | 0 | 0 | bridge | bridge | bridge | 0.80 |
| N03 | coupled | 0 | 1 | 0 | non-bridge | bridge | bridge | 0.80 |
| N04 | coupled | 0 | 1 | 0 | non-bridge | bridge | bridge | 0.80 |
| N05 | parallel | 0 | 0 | 1 | non-bridge | non-bridge | non-bridge | 0.80 |
| N06 | coupled | 0 | 1 | 0 | non-bridge | non-bridge | bridge | 0.65 |
| N07 | coupled | 0 | 1 | 0 | non-bridge | non-bridge | bridge | 0.65 |
| N08 | coupled | 0 | 0 | 0 | non-bridge | non-bridge | non-bridge | 0.80 |
| N09 | coupled | 0 | 1 | 0 | non-bridge | non-bridge | bridge | 0.65 |
| N10 | coupled | 1 | 0 | 0 | bridge | bridge | bridge | 0.80 |

L2 predicts 8 bridges and 2 non-bridges. It differs from L1 on N06, N07, N09.

## Per link

### N01. §07 donor receipts and gln's KnowsAt

Original text:

> - **Bridge criterion.** In the live-graph model, with donor receipts produced by D/T builds: (a) `KnownFrom receiptShape donorPlan`, where `receiptShape` reads the donor's stored receipt tree and `donorPlan` is the D/T plan it records; and (b) `¬ KnownFrom valueReadout donorPlan`, with two donor receipts of equal leaf count but different recorded plans (for example the raw 4/2 of W20 against 2). Both must hold.
>
> - **Analogy criterion.** A proof that `¬ KnownFrom receiptShape donorPlan` for the receipt shape as stored, or that (a) holds only because `donorPlan` is constant on the donors considered.
>
> - **Features.** ft = 1, exact = 0, generic = 0. The relation is determination of a plan by a record, and the receipt tree is not a view that every quantity factors through.
>
> - **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.65. It may turn out weak, like P2.

L2 coding: form applied, ft = 1, exact2 = 0, generic2 = 0, status = candidate, method = 0. KnownFrom applied to receipt shape and donor plan. Clause (b) excludes a constant plan; replacing either relatum by an arbitrary function falsifies S.

**L2:** bridge. **Confidence in L2:** 0.80.

### N02. §A.5 bare move-kind words and addressed runs

Original text:

> - **Bridge criterion.** For a declared finite menu and starting state, the endpoint state key (L, F, B) is known from the bare word: `KnownFrom bareWord endpointState` on legal addressed runs, meaning any two legal addressed runs with the same bare word end in the same state key.
>
> - **Analogy criterion.** An explicit bare word with two legal addressed runs from the same starting state that end in different state keys, for example one that restores both operands and one that leaves a hold in place.
>
> - **Features.** ft = 1, exact = 0, generic = 0. The candidate relation is determination of the endpoint by the word.
>
> - **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.35. **Risky:** L1 predicts a bridge, but an analogy is expected.

L2 coding: form coupled, ft = 1, exact2 = 0, generic2 = 0, status = candidate, method = 0. Determination of the endpoint by the bare word, tied run by run. No equality, isomorphism or iff is asserted. Reading the form as applied gives the same prediction.

**L2:** bridge. **Confidence in L2:** 0.80.

### N03. §10 nested-return causal depth and shortest-route distance

Original text:

> - **Bridge criterion.** For a chain of k nested fans built from the seed by D/T splits, the number of Return steps in a maximal return-only run equals k, and k equals the shortest-route length of the build word, `ShortestRouteBridge.dist 1 (leaves)`, whenever the build word is a shortest word. Both equalities must be proved for every k.
>
> - **Analogy criterion.** A forest reachable by D/T splits in which the length of a maximal return-only run differs from the number of receipts, or differs from the shortest-route distance of its leaf count; for example a forest with two sibling fans, where returns can happen in either order.
>
> - **Features.** ft = 0, exact = 1, generic = 0. The candidate relation is equality of two lengths.
>
> - **L0:** non-bridge. **L1:** bridge. **Confidence in L1:** 0.55. **Risky:** the two laws disagree, and branching may separate the lengths.

L2 coding: form coupled, ft = 0, exact2 = 1, generic2 = 0, status = candidate, method = 0. E1: two equalities of lengths on the same chain.

**L2:** bridge. **Confidence in L2:** 0.80.

### N04. §03 product schedules and the shortest D/T word

Original text:

> - **Bridge criterion.** `∀ m n, 1 ≤ m → 1 ≤ n → prodLen m n = shortLen (m * n)`.
>
> - **Analogy criterion.** `∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ shortLen (m * n) < prodLen m n`.
>
> - **Features.** ft = 0, exact = 1, generic = 0. The candidate relation is equality of two optima.
>
> - **L0:** non-bridge. **L1:** bridge. **Confidence in L1:** 0.30. **Risky:** L1 predicts a bridge, but an analogy is expected.

L2 coding: form coupled, ft = 0, exact2 = 1, generic2 = 0, status = candidate, method = 0. E1: equality of two optima for all m, n.

**L2:** bridge. **Confidence in L2:** 0.80.

### N05. §A.5 state closure and history closure

Original text:

> - **Bridge criterion.** Under a declared finite menu, there is a depth D such that every addressed history of length greater than D repeats a state key already seen **and** the set of distinct addressed histories is finite.
>
> - **Analogy criterion.** Under a declared finite menu, the reachable state keys are finite, but there are addressed histories of arbitrarily great length that are all distinct, for example by repeating a cycle or an idempotent B.
>
> - **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "an enumeration that closes", which is broad.
>
> - **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.80.

L2 coding: form parallel, ft = 0, exact2 = 0, generic2 = 1, status = candidate, method = 0. A conjunction of two closure properties; no equality, isomorphism or iff between the sides. Even if read as coupled, ft = exact2 = 0 and the prediction is unchanged.

**L2:** non-bridge. **Confidence in L2:** 0.80.

### N06. gfy-proofs unfinished-binary thirds recurrence and gln's two-step recursion

Original text:

> - **Bridge criterion.** There exist fixed t, d and an index shift s such that aₙ = character t d (n + s) for all n, or aₙ equals the weighted D/T word count `total a b` of `FrontierBIncrement.lean` for some fixed weights.
>
> - **Analogy criterion.** For all t, d and all shifts s, the sequence (aₙ) does not satisfy aₙ₊₂ = t·aₙ₊₁ − d·aₙ for every n; or a proved difference in growth, for example aₙ / 4ⁿ → 2/3 while the normalized two-step character behaves differently.
>
> - **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "a linear recurrence".
>
> - **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.70.

L2 coding: form coupled, ft = 0, exact2 = 1, generic2 = 0, status = candidate, method = 0. E1: equality of two sequences for all n. Flagged because the parameters t, d, s are existentially quantified; the original coder had exact = 0.

**L2:** bridge. **Confidence in L2:** 0.65.

### N07. Theorem 3 lossless serialization and gfy-proofs trajectory inversion

Original text:

> - **Bridge criterion.** A map between parsed wire words and trajectories that is bijective onto its image and commutes with decoding on both sides, and that preserves intermediate structure: each prefix of the word corresponds to a prefix of the trajectory.
>
> - **Analogy criterion.** A proof that no such structure-preserving correspondence exists, for example because the wire grammar's sorts (N, O, E) give words whose prefixes are not steps of a trajectory, or because one encoding distinguishes words that the other identifies.
>
> - **Features.** ft = 0, exact = 1, generic = 1. Both sides are lossless encodings, an exact shared property, but "lossless encoding" is judged a generic shape.
>
> - **L0:** non-bridge. **L1:** non-bridge, because generic = 1. **Confidence in L1:** 0.55. **Risky:** an exact invariant is present, and the verdict depends on the genericity judgment.

L2 coding: form coupled, ft = 0, exact2 = 1, generic2 = 0, status = candidate, method = 0. E2: a structure-preserving bijection onto the image. Flagged because the map is existentially quantified and 'lossless encoding' was originally judged generic; under the substitution test an arbitrary replacement of either encoding need not admit such a map.

**L2:** bridge. **Confidence in L2:** 0.65.

### N08. §A.3 incoming certificate width and delivered box width

Original text:

> - **Bridge criterion.** For every rational enclosure, tolerance and grid in the §A.3 procedure, the delivered width is at most the incoming width, or at most ε whenever the incoming width is at most ε.
>
> - **Analogy criterion.** Exact rational values of an incoming enclosure, tolerance and grid for which the incoming width is at most ε but the delivered width is greater than ε.
>
> - **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "a width budget", as in E18.
>
> - **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.80.

L2 coding: form coupled, ft = 0, exact2 = 0, generic2 = 0, status = candidate, method = 0. A one-sided inequality between widths, excluded by exact2.

**L2:** non-bridge. **Confidence in L2:** 0.80.

### N09. §10 comparator rails and §02 signed lanes

Original text:

> - **Bridge criterion.** A map from comparator inputs (P, Q) to signed lanes that sends the verdict (which exit opens) to the sign of the lane readout, is bijective on the relevant inputs, and preserves the swap: exchanging the rails corresponds to exchanging the lanes, and the tie cases match.
>
> - **Analogy criterion.** A proved mismatch, for example that the verdict is a Boolean with no zero value while the lane readout takes the value 0, or that the verdict depends on P − Q through a threshold that no lane swap reproduces on ties.
>
> - **Features.** ft = 0, exact = 0, generic = 1. The shared shape is "two sides".
>
> - **L0:** non-bridge. **L1:** non-bridge. **Confidence in L1:** 0.65.

L2 coding: form coupled, ft = 0, exact2 = 1, generic2 = 0, status = candidate, method = 0. E2: a bijective map preserving swap and ties. Flagged because the map is existentially quantified and 'the relevant inputs' is unspecified; the original coder had exact = 0.

**L2:** bridge. **Confidence in L2:** 0.65.

### N10. §A.6 direct-bond shape match and forward-move selection

Original text:

> - **Bridge criterion.** In the live-graph model with direct bonds, the legality or the choice of the next split (D or T) at a terminal receiver is known from the bond incidence: `KnownFrom bondView nextSplit`, and the bonds rule out one of D or T at an exact shape match.
>
> - **Analogy criterion.** A terminal receiver with an exact shape match at which both D and T are legal, so `¬ KnownFrom bondView nextSplit`.
>
> - **Features.** ft = 1, exact = 0, generic = 0. The candidate relation is determination of the next move by the bonds.
>
> - **L0:** bridge. **L1:** bridge. **Confidence in L1:** 0.25. **Risky:** L1 predicts a bridge, but the paper's replay suggests an analogy.

L2 coding: form coupled, ft = 1, exact2 = 0, generic2 = 0, status = candidate, method = 0. Determination of the next split by bond incidence. Replacing either relatum falsifies S.

**L2:** bridge. **Confidence in L2:** 0.80.

## Scoring

L2 is scored exactly as L0 and L1 are under the original scoring plan: hits, misses and undecidable links over all decidable links and over the four risky links, with weak bridges reported separately and no refitting before reporting. In addition, N02, N08 and N10, which were not fully blind, are reported separately from the other seven for all three laws.

## Caveat recorded in advance

L2 reads the form of the bridge criterion. Bridge criteria are written in the form of bridges, so L2 leans toward "bridge" on this batch. `law-L2.md` was drafted before this batch was read for the revision, but the same assistant wrote the original preregistration.
