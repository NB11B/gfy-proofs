# Model of mathematics: bridge graph and the factor-through law

Purpose, in the user's words: "to model mathematics itself". This note treats the 20 labeled links between the shadow-operator paper, gfy-proofs, gln and classical shadows as observations, and asks whether a simple law predicts which candidate links held.

Everything about the model is a modeling choice of Grok Bot: the nodes, the feature coding, the refined law and the predictions. None of it is claimed by the paper, by gln, or by Gershenfeld's book. The root assumption that all of math is connected guided the search and is not evidence.

## Files

- `graph.json`: 32 nodes and the 20 labeled edges. Each edge records its label, the relation used, a relation class, directionality, reversibility, and the Lean file or note it comes from. `ComparatorReverse.lean` studies the same link as `ComparatorModel.lean`, so it is not a 21st edge.
- `features.json`: the hand-coded features of each edge.
- `fit_model.py`, `fit_model.out`: scoring, confusion matrices, logistic fits and leave-one-out.
- `../ModelOfMath.lean`: the general statements behind the law.
- `../PredictedBridges.lean`: tests of three predictions.
- `predictions.md`: the predictions and their outcomes.
- `book-summary.md`: OCR status and the relevant chapters of Gershenfeld.

## The 20 links

| id | link | label |
|---|---|---|
| E01 | readout vs history, gln entropy | Proved bridge |
| E02 | shortest word as shortest route | Proved bridge |
| E03 | routing with blockers, tolls, extra moves | Proved bridge |
| E04 | combined weighted routing | Proved bridge |
| E05 | fan forests and KnowsAt | Proved bridge |
| E06 | Return vs functional-equation duality | Analogy with proved separating fact |
| E07 | readouts and classical shadows | Created bridge |
| E08 | two-rail comparator and KnowsAt | Proved bridge |
| E09 | T (tripling) and symmetric powers | Proved bridge |
| E10 | multiplicity one | Analogy with proved separating fact |
| E11 | T's two-leaf increment and the Hecke recursion | Created bridge |
| E12 | §A.6 polynomials and finite determination | Created bridge |
| E13 | fan forests and tile arrays | Analogy with proved separating fact |
| E14 | shadow operators and gln's shadow flag | Analogy with proved separating fact |
| E15 | D and gln's doubling | Analogy with proved separating fact |
| E16 | B and gln's tensor bonds | Analogy with proved separating fact |
| E17 | template substitution and tensor products | Proved bridge |
| E18 | certified bounds and gln's certificates | Analogy with proved separating fact |
| E19 | occurrence identity and ladder operators | Analogy with proved separating fact |
| E20 | wire words and gln's circuits | Analogy with proved separating fact |

Counts: 8 Proved bridge, 3 Created bridge, 9 Analogy with proved separating fact. Positive class = the 11 bridges; negative class = the 9 analogies.

## The law, stated precisely

Candidate law L0, as proposed: a connection holds when the two sides share a factor-through structure, meaning that on each side some quantity is known from some view exactly when it factors through that view.

Scored as a classifier: predict "bridge" for an edge iff the relation the link uses is a factor-through / determination relation.

Result: L0 is no better than always predicting "bridge" (both 11/20). It misses six bridges that use other relations: the three routing links (E02–E04, shortest paths), the two counting identities (E09 symmetric powers, E11 Hecke recursion) and the product link (E17 substitution and tensors). It wrongly predicts three analogies that do share a factor-through relation but fail for another reason: E10 multiplicity one (the shared rigidity schema is generic, and the almost-everywhere form fails on finite forests), E14 shadow flag (the shadow keeps totals while a split raises them) and E16 bonds (the owner of a B matters).

So the earlier observation needs correcting: the factor-through relation carries the information-type bridges (E01, E05, E07, E08, E12), but not every proved link.

Refined law L1 (Grok Bot): a candidate connection holds when the two sides share a specific structure, either a factor-through relation or an exact shared invariant (the same function, count or optimum), and the shared shape is not merely generic.

Scored: 19/20. The one miss is E16 (B and tensor bonds), which shares a real factorization of the Return guard through one bit, yet is an analogy because the owner of a B matters and one B holds any number of endpoints.

Direction and reversibility: predicting "bridge" iff no direction or reversibility mismatch is recorded gives 18/20, missing E17 (a proved bridge even though tensor product is commutative and substitution is not) and E18 (an analogy with no such mismatch recorded). Combining it with L1 gives 19/20, missing E17.

## Caution about circularity

The feature "generic" is close to how the analogy label was defined ("both sides fit a generic shared shape, and Lean proves a substantive difference"). L1 therefore partly restates the labeling rule, and its 19/20 should not be read as a discovery. The features were coded by the same agent that assigned the labels. The three routing edges are one construction with two extensions, so they are not independent. With 20 points, and with these dependencies, the scores are indicative only.

## Model fitting, following the book

Gershenfeld's observational chapters recommend a simple model, judged by out-of-sample error (book pp. 113, 115–117, 147–148). Applied here:

- Majority baseline: 11/20.
- L0: 11/20.
- Logistic regression on the factor-through feature alone, leave-one-out: 5/20. The fitted weight on that feature is small, so the held-out predictions fall to the wrong side.
- Logistic regression on "specific shared structure", leave-one-out: 19/20.
- Searching 182 Boolean rules of at most two literals, and choosing the rule inside each leave-one-out fold: 17/20. The drop from 19/20 shows the cost of selecting among many rules on so little data.

The simple one-feature rule L1 is the best of these and is preferred over the larger logistic models, which do not improve leave-one-out accuracy.

## What Lean proves about the law

`ModelOfMath.lean` (19 theorems, no sorry):

- One criterion, several vocabularies: "known from a view" is equivalent to factoring through the view, to the existence of a decoder, to gln's `SeenBy` (KnowsAt), to the rigidity schema of the multiplicity-one bridge, and, for a deterministic readout, to the existence of an unbiased estimator.
- Direction: views form a preorder under refinement, and what a coarser view knows, a finer view knows. Refinement is not symmetric (identity vs parity).
- Transport obstruction: if an encoding carries views to views and quantities to quantities, with the quantity map separating values, then a quantity not known from its view cannot correspond to one that is known from its view. This is the abstract form of a separating fact based on failed determination.
- Reversibility: two views determine each other iff they agree on exactly the same pairs. Identity and parity are not mutually determining.
- Limit of the law: every constant quantity is known from every view, and every view is known from itself. So the bare presence of a factor-through structure is generic and cannot separate bridges from non-bridges. This matches L0's failure.

## Update: 21 edges

Edge E21, Schönhage storage modification machines versus multitape Turing machines for integer multiplication, is labeled Analogy with proved separating fact. See `../notes/cost-model-separation.md` and `../CostModelSeparation.lean`.

| rule | 20 edges | 21 edges | misses with 21 edges |
|---|---|---|---|
| majority baseline | 11/20 | 11/21 | all analogies |
| L0, proposed factor-through law | 11/20 | 12/21 | E02, E03, E04, E09, E10, E11, E14, E16, E17 |
| L1, refined law | 19/20 | 20/21 | E16 |
| L2, no direction or reversibility mismatch | 18/20 | 18/21 | E17, E18, E21 |
| logistic on "specific", leave-one-out | 19/20 | 20/21 | |
| Boolean rule selected within each fold, leave-one-out | 17/20 | 19/21 | |

E21 is coded as not factor-through, so L0 and L1 both predict a non-bridge and are right. L2 misses it because no direction or reversibility mismatch is recorded. The same caveats apply: small data, hand-coded features, and partial circularity of L1.
