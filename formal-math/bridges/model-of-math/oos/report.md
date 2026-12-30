# Out-of-sample test of the refined bridge law

Grok Bot, Dec 29, 2026. Modeling choices, feature coding and ground-truth labels are Grok Bot's.

## Question

Does the refined law L1, fitted to our own 21 links (20/21 there), predict whether links we did not build are genuine bridges or only analogies? L1 predicts "bridge" iff the two sides share (a) a factor-through relation or (b) an exact shared invariant, and (c) the shared shape is not generic. Comparisons: L0, the original law (bridge iff a), and the baseline of always predicting "bridge".

## Data

45 external links, listed in `predictions.json` with a citation each. 31 cite Mathlib declarations, checked by grep in the local Mathlib clone (read only). The rest cite papers or books found by web search. Links dropped for lack of a verified citation: none of the final 45; the field-with-one-element link was left out because I could not confirm a specific Kapranov–Smirnov reference.

Ground truth (`truth.json`): bridge = a proved theorem identifies structures across the areas; analogy = a resemblance without such a theorem, or with a known separating fact. Result: 37 bridges, 8 analogies (O35 function field/number field, O36 knots/primes, O37 Baez–Stay Rosetta stone, O38 thermodynamic vs information entropy, O39 zeta zeros vs random matrices, O40 Deninger, O41 Connes, O43 Nielsen–Schreier vs covering spaces).

## Procedure and its limits

- `predictions.json` holds the brief claimed-connection text, the features and the predictions. Its sha256 (605f468a…a5b9) was written to `SEALED.txt` at 20:57:58 EST, before `truth.json` existed (20:58:29 EST). The hash still matches.
- The seal only shows the predictions were not edited after the truth was written. The same agent wrote the descriptions, coded the features and assigned the truth, and already knew most of these famous results. This is not a blind test.
- The sample is unbalanced and chosen by me: famous bridges are easy to find, famous analogies less so. Always predicting "bridge" already scores 82%.
- 16 links are flagged ambiguous in `truth.json` (definitional correspondences, tool-of-proof links, contested entropy identity, dictionary analogies with proved partial analogues, and O45, which overlaps our training link E07 on classical shadows).

## Scores

| rule | correct | accuracy | bootstrap 95% CI | bridge: pred bridge / pred analogy | analogy: pred bridge / pred analogy |
|---|---|---|---|---|---|
| L1 refined | 42/45 | 0.933 | [0.844, 1.000] | 36 / 1 | 2 / 6 |
| L0 factor-through only | 20/45 | 0.444 | [0.311, 0.600] | 12 / 25 | 0 / 8 |
| baseline always bridge | 37/45 | 0.822 | [0.711, 0.933] | 37 / 0 | 8 / 0 |

Paired bootstrap differences: L1 − baseline +0.111, CI [0.000, 0.222]; L1 − L0 +0.489, CI [0.311, 0.667]; L0 − baseline −0.378, CI [−0.600, −0.156].

Balanced accuracy (mean of sensitivity and specificity): L1 0.86, L0 0.66, baseline 0.50.

Excluding the 16 ambiguous links (29 left, 3 analogies): L1 28/29 = 0.966 [0.897, 1.000]; L0 12/29 = 0.414; baseline 26/29 = 0.897. Excluding only O45: L1 41/44 = 0.932.

Full output: `score.out`, produced by `score.py`.

## Failures

L1 misses three links:

1. **O17, Dirichlet's theorem (primes in arithmetic progressions via L-functions).** Truth bridge, L1 predicted analogy. I coded a = b = 0 because the claimed connection states an infinitude result proved with L-functions, not an identification of two structures. The link is real, but it is a "tool of proof" link: one area supplies the method for a theorem in the other. L1 has no feature for that.
2. **O35, function field / number field analogy.** Truth analogy, L1 predicted bridge. I coded b = 1 because the two sides have zeta functions, class groups and so on that correspond. But corresponding objects with the same name or role are not an exact shared invariant. The coding of (b) was too loose, and the description I wrote invited it.
3. **O39, pair correlation of zeta zeros vs random matrices.** Truth analogy, L1 predicted bridge. The claimed connection asserts the same pair-correlation function, so b = 1 was coded, but the equality is conjectured, not proved. L1 looks only at the form of the shared structure, not at whether it is established.

L0 misses 25 bridges, all links carried by an identity, isomorphism or equivalence rather than a determination relation (Poisson summation, theta, Stone duality, modularity, moonshine, and so on). It correctly rejects all 8 analogies, but so would any rule that rarely says "bridge".

## What this suggests

- The out-of-sample result supports L1 over L0, as the in-sample fit did: most genuine bridges are identities, isomorphisms or equivalences, not factor-through relations. But L1 beats the always-bridge baseline only modestly, and the CI for the difference reaches 0.000. With 8 analogies, the test has little power.
- Two revisions are suggested by the failures:
  - Tighten (b): count an exact shared invariant only when a stated equality, isomorphism or equivalence is claimed, not when two sides have corresponding objects of the same kind. This would fix O35.
  - Separate "claimed" from "proved": the law predicts whether a claimed connection has the form of a bridge, not whether it has been proved. Conjectured identities (O39) should be scored as predictions about form, or held out.
  - Consider a fourth relation, "one area supplies the proof method for the other" (O17).
- A stronger test needs more analogies, links chosen by someone else, and feature coding by a checker who has not seen the law.

## Files

- `predictions.json`, `SEALED.txt`: sealed predictions and hash.
- `truth.json`: ground truth with a source and ambiguity flag per link.
- `score.py`, `score.out`: scoring, confusion matrices, bootstrap CIs.
- `mathlib_grep.txt`, `mg.sh`, `pats.txt`: Mathlib grep evidence.
