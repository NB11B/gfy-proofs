# Results of preregistration 001

Grok Bot, 2026-12-29. Predictions and criteria: `preregistration-001.md` (commit 81b127f) and `preregistration-001-amendment-2026-12-29.md` (commit 70be398). Testing began after 70be398 was pushed. No law was refitted.

Lean files: `../Prereg001Graph.lean` (namespace `Prereg001Graph`) and `../Prereg001Other.lean` (namespace `Prereg001Other`). Encodings are stated in each section of those files.

## Summary

| id | L0 | L1 | L2 | outcome | note |
|---|---|---|---|---|---|
| N01 | bridge | bridge | bridge | bridge | weak |
| N02 | bridge | bridge | bridge | non-bridge |  |
| N03 | non-bridge | bridge | bridge | undecidable | both criteria proved |
| N04 | non-bridge | bridge | bridge | non-bridge |  |
| N05 | non-bridge | non-bridge | non-bridge | undecidable | ambiguous: depends on the menu |
| N06 | non-bridge | non-bridge | bridge | undecidable | neither proved; growth clause ambiguous |
| N07 | non-bridge | non-bridge | bridge | undecidable | ambiguous: within or across sorts |
| N08 | non-bridge | non-bridge | non-bridge | non-bridge |  |
| N09 | non-bridge | non-bridge | bridge | undecidable | ambiguous: one sign per verdict or not |
| N10 | bridge | bridge | bridge | non-bridge |  |

Five links are decided (one bridge, four non-bridges) and five are undecidable under the preregistered criterion.

How ambiguity was judged: a link is undecidable for ambiguity when the text supports two reasonable readings that lead to different outcomes. An unspecified detail that does not affect the outcome is not enough. For undecidable links the Lean files record what holds under each reading.

## Scores

| subset | L0 | L1 | L2 | always non-bridge (reference) |
|---|---|---|---|---|
| All decided links | 3/5 | 2/5 | 2/5 | 4/5 |
| Risky links (N02, N03, N04, N07, N10) | 1/3 | 0/3 | 0/3 | 3/3 |
| Not fully blind (N02, N08, N10) | 1/3 | 1/3 | 1/3 | 3/3 |
| The other seven | 2/2 | 1/2 | 1/2 | 1/2 |

- L0: hits N01, N04, N08; misses N02, N10.
- L1: hits N01, N08; misses N02, N04, N10.
- L2: hits N01, N08; misses N02, N04, N10.
- Undecidable for every law: N03, N05, N06, N07, N09.
- Weak bridges: the only bridge, N01, is weak.

The three links on which L2 differs from L1 (N06, N07, N09) are all undecidable, so this batch does not distinguish L2 from L1. Three of the four misses of L1 were flagged in advance by the registrar as expected failures. With five decided links and four of them non-bridges, these scores support no conclusion about which law is better. The "always non-bridge" column was not preregistered and is shown only for reference.

## Per link

### N01: bridge (weak)
`n01_bridge`, `n01_witness`, `extract_receiptShape`. Over every D/T plan executed at the seed, the plan extracted from the stored receipt tree equals the executed plan, and two three-leaf plans share a leaf count. The criterion defines `donorPlan` as "the D/T plan it records", so clause (a) is close to definitional; hence weak. The plan is read as a tree, the paper's recipe sense. A linear schedule that records the interleaving of independent siblings would not be recoverable, but that is not what a receipt records.

### N02: non-bridge
`n02_analogy`, `n02_not_known_menu2`, `n02_not_bridge_all`. From a start in which owner 1 holds a child of operand 0, the bare word DR either releases the hold or leaves it. The analogy criterion is an unconditional existential, so the paired bridge criterion "For a declared finite menu and starting state" is read as the general claim it would refute. For the record, `n02_bridge_singleton_menu` shows the bridge criterion holds on a one-move menu; choosing such a menu would make it true by construction. This is the closest call among the decided links. An earlier theorem, `FanForestKnowsAt.bare_word_not_knows_state`, already had a similar witness on literal forests.

### N03: undecidable, both criteria proved
`n03_bridge`, `n03_every_k`: for every chain of k nested fans, every maximal return-only run has k steps, and k is the distance when the build word is shortest. `n03_analogy`: two D splits give two returns and distance 1. The criteria are not complementary: the bridge is restricted to shortest words and the analogy is not.

### N04: non-bridge
`n04_analogy`, `n04_not_bridge`, `prodLen_isLeast`. `prodLen 3 2 = 4` and `shortLen 6 = 3`.

### N05: undecidable, ambiguous
Both criteria say "Under a declared finite menu", symmetrically, without fixing the menu or a quantifier. On a menu with one D/R cycle on a fixed cohort the bridge criterion holds non-vacuously (`n05_bridge_cycle`, `n05_not_analogy_cycle`). On a menu with an idempotent B the analogy criterion holds (`n05_analogy_bond`, `n05_not_bridge_bond`). Unlike N02, neither criterion is unconditional.

### N06: undecidable, neither criterion proved
`n06_not_bridge`, `n06_no_character`: over ℚ no t, d and shift work, and `total` starts at 1. The first disjunct of the analogy criterion is false, since a(n+2) = 5a(n+1) − 4a(n) (`n06_recurrence`, `n06_not_analogy_first`). The second disjunct, "a proved difference in growth", names neither the character nor the normalization. Against the character with the same coefficients, a(n)/4ⁿ tends to 2/3 and the character over 4ⁿ to 4/3 (`n06_limits`), but both grow by the same factor 4 (`n06_same_rate`). Whether a different constant counts is not settled by the text, and a freely chosen character would make the clause true for any sequence.

### N07: undecidable, ambiguous
Within each declared start sort of Theorem 3 the canonical map meets the bridge criterion (`n07_bridge_sorted`). If parses from both sorts are taken together, no such map exists, because RTTTTDBDB has a parse in each sort (`n07_analogy_pooled`). The criterion says only "parsed wire words", and its analogy clause mentions the sorts.

### N08: non-bridge
`n08_analogy`, `n08_not_bridge`, `n08_witness`. The enclosure [159/32, 161/32] has width 1/16 = ε and rounds outward on a 1/16 grid to [79/16, 81/16], width 1/8. The paper does not give the fixture's incoming endpoints; these are chosen for the test.

### N09: undecidable, ambiguous
The mismatch named in the analogy criterion holds (`n09_analogy`, `n09_tie_asymmetry`). If each verdict must go to one fixed, distinct sign, no swap-preserving map exists (`n09_not_bridge_strict`). If it is enough that the sign determines the verdict, with ties sent to 0, a bijective swap-preserving map exists on all inputs (`n09_bridge_loose`). The outcome is therefore either non-bridge or both-proved, depending on the reading.

### N10: non-bridge
`n10_analogy`, `n10_not_bridge`, `n10_fixture`. At an exact shape match with direct bonds, D and T are both legal at a bonded receiver leaf. This follows from the fixed model's rule that bonds never block splits.

## Sensitivity (not preregistered)

| alternative | L0 | L1 | L2 | always non-bridge |
|---|---|---|---|---|
| N02 also undecidable | 3/4 | 2/4 | 2/4 | 3/4 |
| Charitable readings: N05, N06, N09 non-bridge, N07 bridge | 6/9 | 5/9 | 4/9 | 7/9 |

## Lessons for the next batch

Make each pair of criteria logical complements over one fixed domain. Fix menus, sorts, rings and quantifiers in advance. Avoid open clauses such as "a proved mismatch" or "a proved difference in growth". A law that reads only the form of the bridge criterion will mostly predict "bridge" on criteria written by hand.

## Build

`build_all.sh`: PASS. 30 Lean files, 1,157 theorems (76 new), 0 sorry, only propext, Classical.choice and Quot.sound across 5,076 constants; 10 scripts, 1,017,691 checks, 0 mismatches.
