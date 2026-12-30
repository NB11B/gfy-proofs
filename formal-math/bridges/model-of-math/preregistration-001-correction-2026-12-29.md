# Correction to the results of preregistration 001 (2026-12-29)

This note corrects `preregistration-001-results.md` (commit 3e33674). The original results, the preregistration (81b127f) and the amendment (70be398) are left unchanged.

It follows an audit of that commit. The audit found the Lean proofs sound (standard axioms only) and the scoring arithmetic correct. The corrections below are judgments about how the preregistered wording should be read. Theorems marked *(audit)* come from the audit's own Lean file, `AuditPrereg001.lean`, which is not part of this repository.

## Corrected outcomes

| id | recorded | corrected |
|---|---|---|
| N05 | undecidable | disputed (lean non-bridge; kept out of the corrected score) |
| N07 | undecidable | bridge (weak) |
| N09 | undecidable | non-bridge |

The other seven outcomes stand: N01 bridge (weak); N02, N04, N08, N10 non-bridge; N03, N06 undecidable.

### N07: weak bridge

`Prereg001Other.n07_bridge_sorted` proves the bridge criterion within each start sort. The only ground for "undecidable" was `n07_analogy_pooled`, which mixes operand (O) and expression (E) parses. That reading does not hold up:

- The linked theorem is Theorem 3, which begins "For either declared start sort O or E". Pooled parses lie outside it.
- The analogy clause mentions sorts only in connection with prefixes ("the wire grammar's sorts (N, O, E) give words whose prefixes are not steps of a trajectory"), and N is not a start sort.
- The example "one encoding distinguishes words that the other identifies" concerns two words. The pooled witness is one word with two parses.
- The earlier test P2 (`parse_known_from_word`, `operand_parse_known_from_word`) kept the sorts apart.
- Even pooled, the obstruction comes from requiring the bare word. With a one-letter sort tag a correspondence exists (`n07_pooled_tagged` *(audit)*).

The bridge is weak: it combines `unique_parse_O`/`unique_parse_E` with `invert_trajectory_exact`, and the same construction works for any uniquely decodable encoding (`n07_generic` *(audit)*).

### N09: non-bridge

The bridge criterion asks for a map that sends the verdict to the sign of the lane readout and under which "the tie cases match".

- `n09_not_bridge_strict` follows that direction and refutes it.
- `n09_bridge_loose`, the ground for "undecidable", runs the other way: it decodes the verdict from the sign, so one verdict corresponds to two signs. Its decoder `decide (s ≠ -1)` is the function `n09_analogy` uses to show the mismatch. A reading that counts the named mismatch as the bridge is not a reasonable alternative.
- A tie shares its verdict with P < Q but has a different sign, so the tie cases do not match.
- The refutation does not need τ to be injective and holds on any input set with one tie and one strict pair (`n09_all_zero`, `n09_no_map_on` *(audit)*).

### N05: disputed

The recorded reason for "undecidable" rests on `menuCycle = [D_ 0, R_ 0 [1, 2]]`, offered as a non-vacuous bridge witness. It is not a cycle. Return is pinned to the literal cohort [1, 2], and because the allocator is never rewound the second round produces [3, 4] and is refused (`n05_cycle_not_repeatable` *(audit)*).

- §A.5 canonicalizes fresh owner-child names and addresses actions by source. Written that way, the same D/R menu yields unboundedly many histories (`n05_source_addressed_cycle` *(audit)*). `AssumedLadder.cycles` already treated D/R cycles as repeatable forever.
- If moves depend only on the state key, any repeated key gives infinitely many histories (`cycle_gives_infinite` *(audit)*).
- The preregistration excludes encodings chosen so that a criterion holds by construction. That rule was applied to N02 but not here.

The audit leans non-bridge. N05 stays out of the corrected score because the literal text fixes neither a menu nor a quantifier, and an acyclic menu satisfies the letter of the bridge criterion.

## Corrected scores

| outcomes | L0 | L1 | L2 | always non-bridge |
|---|---|---|---|---|
| As recorded | 3/5 | 2/5 | 2/5 | 4/5 |
| **Corrected (N07 bridge, N09 non-bridge)** | **4/7** | **3/7** | **3/7** | **5/7** |
| Corrected, risky links | 1/4 | 0/4 | 1/4 | 3/4 |
| Corrected, N02/N08/N10 | 1/3 | 1/3 | 1/3 | 3/3 |
| Corrected, other seven | 3/4 | 2/4 | 2/4 | 2/4 |
| Corrected, plus N05 non-bridge | 5/8 | 4/8 | 4/8 | 6/8 |

The conclusion is unchanged: no law beats the always-non-bridge baseline on this batch. Two statements in the results no longer hold. L2 and L1 now differ on two decided links (L2 is right on N07, L1 on N09), and L2 gets one risky link right.

## Disclosure: links settled before registration

At least six links were settled or nearly settled by earlier Lean files or by the paper. Only three (N02, N08, N10) were flagged as not fully blind, and the earlier Lean results were not disclosed.

| id | earlier result |
|---|---|
| N02 | `FanForestKnowsAt.bare_word_not_knows_state` |
| N04 | §03 of the paper; `AssumedProduct.Plan.subst_not_comm` |
| N05 | `FanForestKnowsAt.state_not_knows_history`, `FanForestKnowsAt.bond_idempotent` |
| N08 | `ComparatorModel.rounded_box_wider`, with the same interval [159/32, 161/32] |
| N09 | `ComparatorModel.laneVerdict_iff`, `ComparatorModel.laneSign` |
| N10 | `FanForestKnowsAt.split_ignores_bonds`; §11 of the paper |

The preregistration's exclusion rule covered "Links already settled inside existing files". On N02, N04 and N10 the registrar expected an analogy when choosing the link, so the batch reflects that selection as well as the laws.

## Number of risky links

`preregistration-001.md` says "Four predictions are marked risky" and refers to "the four risky links", and the amendment repeats "four". Five links are marked risky: N02, N03, N04, N07 and N10. The results scored all five without noting the discrepancy.

## For later batches

Search existing Lean files before registering a candidate. State each criterion over one fixed domain, with the analogy criterion as the exact negation of the bridge criterion, and fix menus, sorts, rings and quantifiers in advance.
