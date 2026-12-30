> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Reverse-engineering the two-rail comparator

Source: Nathanael J. Bocker, "An Ontology of Math from First Principles", rev. 04. The layout is specified in `shadow_control_ledger.md` [5], which is not available. This note works out which layout details the paper's own claims force.

Files in `/workspace/research/bridges/`: `ComparatorReverse.lean` (namespace `ComparatorReverse`, imports `ComparatorModel` and `FanForestKnowsAt`), `compile_comparator_reverse.sh`, `ComparatorReverse.log`, `comparator_reverse.py`, `comparator_reverse.out`. Oleans are in `oleans_comparator_reverse/`.

**Summary.** No claim in the paper rules out any choice in the current model. The paper forces where the unmatched hold sits, that tokens are fans, that the chosen exit is eventually returned, and that the worked loop reduces its fractions. Pairing order, the fate of unmatched right tokens, D versus T, hold endpoints and whether exits run inside the maximal run are free. The paper gives no event counts for the comparator, and the 49 pairs cannot be pinned down.

## 1. What the paper claims

From §10 unless noted.

1. Inputs are nonnegative integer cross-products P, Q.
2. On the first rail each left token owns a hold on the exit.
3. A matched right token owns a hold on its left mate.
4. Unmatched left tokens have an unowned hold.
5. Under a maximal return run, each matched right return releases a left return, which removes one exit hold.
6. The first exit becomes enabled exactly when P ≤ Q.
7. The other rail uses Q+1, P, and its exit becomes enabled exactly when Q+1 ≤ P. The tests are complementary.
8. A left token's Return guard reads its local hold. The exit fan's guard reads the aggregate, whether any liability survives. Neither compares scalar magnitudes.
9. The zipper, the rails and the strict-side extra token are supplied.
10. Deleting only the comparison bonds opens both exits in the replay.
11. Two enabled terminal returns commute and reach the same state. An owned hold gives priority, not exclusive choice. A finite return-only run cannot renew itself.
12. Loop: t₀ = S₀ = 1, tₙ₊₁ = tₙ/(n+1), Sₙ₊₁ = Sₙ + tₙ₊₁, Wₙ = tₙ₊₁/(1 − 1/(n+2)). For Wₙ = a/b and positive tolerance c/d, load P = ad, Q = bc.
13. "The returned exit directs the supplied feedback" to emit [Sₙ, Sₙ+Wₙ] or build the next term, and "the host dispatches on the returned port".
14. Table: 1/4 → degree 2, width 2/9, 8 ≤ 9. 2/9 → degree 2, 2/9, 18 = 18. 1/16 → degree 3, 5/96, 80 ≤ 96.
15. The replay ran 127 finite D/T words, 49 comparison pairs under two sweep orders, and these three tolerances.
16. The controller does not derive the recurrence, the bound, the tolerance or the route to the next term.

Context:
17. §01: R needs a matching receipt and terminal children, and every bond must be owned by v or miss v's children. R deletes the children and v's owned bonds. A bond has an owner "when owned".
18. §04: one surviving hold is enough, and the release order does not matter. §06: owners release holds through a D then R cycle.
19. §09: raw packets and construction/restoration counts S₂ 5/2 (14, 25), W₂ 4/18 (32, 44), S₂+W₂ 98/36 (171, 204).
20. §11: "a supplied two-rail comparator can select a return exit."
21. §A.3: 21 rows have a native comparison reading a supplied width encoding. The v0.2 path uses "an exact capped encoding of ⌈w_in/ε⌉", and hypot(3,4) passed ε = 1/16 while the delivered box has width 1/8.
22. §B cites [5] only for the supplied asymmetry at the branch cut.

## 2. The layout family

| Choice | Alternatives tried |
|---|---|
| Pairing | zipper i↔i; reversed; aligned at the far end; far end on the left only; arbitrary permutation; non-maximal only when L > R; always one pair short; all lefts share one right; two holders per left |
| Unmatched hold | on the left token; one shared bond over all unmatched lefts; on left and exit; on the exit only; on the source address; absent; owned by itself, by the exit, by another mate, or by an outside seed |
| Unmatched right tokens | free fan; omitted; bare seed; pinned; extra hold on a matched left; hold on own exit; held by own exit; hold on the other exit |
| Token shape | one D; one T; mixed D/T; two nested D; bare leaf |
| Hold endpoints | first child; last child; whole cohort; spread over children |
| Exits | probed, then dispatched; inside the run; probed only |
| Fractions | reduced; raw; cross-products reduced; both reduced; capped ⌈w/ε⌉ encoding |

That is 43,200 structural combinations, before the fraction choice.

## 3. Forced

- **The unmatched hold touches the unmatched left token's children.** This follows from claim 8. Putting it only on the exit gives the same verdicts but leaves that token's guard with nothing to read.
- **The hold is unowned and can never be released.** A self-owned hold or one owned by another mate breaks correctness. A hold owned by the exit or by a seed that never returns behaves identically and is excluded only by the word "unowned".
- **Every left token and every matched right token is a fan with a receipt.** The exit is a fan too.
- **Pairing covers every left token whenever L ≤ R, and leaves one uncovered whenever L > R.** For one-to-one pairings the second half is automatic. Any maximal matching works.
- **Each matched left token has a single holder.** A second independent holder means the matched right return alone does not release it.
- **Blocking is done by bonds.** Blocking an exit by nesting a fan under it fails the deletion control.
- **The second rail's offset is exactly +1.**
- **The chosen exit is actually returned at some point** (claim 13). Probing without ever returning it does not fit that wording.
- **The worked loop reduces Wₙ before cross-multiplying and does not reduce the cross-products.** Raw 4/18 would give (16,18) and (36,36). Reducing the cross-products would give (1,1) and (5,6). All of these reach the same stopping degrees, so this rests on reading the "Exit check" column as the loaded numbers.
- **The loop starts no later than degree 2.**
- **§A.3:** any encoding of ⌈w/ε⌉ works exactly when it separates values ≤ 1 from values ≥ 2. For the test min(cap, ⌈w/ε⌉) ≤ 1 the cap must be at least 2.

## 4. Free

- **Pairing order.** Zipper, reversed, far-end and any relabelling are equivalent. The word "zipper" suggests i↔i but does not require it. Even maximality is not required when L > R.
- **Extra reach of the unmatched hold.** It may also touch the exit, or be one bond shared by several unmatched left tokens.
- **Unmatched right tokens.** Free, omitted, bare, pinned, holding either exit, or held by their own exit all work. Only adding a hold on a matched left token fails.
- **D or T**, mixed, or a nested pair of D fans. The guard depends only on which foreign bonds touch the cohort.
- **Which children a hold touches.**
- **Exits inside the run or dispatched after it.** When exits own no holds, both select the same exit. "Becomes enabled" and "the returned exit" fit either. Inside the run the exit stops being enabled once it has returned, so the two phrases describe successive moments.
- **What "the comparison bonds" covers.** Deleting all bonds or only the exit holds opens both exits at once. Deleting only the holds on left tokens, or only the unowned holds, also opens both after a run. Deleting only the mate holds does not.
- **Starting degree** 0, 1 or 2, and **the §A.3 cap** from 2 up.

## 5. Refuted

Hold only on the exit, on the source address, absent, self-owned, or owned by the exit, another mate or an outside seed. Pairings that are short when L ≤ R, let every left token share one right token, or put two holders on one left token. Spare right tokens that hold a matched left token. Tokens without a fan. Exits that are never returned. For the printed checks: raw fractions, reduced cross-products and the capped encoding.

## 6. The current model

Every current choice survives: zipper pairing, unowned hold on the left token, free unmatched right tokens, one D per token, reduced fractions from degree 0, and a cap of at least 2. Keeping exits out of the run is acceptable because the model then returns the open exit in its dispatch step. Without that step it would conflict with claim 13. The Lean file proves the current circuit is literally one member of the family.

## 7. The 49 pairs and the event counts

- 127 is the number of D/T words of length 0 through 6. A square grid has 49 cells exactly when its side is 7, and no triangular family (p ≤ q, p < q, p + q ≤ s) has 49 members. So {0..6} × {0..6} is the most plausible reading. It is an inference: {1..7} × {1..7} and other sets also have 49 members, and the paper lists none.
- §10 states no event counts. The counts in §09 belong to building and restoring the packets with the construction ledger [13]. I reproduced the three raw packets from words W13–W15, but not the counts themselves. None of 24 comparator count formulas tried on those packets matches them.
- The layouts do differ in cost, so counts from the ledger would separate them. With free spares and exits outside the run, a comparison takes 2(P+Q)+3 splits, 2(P+Q+1) bonds and P+Q+min(P,Q)+min(Q+1,P) returns.

| (P, Q) | Spares | Splits | Bonds | Returns (exits outside / inside) |
|---|---|---|---|---|
| (8, 9) | free | 37 | 36 | 33 / 34 |
| (8, 9) | omitted | 36 | 36 | 32 / 33 |
| (8, 9) | pinned | 37 | 37 | 32 / 33 |
| (18, 18) | any | 75 | 74 | 72 / 73 |
| (80, 96) | free | 355 | 354 | 336 / 337 |
| (80, 96) | omitted | 339 | 354 | 320 / 321 |
| (80, 96) | pinned | 355 | 370 | 320 / 321 |

## 8. Evidence in the repos

`shadow_control_ledger.md` was not found. The PDF links it to a private ChatGPT library. Nothing below is the ledger, so none of it overrides the paper.

- `gfy-proofs/build_shadow_matrix.py`, which generates `shadow_elementary_matrix.md` (the name of reference [4]), has a row "Exact adaptive stop for exp(1)": "Supply cross-product rails → B matches obligations → R releases them → selected exit". Its columns say "Uses binary tokens; no live recompile verified", "No native T fan used", "Erasure opens both exits" and "Live stop cannot fire". This supports D tokens and the all-bonds reading of the deletion control. It cites a separate "Structural comparison and stop replay", also in the private library, and imports modules that are not in the repo.
- `gfy-proofs/shadows-gen2-successor/SHADOWS-SPACE-001-phase3-analytic.md` mentions `shadow_control_replay.py`, saying "the comparison circuit has no numerical `p <= q` test". That file is not in the repo. The same note records that the separate checker `shadow_real_eml.py` stops `exp(1)` at tolerance 1 after 1 term, which is consistent with a start at degree 0 or 1 there.
- `dtbr_ordering_comparator_wp6132.py` in gfy-proofs compares elimination heuristics and is unrelated.
- NGC-Quantum-CUDA at 7e4fdb4: no comparator or control-ledger material in the file listing, the code search or the eight files I opened.
- Across NB11B's 105 repos, GitHub code search found no ledger. `shadows-v3/data/shadows_analytic_core.cprime` has a "STOP/MORE rail per INV-24", but it is a flag set by an ordinary numeric comparison, with no token layout. Code search covers default branches only.

## 9. Main theorems

- `final_rep`, `final_confluent`, `final_open`: in any valid network every maximal run closes the same cells.
- `Wired.exit_free`, `Wired.release`, `pairing_correct_iff`, `maximalMatch_correct`, `relabel_maximal`, `nonmaximal_can_be_correct`: the pairing conditions.
- `gen_correct`, `gen_runs`, `gen_delete_opens_both`, `gen_current`: a family with any admissible pairing, the hold on the left token or on both, free or pinned spares, and exits inside or outside the run.
- `inline_agrees`, `inline_current`, `spare_irrelevant`, `drop_unowned_frees`.
- `shape_independent`, `endpoints_irrelevant`, `no_fan_no_return`, `source_hold_inert`, `self_hold_inert`.
- `exit_site_same_verdict`, `second_holder_blocks_release`, `exit_owned_behaves_same`, `outside_owner_behaves_same`, `offset_forced`.
- `scale_invariant`, `printed_checks_select_reduced`, `width_two_form_forced`, `start_degree_iff`, `table_starts`.
- `words_127_iff`, `grid_49_iff`, `no_triangle_49`, `pairs_not_unique`, `cap_iff`, `encoding_iff`.

Limits: the general Lean family covers a subset of the Python family. Omitted spares are represented in Lean by keeping those cells out of the run. Ternary cells, nested tokens, the shared-mate and short-pairing failures, and the return-count formula are checked in Lean on small instances only.

## 10. Axioms

`ComparatorReverse.lean` compiles on Lean 4.34.1 with Mathlib d13f23b, exit code 0, no warnings and no `sorry`. `#print axioms` ran on all 84 theorems: 44 use [propext, Classical.choice, Quot.sound], 32 use [propext, Quot.sound], 3 use [propext] and 5 use none.

## 11. Tests

`comparator_reverse.py` ran 6,064 checks with 0 mismatches.
- Each of 39 single alternatives on P, Q ≤ 4.
- All 4,032 combinations of the surviving alternatives pass, and 400 sampled combinations containing a failing one all fail.
- All 499 one-to-one matchings for L, R ≤ 4. 212 give the right answer, 68 of them non-maximal.
- Every reachable state for P, Q ≤ 2 with exits inside and outside the run.
- Seven readings of the deletion control, the count formulas, five fraction encodings, the loop on three layouts, both candidate 7×7 grids, the §09 packets and the §A.3 caps.
